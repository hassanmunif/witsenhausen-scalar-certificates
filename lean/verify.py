"""Verify the mathematics alone or add the four integer path proofs.

Use python verify.py for the mathematical part and python verify.py --full
for both parts. Add --dry-run to check the files and inspect the build plan
without invoking Lean. Only the Lean kernel verifies the inequalities.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys


MATH = "Paper5Math"
FULL = "Paper5Computations"
IMPORT = re.compile(r"(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([A-Za-z_][A-Za-z0-9_.]+)")
MODULE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*")


def local_imports(path):
    """Read the conventional, one-import-per-line header used by this archive."""
    found = set()
    header = False
    with path.open(encoding="utf-8") as source:
        for line in source:
            code = line.partition("--")[0].strip()
            if not header:
                header = code == "module"
            elif code:
                match = IMPORT.fullmatch(code)
                if match is None:
                    if "import" in code:
                        raise ValueError(f"Unrecognized import in {path.name}")
                    break
                name = match[1]
                if name != "Mathlib" and not name.startswith("Mathlib."):
                    found.add(name)
    if not header:
        raise ValueError(f"No module header in {path.name}")
    return found


def read_graph(root, full):
    """Check all listed files and collect the local imports only."""
    graph, seen = {}, set()
    index = root / "SHA256SUMS"
    files = index.read_text(encoding="ascii").splitlines()
    if full:
        supplement = root / "COMPUTATIONS.sha256"
        if not supplement.is_file():
            raise ValueError("Extract paper5-computations.zip beside paper5-math.zip "
                             "into the same parent directory, then run --full again.")
        extra = supplement.read_text(encoding="ascii").splitlines()
        if not extra or extra[0] != hashlib.sha256(index.read_bytes()).hexdigest() + "  SHA256SUMS":
            raise ValueError("These two archives are from different releases.")
        files.extend(extra[1:])
    for line in files:
        match = re.fullmatch(r"([0-9a-f]{64})  ([a-zA-Z0-9_./-]+)", line)
        if not match:
            raise ValueError("Malformed SHA256SUMS")
        name = match[2]
        if set(name.split("/")) & {"", ".", ".."} or name.lower() in seen:
            raise ValueError(f"Invalid or duplicate path {name}")
        seen.add(name.lower())
        path = root / name
        if path.is_symlink() or not path.resolve().is_relative_to(root):
            raise ValueError(f"Unexpected link at {name}")
        digest = hashlib.sha256()
        with path.open("rb") as stream:
            for block in iter(lambda: stream.read(1024 * 1024), b""):
                digest.update(block)
        if digest.hexdigest() != match[1]:
            raise ValueError(f"SHA256 mismatch for {name}")
        if name.endswith(".lean"):
            key = name[:-5].replace("/", ".")
            if not MODULE.fullmatch(key) or key in graph:
                raise ValueError(f"Invalid module {name}")
            graph[key] = local_imports(path)
    if not {"lean-toolchain", "lakefile.toml", "lake-manifest.json"} <= seen:
        raise ValueError("Missing Lean configuration")
    config = (root / "lakefile.toml").read_text(encoding="utf-8")
    if f'defaultTargets = ["{MATH}"]' not in config.splitlines():
        raise ValueError(f"Expected {MATH} as the sole default target")
    return graph


def ancestors(graph, entry):
    """Compute each module's strict transitive dependencies in topological order."""
    past = {}
    while len(past) < len(graph):
        ready = [x for x in graph.keys() - past.keys() if graph[x] <= past.keys()]
        if not ready:
            raise ValueError("Cyclic imports or missing local modules")
        for x in ready:
            past[x] = graph[x].union(*(past[p] for p in graph[x]))
    if entry not in past or len(past[entry]) + 1 != len(graph):
        raise ValueError(f"Expected precisely the import closure of {entry}")
    return past


def closure(keys, past):
    return keys.union(*(past[x] for x in keys))


def phases(graph, past):
    """Order the compressed integer proofs after the mathematical target."""
    def named(*suffixes):
        return {x for x in graph if x.endswith(suffixes)}

    parts = {x for x in graph if re.search(r"Check\w+J\d+Part\d+$", x)}
    if parts:
        data = closure(parts, past) - parts
        layers = {x for x in data if re.search(r"Layers\d+$", x)}
        yield closure(data - layers, past)
        yield closure({x for x in layers if "Aux" not in x}, past)
        yield closure(layers, past)

        # A long proof lane can start with two independent predecessors.
        # Prebuild the shorter arm alongside any auxiliary certificate.
        short = {x for x in parts if "Aux" in x}
        for x in parts:
            parents = graph[x] & parts
            if len(parents) > 1:
                longest = max(parents, key=lambda p: (len(past[p] & parts), p))
                short.update(parents - {longest})
        yield closure(short, past)
        yield closure(parts, past)

        # Leave the joins for the last call so the large integer proofs need
        # only one further traversal, for the final check.
        joins = named("RadixJ0Linked", "RadixJ1Linked")
        yield {x for x in graph if x not in joins and not past[x] & joins}
    yield set(graph)


def extend(tips, x, past):
    """Start one chain or append a new importer to an existing chain."""
    previous = tips & past[x]
    if previous:
        tips.remove(max(previous))
    tips.add(x)


def batches(graph, width, entry):
    """Cover every batch by at most width chains in the import order.

    Within a chain, each later module imports the preceding one directly
    or indirectly. Once external dependencies are built, each chain has at
    most one outstanding local compilation at a time.
    """
    past = ancestors(graph, entry)
    priority = {x: (-sum(x in a for a in past.values()), x) for x in graph}
    done = set()
    # Build the mathematical target first, even when running --full directly.
    for goal in [closure({MATH}, past), *phases(graph, past)]:
        while goal - done:
            batch, tips = set(), set()
            while True:
                ready = [x for x in goal - done - batch if graph[x] <= done | batch
                         and (len(tips) < width or tips & past[x])]
                if not ready:
                    break
                x = min(ready, key=priority.get)
                extend(tips, x, past)
                batch.add(x)
            targets = batch - set().union(*(graph[x] for x in batch))
            if not targets or not targets <= tips or len(tips) > width:
                raise ValueError("Failed to cover the local imports")
            if closure(targets, past) - done != batch:
                raise ValueError("Unexpected local dependencies")
            done.update(batch)
            yield sorted(targets), batch


def dependency_heads(root, env):
    """Check the existing offline package revisions before invoking Lake."""
    manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
    packages = manifest.get("packages", [])
    if len(packages) != 9 or manifest.get("packagesDir") != ".lake/packages":
        raise ValueError("Unexpected dependency lock")
    for package in packages:
        name, revision = package.get("name", ""), package.get("rev", "")
        if not re.fullmatch(r"[a-zA-Z0-9_-]+", name) or not re.fullmatch(r"[0-9a-f]{40}", revision):
            raise ValueError("Unexpected package name or revision")
        path = root / ".lake" / "packages" / name
        if not (path / ".git").exists() or path.is_symlink() or not path.resolve().is_relative_to(root):
            raise ValueError(f"Missing local package {name}. Run lake exe cache get first.")
        head = subprocess.run(["git", "rev-parse", "--verify", "HEAD"], cwd=path, env=env,
                              stdout=subprocess.PIPE, check=True).stdout.strip().decode("ascii")
        if head != revision:
            raise ValueError(f"Installed revision does not match the lock for {name}")
    print(f"Matched {len(packages)} installed package revisions.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent,
                        help="Directory containing the extracted lakefile.toml")
    parser.add_argument("--width", type=int, choices=range(1, 5), default=4,
                        help="Maximum concurrent local Lean modules (default 4)")
    parser.add_argument("--dry-run", action="store_true", help="Check files and print the plan only")
    parser.add_argument("--full", action="store_true",
                        help="Also prove all four path bounds, the benchmark and the corollary")
    args = parser.parse_args()
    entry = FULL if args.full else MATH
    root = args.root.resolve()
    graph = read_graph(root, args.full)
    plan = list(batches(graph, args.width, entry))
    if plan[-1][0] != [entry]:
        raise ValueError("Unexpected final target")
    print(f"Checked checksums for {entry}. {len(graph)} local modules in {len(plan)} batches.", flush=True)
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_PACKAGES_DIR",
                "GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE"):
        env.pop(key, None)
    env.update(ELAN_TOOLCHAIN=(root / "lean-toolchain").read_text(encoding="ascii").strip(),
               LAKE_ARTIFACT_CACHE="false", LAKE_CACHE_DIR=str(root / ".lake" / "local-cache"),
               MATHLIB_NO_CACHE_ON_UPDATE="1", GIT_ALLOW_PROTOCOL="file", GIT_NO_LAZY_FETCH="1")
    if not args.dry_run:
        dependency_heads(root, env)
    for i, (targets, batch) in enumerate(plan, 1):
        command = ["lake", "--no-cache", "--wfail", "build"]
        command.extend(targets)
        print(f"[{i}/{len(plan)}] {len(batch)} local modules")
        print(" ".join(command), flush=True)
        if not args.dry_run:
            subprocess.run(command, cwd=root, env=env, check=True)
    if not args.dry_run:
        print(f"Lake built {entry} successfully.")
        if args.full:
            print("All four path inequalities and the unconditional conclusions are verified.")
        else:
            print("The explicit policy bound is verified. The benchmark lower bound and")
            print("ratio still require four path inequalities. Use --full for those proofs.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        print(f"Verification stopped. {error}", file=sys.stderr)
        raise SystemExit(1)
