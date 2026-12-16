"""Check the distributed sources and plans without building Lean or fetching packages."""

from hashlib import sha256
from pathlib import Path, PurePosixPath
import subprocess
import sys
import zipfile


ROOT = Path(__file__).resolve().parent
LEAN = ROOT / "lean"
CERT = ROOT / "certificates"
PAPER = ROOT / "paper"


def digest(stream):
    h = sha256()
    for block in iter(lambda: stream.read(1024 * 1024), b""):
        h.update(block)
    return h.hexdigest()


def file_hash(path):
    with path.open("rb") as stream:
        return digest(stream)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def check_archives():
    lines = (ROOT / "SHA256SUMS").read_text(encoding="ascii").splitlines()
    for line in lines:
        expected, name = line.split("  ", 1)
        path = ROOT / name
        check(path.resolve().is_relative_to(ROOT), f"Invalid path in inventory: {name}")
        check(file_hash(path) == expected, f"SHA-256 mismatch for {name}")
    print(f"Matched {len(lines)} SHA-256 digests.")

    seen = set()
    for part, count in (("math", 88), ("computations", 161)):
        modules = 0
        with zipfile.ZipFile(CERT / f"paper5-{part}.zip") as archive:
            for info in archive.infolist():
                name = PurePosixPath(info.filename).relative_to("paper5-lean")
                check(name not in seen and ".." not in name.parts, f"Unexpected path: {name}")
                seen.add(name)
                with archive.open(info) as stream:
                    check(digest(stream) == file_hash(LEAN / name), f"Different file: {name}")
                modules += int(name.suffix == ".lean")
        check(modules == count, f"Expected {count} Lean modules for {part}")
        print(f"Matched {modules} {part} modules and their supporting files.")

    with zipfile.ZipFile(PAPER / "paper5-source.zip") as archive:
        check(archive.testzip() is None, "Damaged manuscript ZIP")
        sources = {n for n in archive.namelist() if n.endswith((".tex", ".bib", ".bbl"))}
        check(len(sources) == 17, "Unexpected manuscript source inventory")
        for f in sources:
            check(archive.read(f) == (PAPER / "latex" / f).read_bytes(), f"Different file: {f}")
        print("Matched the LaTeX files and bibliography.")


def main():
    check_archives()
    for extra in ([], ["--full"]):
        result = subprocess.run(
            [sys.executable, "-B", "verify.py", "--dry-run", *extra],
            cwd=LEAN, check=True, stdout=subprocess.PIPE, text=True,
        )
        print(result.stdout.splitlines()[0])
    subprocess.run([sys.executable, "-B", "policy/unpack.py", "--check"], cwd=LEAN, check=True)
    print("Source checks passed. See REPRODUCIBILITY.md for the Lean builds.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, zipfile.BadZipFile, subprocess.CalledProcessError) as error:
        sys.exit(f"Release check failed. {error}")
