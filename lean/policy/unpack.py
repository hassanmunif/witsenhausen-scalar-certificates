"""Print or check the explicit policy stored in the packed Lean source.

On the positive half-line X a s means a left cut at 5*a/1000 and a
transmitted level s/1000. Y y u v means a left cut at y/1000 and the
affine value (u + v*(observation - y/1000))/100000.

Each cell excludes its left endpoint and includes the next cut. The
last cell extends to infinity. Both functions extend by odd reflection
and equal zero at the origin. This reader is independent of the proof.
"""

import argparse
from pathlib import Path
import re
import sys


HERE = Path(__file__).resolve().parent
TABLE = HERE / "table.txt"


def digits(line, field, count, bits, bias=0):
    """Check the extraction rule before decoding the least significant digit first."""
    values = re.findall(r"0x[0-9a-fA-F]+", line)
    if len(values) != 1:
        raise ValueError(f"Expected a single numeral for {field}")
    literal = values[0]
    modulus = 1 << bits
    expected = f"{field} i := (↑(({literal} >>> ({bits} * i)) % {modulus} : ℕ) : ℤ)"
    if bias:
        expected += f" - {bias}"
    if line.strip() != expected:
        raise ValueError(f"Unexpected extraction expression for {field}")
    packed = int(literal, 16)
    if packed >> (count * bits):
        raise ValueError(f"Extra nonzero digits for {field}")
    return [(packed >> (i * bits)) % modulus - bias for i in range(count)]


def render(source):
    """Decode the exact integer table in the Affine.Small module."""
    header = "def policy : Policy where\n"
    if source.count(header) != 1:
        raise ValueError("Expected one policy declaration")
    body = source.split(header)[1].split("\n\n", 1)[0].splitlines()
    if len(body) != 7:
        raise ValueError("Unexpected policy fields")

    def size(line, name):
        m = re.fullmatch(name + r" := ([1-9][0-9]{0,4})", line.strip())
        if m is None:
            raise ValueError(f"Invalid {name} field")
        return int(m[1])

    n, m = size(body[0], "n"), size(body[1], "m")
    if (n, m) != (240, 48):
        raise ValueError("Expected 240 source bins and 48 decoder pieces")
    x = digits(body[2], "x", n, 16)
    s = digits(body[3], "s", n, 16)
    y = digits(body[4], "y", m, 16)
    u = digits(body[5], "u", m, 24, 1 << 23)
    v = digits(body[6], "v", m, 24, 1 << 23)
    if x[0] or y[0] or x != sorted(x) or y != sorted(y):
        raise ValueError("Expected ordered cuts starting at zero")
    return ("".join(f"X {a} {b}\n" for a, b in zip(x, s)) +
            "".join(f"Y {a} {b} {c}\n" for a, b, c in zip(y, u, v)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="Override the Lean policy source")
    parser.add_argument("--check", nargs="?", type=Path, const=TABLE, metavar="TABLE",
                        help="Check all rows of TABLE (default policy/table.txt)")
    args = parser.parse_args()
    path = args.source or HERE.parent / "Frontier/Results/BenchmarkAffineSmall.lean"
    text = render(path.read_text(encoding="utf-8"))
    if args.check is not None:
        if args.check.read_text(encoding="ascii") != text:
            raise SystemExit("Policy table differs from the packed Lean source")
        print(f"Matched {text.count('X ')} source bins and {text.count('Y ')} decoder pieces.")
    else:
        sys.stdout.buffer.write(text.encode("ascii"))


if __name__ == "__main__":
    main()
