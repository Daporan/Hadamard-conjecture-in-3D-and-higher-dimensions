"""Convert the small integer witnesses in the proof to portable JSON."""

from __future__ import annotations

import argparse
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "cubes" / "lean" / "Hadamard"
TARGET = ROOT / "construction" / "witnesses.json"


def extract(folder: Path) -> str:
    """Bit zero codes the first position. A set bit means a minus sign."""
    rows = {}
    bases = {}
    for line in (folder / "BaseSequences.lean").read_text().splitlines():
        m = re.search(r":= sample (\d+) (\d+) (\d+) (\d+) (\d+) ", line)
        if m:
            i, *words = map(int, m.groups())
            if i in bases:
                raise ValueError(f"duplicate base sequence {i}")
            bases[i] = words
    for path in sorted((folder / "Certificates").glob("N*.lean")):
        n = int(path.stem[1:])
        m = re.search(rf"def bits{n} : ℕ :=\s*(0x[0-9a-fA-F]+)", path.read_text())
        if not m:
            raise ValueError(f"no table found in {path.name}")
        table = int(m[1], 16)
        if table >> (n * n):
            raise ValueError(f"table {n} exceeds its size")
        rows[n] = [f"{(table >> (i * n)) & ((1 << n) - 1):0{(n+3)//4}x}"
                   for i in range(n)]
    data = {"base_sequences": bases, "cyclic_rows": dict(sorted(rows.items()))}
    return json.dumps(data, indent=2) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, default=LEAN)
    parser.add_argument("--write", action="store_true", help="regenerate the JSON file")
    args = parser.parse_args()
    text = extract(args.lean)
    if args.write:
        TARGET.write_text(text)
    if text != TARGET.read_text():
        raise SystemExit("The JSON data and the Lean certificates differ.")
    print("JSON data match the Lean certificates.")
