"""Query an entry, show the construction plan or verify a small example."""

import argparse

from . import array, check, parameters


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("side", type=int)
    parser.add_argument("indices", nargs="*", type=int, help="zero-based coordinates")
    parser.add_argument("-d", "--dimension", type=int, default=3)
    parser.add_argument("--check", action="store_true",
                        help="compare every pair of planes (small examples only)")
    parser.add_argument("--slice", type=int, metavar="INDEX",
                        help="print the plane at this first coordinate for a cube")
    args = parser.parse_args()
    side, d = args.side, args.dimension
    try:
        if args.slice is not None and d != 3:
            parser.error("--slice requires dimension three")
        get = array(side, d)
        if side > 1:
            plan, extra = parameters(side)
            print(f"Side {side}, dimension {d}. Reduced half-order {plan.n}.")
            print(plan.describe() + (f", then {extra} doubling(s)." if extra else "."))
        if args.indices:
            print(f"H{tuple(args.indices)} = {get(*args.indices):+d}")
        if args.slice is not None:
            for j in range(side):
                print(" ".join("+" if get(args.slice, j, k) == 1 else "-" for k in range(side)))
        if args.check:
            n = check(side, d)
            if n:
                print(f"All {n:,} comparisons passed with {side**(d-1)//2:,} agreements each.")
            else:
                print("There are no pairs of distinct parallel hyperplanes.")
    except (ValueError, IndexError, TypeError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
