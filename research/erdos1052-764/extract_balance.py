"""Rebuild the narrow Mathlib import version of the accepted unitary balance proof."""
from hashlib import sha256
from pathlib import Path
import sys

def pinned(path, expected):
    data = Path(path).read_bytes()
    if sha256(data).hexdigest() != expected:
        raise ValueError(f"source differs from the verified revision: {path}")
    return data.decode()

def extract(problem_path, reduction_path):
    problem = pinned(problem_path, "f845b976f10ea528f28b6b561b7d074fd76d34734cd5eeb77e3b7dee8397e1d4")
    reduction = pinned(reduction_path, "d32512613466869404a92c13482c3df7e30637e52f843218c38d5f8631c901d0")
    defs = problem[problem.index("namespace Erdos1052"):problem.index("/--\nAre there only")]
    algebra = reduction[reduction.index("-- Membership in the set"):reduction.index("theorem prod_primeFactors_pow_self")]
    start = reduction.index("-- Balance equation:")
    end = reduction.index("  exact hs\n", start) + len("  exact hs\n")
    imports = ("import Mathlib.NumberTheory.Divisors\nimport Mathlib.Data.Nat.Factorization.Basic\n"
               "import Mathlib.Algebra.BigOperators.Ring.Finset\nimport Mathlib.Tactic.Ring\n\n")
    credit = "-- Definitions from the pinned upstream formal-conjectures problem; product proof from the merged R1 by @adammcarter.\n"
    body = defs + "\nend Erdos1052\nnamespace Erdos1052\n" + algebra + reduction[start:end] + "\nend Erdos1052\n"
    return imports + credit + body.replace("Erdos1052", "Baseball6438.Portable")

if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: extract_balance.py <upstream 1052.lean> <accepted R1.lean>")
    (Path(__file__).parent / "PortableBalance.lean").write_text(extract(*sys.argv[1:]))
