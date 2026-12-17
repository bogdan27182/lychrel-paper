# Finite checks

Python programs reproducing every finite verification in *The inverse trees of reverse-and-add palindromes*. They use only the Python standard library. The programs build the graphs from the digit and carry equations, and the certificates use integers or exact rational numbers. No external tables are read.

## Run

Use Python 3.10 or later. From the repository root:

~~~sh
python3 -ES code/verify.py
~~~

`-ES` ignores user-installed packages and Python environment variables. The verifier refuses to run with assertions disabled (`-O` or `PYTHONOPTIMIZE`). A successful run ends with “All finite checks passed.” and takes under a minute on a current desktop. Each module can also be run on its own.

## What each program checks

| Paper | Program | Checks |
| --- | --- | --- |
| Sections 1 and 3 | `examples.py` | Worked examples, the value of ρ, and the shares of decimal palindromes with a grandparent at 100 and 1,000 digits |
| Section 1 | `limits.py` | The bounds 0.154608 < τ < 0.154609 at both length parities |
| Sections 3–4 | `carries.py`, `gains.py` | Column rules, ordinary phases and center conditions. The phase table is compared with the full carry equations for bases 3 through 20 |
| Section 4 | `examples.py` | The exact two-step gain count against direct reversal in bases 3 through 10 |
| Section 5 | `same_width.py`, `grandparents.py` | The carry table, reachability and distances for bases 3 through 12, the seven-digit loop, and the decimal rate |
| Section 6 | `gains.py` | The three projected graphs and the 28-digit obstruction to a second gain |
| Section 7 | `same_width.py` | The affine carry formulas, the third-generation graph and its rate, and the fourth-generation lower bound |
| Section 8 | `limits.py` | The carry sets, their closure, the reset and the marked paths |
| Section 8 | `examples.py` | Independent comparison of the actual target sets for both main routes with the phase model, for seed lengths 4 through 8 |

The checks complement the proofs in the paper.

## How targets are counted

A carry pair is represented by `2a + e`, and sets of atoms by bit masks. To count distinct targets, the transitions on one digit are combined by set union.

For the bounds on τ, `limits.py` also builds backward families of carry sets, which do for suffixes what the forward families of the paper do for prefixes. A prefix or suffix is settled once its set meets every member of the opposite family. After 24 phase edges at each end, the remaining unsettled choices enter only the upper bound. Multiplying by the ten-phase matrix another 40 times gives rational bounds from component ratios. No random seed, numerical eigensolver or floating-point tolerance is used.
