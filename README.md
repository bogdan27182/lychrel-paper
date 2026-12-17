# The inverse trees of reverse-and-add palindromes: supplementary material

Supplementary material for the paper *The inverse trees of reverse-and-add palindromes* by Bogdan Dumitru.

| Folder | Contents |
| --- | --- |
| [`code/`](code/) | Python programs (standard library only) that reproduce every finite verification in the paper, in under a minute |
| [`lean/`](lean/) | Lean 4 proof of Theorem 3 (Section 2), checked against Mathlib |

To run all the checks from this folder:

~~~sh
python3 -ES code/verify.py
~~~

See [`code/README.md`](code/README.md) for which program checks which part of the paper.
