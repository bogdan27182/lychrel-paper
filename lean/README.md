# Lean formalization

A machine-checked proof of Theorem 3 of the paper (Section 2, *The last increase in length*). It uses Lean 4.33.1 and Mathlib v4.33.1. There is no `sorry`, and the proofs depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Build

~~~sh
cd lean
lake exe cache get        # download prebuilt Mathlib
lake build
lake env lean Audit.lean  # print the statements and their axioms
~~~

## Statements covered

All declarations are in the `Lychrel` namespace. `Nat.clog 2 b` is ⌈log₂ b⌉, and `(R b)^[k] x` is the k-th iterate.

| Paper | Lean |
| --- | --- |
| Theorem 3: an integer is reachable from a shorter seed iff it is reachable from a seed with one digit fewer by a path G Nᵗ with t ≤ ⌈log₂ b⌉ | `shorter_seed_iff` |
| Theorem 3, orbit form: the path G Nᵗ is a suffix of the given orbit | `last_gain` |
| Theorem 3 for first visits | `shorter_seed_first_visit` |
| Proof of Theorem 3: on a length-preserving step, q ≤ b − 1 and q(R(x)) ≥ 2q(x) | `q_double` |
| Theorem 3, last statement: any run of consecutive length-preserving additions has length ≤ ⌈log₂ b⌉. In decimal, five in a row are impossible | `run_bound`, `decimal_run_le_four` |
| Worked examples from Section 1 | `Lychrel/Examples.lean` |

## Definitions

| Lean | Meaning |
| --- | --- |
| `rev b x` | the base-`b` digits of `x` reversed: `Nat.ofDigits b (Nat.digits b x).reverse` |
| `R b x` | `x + rev b x` |
| `len b x` | number of base-`b` digits, `(Nat.digits b x).length` |
| `IsPal b x` | the digit list equals its reverse |
| `lead b x`, `q b x` | the leading digit, and the outer sum q(x) = units digit + leading digit |

## Not yet formalized

- Lemma 4 characterizes additions into palindromes in bases b ≥ 3. A same-width sum is carry-free. When the sum gains one digit, all raw digit sums belong to {0, b+1} and the outer pair sums to b+1.
- Lemma 5 and Corollary 6 (the forbidden words `00k00`)
- The one-step parent count D₀(P) = p₀ ∏ (pⱼ + 1)
- Soundness of the two-ended carry automaton of Section 3.1, which every finite computation in the paper relies on
- The asymptotic and computer-assisted results. Their finite checks are in [`../code`](../code).
