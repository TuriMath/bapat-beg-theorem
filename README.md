# Bapat–Beg theorem

Let `X_1, …, X_n` be mutually independent real random variables on a probability space, with distribution functions `F_j(x) = Pr(X_j ≤ x)`, and let `X_(1) ≤ ⋯ ≤ X_(n)` be their order statistics (ties and atoms allowed). For ranks `n_1 < ⋯ < n_k` and reals `x_1 < ⋯ < x_k` (`k ≥ 1`), `Pr(X_(n_1) ≤ x_1, …, X_(n_k) ≤ x_k)` equals the sum, over all `i_1 ≤ ⋯ ≤ i_k` with `n_t ≤ i_t ≤ n`, of `per(M) / (i_1! (i_2−i_1)! ⋯ (n−i_k)!)`. Here `M` is the `n × n` matrix whose row `j` consists of `i_1` copies of `F_j(x_1)`, then `i_m − i_{m−1}` copies of `F_j(x_m) − F_j(x_{m−1})` for `m = 2, …, k`, then `n − i_k` copies of `1 − F_j(x_k)`. No continuity of the `F_j` is assumed. The source's last block in row 2 reads `1−F_1(x_k)`, which is read as the evident typo for `1−F_2(x_k)`.

**Source:** Wikipedia, "Bapat–Beg theorem"; R. B. Bapat and M. I. Beg, *Sankhyā Ser. A* 51 (1989) 79–93; proof idea after S. Hande, *Sankhyā Ser. A* 56 (1994) 365–368.
**Status:** verified, Tier 3.

## What is checked

`Theorems/BapatBeg/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

Cut the line at `x_1 < ⋯ < x_k` into `k+1` bins. Then `X_(r) ≤ x` exactly when at least `r` of the variables are `≤ x`, so the event is a disjoint union over bin assignments `b` of the variables whose cumulative bin counts are at least `n_t`. By independence each assignment has probability `∏_j p_j(b_j)`, where `p_j` is the probability that `X_j` falls in a given bin. The permanent is a sum over permutations of products of entries. Grouping the permutations by the assignment they induce, the stabilizer count (`DomMulAct.stabilizer_card`) shows each assignment is hit exactly `i_1! (i_2−i_1)! ⋯ (n−i_k)!` times, which cancels the denominator. The nested sum over `i` is the sum over cumulative-count profiles. Continuity is never used.

Main Mathlib lemmas: `Matrix.permanent`, `Tuple.sort`, `Tuple.monotone_sort`, `iIndepFun.meas_iInter`, `measureReal_biUnion_finset`, `measureReal_diff`, `DomMulAct.stabilizer_card`, `Equiv.ofFiberEquiv`, `Finset.sum_fiberwise`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
