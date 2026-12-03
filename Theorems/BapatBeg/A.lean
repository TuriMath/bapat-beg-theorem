import Mathlib

/-!
# Bapat–Beg theorem: statement A (Noether)

Source: Wikipedia, "Bapat–Beg theorem"; R. B. Bapat and M. I. Beg, *Sankhyā Ser. A* 51 (1989) 79–93.
Formalized from the source quote in TuriMath/bapat-beg-theorem#1.
-/

namespace TuriMath.BapatBeg.A

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- `orderStat X r ω`: the value of the order statistic `X_(r+1)` at `ω`, i.e. the `(r+1)`-th smallest of
`X 0 ω, …, X (n-1) ω` (ties allowed). `r : Fin n` is the **0-based** rank. Built from Mathlib's
`Tuple.sort`, which gives a permutation `σ` with `(fun i => X i ω) ∘ σ` monotone. -/
noncomputable def orderStat {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (r : Fin n) (ω : Ω) : ℝ :=
  X (Tuple.sort (fun i => X i ω) r) ω

/-- The extended index sequence `I_0 = 0, I_1 = i_1, …, I_k = i_k, I_{k+1} = n` (argument `m` is the
subscript; values of `m > k + 1` also give `n`, but are never used). Column block `m` (for `m = 0, …, k`) is
the column range `I_m ≤ c < I_{m+1}`, of width `I_{m+1} - I_m`. -/
def bound {k : ℕ} (n : ℕ) (i : Fin k → ℕ) (m : ℕ) : ℕ :=
  if h0 : m = 0 then 0 else if h : m ≤ k then i ⟨m - 1, by omega⟩ else n

/-- The extended value sequence `G_0 = 0, G_1 = F(x_1), …, G_k = F(x_k), G_{k+1} = 1` for one cdf `F`.
Column block `m` of a row is filled with `G_{m+1} - G_m`: `F(x_1)`, then `F(x_m) - F(x_{m-1})`,
then `1 - F(x_k)`. -/
noncomputable def level {k : ℕ} (F : ℝ → ℝ) (xs : Fin k → ℝ) (m : ℕ) : ℝ :=
  if h0 : m = 0 then 0 else if h : m ≤ k then F (xs ⟨m - 1, by omega⟩) else 1

/-- Which column block the 0-based column `c` lies in: the number of `t` with `i_t ≤ c`. For a monotone
`i` this is the `m` with `I_m ≤ c < I_{m+1}`; empty blocks (`i_t = i_{t+1}`) are skipped. -/
def blockOf {k : ℕ} (i : Fin k → ℕ) (c : ℕ) : ℕ :=
  (Finset.univ.filter (fun t : Fin k => i t ≤ c)).card

/-- The `n × n` block matrix of the source: row `j` (the variable `X_{j+1}`), column `c` holds
`G_{m+1} - G_m` for the cdf `F j`, where `m = blockOf i c`. -/
noncomputable def blockMatrix {n k : ℕ} (F : Fin n → ℝ → ℝ) (xs : Fin k → ℝ) (i : Fin k → ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun j c => level (F j) xs (blockOf i c + 1) - level (F j) xs (blockOf i c)

/-- `P_{i_1,…,i_k}(x_1,…,x_k)`: the permanent of the block matrix. -/
noncomputable def permTerm {n k : ℕ} (F : Fin n → ℝ → ℝ) (xs : Fin k → ℝ) (i : Fin k → ℕ) : ℝ :=
  (blockMatrix F xs i).permanent

/-- The denominator `i_1! (i_2 - i_1)! ⋯ (i_k - i_{k-1})! (n - i_k)!`: one factorial per column block. -/
def denom {k : ℕ} (n : ℕ) (i : Fin k → ℕ) : ℕ :=
  ∏ m ∈ Finset.range (k + 1), (bound n i (m + 1) - bound n i m).factorial

/-- **Bapat–Beg theorem.**

Line-by-line mapping from the source quote:
* "X_1, …, X_n … real valued random variables": `X : Fin n → Ω → ℝ` on a probability space `(Ω, P)`
  (`IsProbabilityMeasure P`), each `X j` measurable. `X_{j+1}` of the source is `X j` (0-based).
* "independent": `iIndepFun X P` (mutual independence).
* "cumulative distribution functions F_1(x), …, F_n(x)": `F j x := P.real {ω | X j ω ≤ x}`, i.e.
  `Pr(X_{j+1} ≤ x)`, written inline below. No continuity is assumed ("Remarks").
* "order statistics X_(1), …, X_(n)": `orderStat X r` is `X_(r+1)` (the `(r+1)`-th smallest; ties allowed).
* "n_1 < n_2 < ⋯ < n_k": `ns : Fin k → Fin n`, `StrictMono ns`, with `n_{t+1} = ns t + 1` (0-based ranks,
  so `1 ≤ n_t ≤ n` is built in). `k ≥ 1`: `0 < k` (the source uses `x_1` and `x_k`).
* "x_1 < x_2 < ⋯ < x_k": `xs : Fin k → ℝ`, `StrictMono xs`; `x_{t+1} = xs t`.
* "Pr(X_(n_1) ≤ x_1 ∧ ⋯ ∧ X_(n_k) ≤ x_k)": `P.real {ω | ∀ t, orderStat X (ns t) ω ≤ xs t}`.
* "∑_{i_k=n_k}^{n} ⋯ ∑_{i_2=n_2}^{i_3} ∑_{i_1=n_1}^{i_2}": one sum over tuples `i : Fin k → Fin (n+1)`
  with `n_t ≤ i_t` for every `t` and `i_1 ≤ i_2 ≤ ⋯ ≤ i_k` (`Monotone i`); `i_k ≤ n` comes from
  `Fin (n+1)`. This is exactly the index set of the nested sums (an inner range with `n_t > i_{t+1}` is empty).
  `i_{t+1}` of the source is `(i t : ℕ)`.
* "P_{i_1,…,i_k}(x_1,…,x_k) = per [ … ]": `permTerm F xs i`, the `Matrix.permanent` of the `n × n`
  `blockMatrix`: row `j` has `i_1` columns `F_j(x_1)`, then `i_m - i_{m-1}` columns `F_j(x_m) - F_j(x_{m-1})`
  for `m = 2, …, k`, then `n - i_k` columns `1 - F_j(x_k)` (the source's "1−F_1(x_k)" in row 2 is read as
  the evident typo for `1−F_2(x_k)`, per the issue notes).
* "/ (i_1! (i_2−i_1)! ⋯ (n−i_k)!)": division by `denom n i` (cast to `ℝ`).
* The identity is an equality of real numbers. -/
def Statement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (X : Fin n → Ω → ℝ), (∀ j, Measurable (X j)) → iIndepFun X P →
    ∀ (k : ℕ) (ns : Fin k → Fin n) (xs : Fin k → ℝ), 0 < k → StrictMono ns → StrictMono xs →
      P.real {ω | ∀ t, orderStat X (ns t) ω ≤ xs t} =
        ∑ i ∈ Finset.univ.filter
            (fun i : Fin k → Fin (n + 1) => (∀ t, (ns t : ℕ) + 1 ≤ (i t : ℕ)) ∧ Monotone i),
          permTerm (fun j x => P.real {ω | X j ω ≤ x}) xs (fun t => (i t : ℕ)) /
            (denom n (fun t => (i t : ℕ)) : ℝ)

/-! ## Sanity section

The hypotheses of `Statement` (a probability space, measurable and independent `X`, `0 < k`, strictly
increasing `ns` and `xs`) can all hold at once: `n = k = 1`, `Ω = Unit` with the Dirac measure. -/

example : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (n : ℕ) (X : Fin n → Ω → ℝ) (k : ℕ) (ns : Fin k → Fin n) (xs : Fin k → ℝ),
    (∀ j, Measurable (X j)) ∧ iIndepFun X P ∧ 0 < k ∧ StrictMono ns ∧ StrictMono xs :=
  ⟨Unit, inferInstance, Measure.dirac (), inferInstance, 1, fun _ _ => 0, 1, fun _ => 0, fun _ => 0,
    fun _ => measurable_const, iIndepFun.of_subsingleton, Nat.one_pos,
    Subsingleton.strictMono _, Subsingleton.strictMono _⟩

/-! Checks that the helpers encode the block layout as intended (`n = 5`, `k = 2`, `i = (2, 4)`):
columns `0,1` are block 0, columns `2,3` block 1, column `4` block 2; widths `2, 2, 1`. -/

example : (List.range 5).map (blockOf (k := 2) ![2, 4]) = [0, 0, 1, 1, 2] := by decide

example : (List.range 4).map (bound (k := 2) 5 ![2, 4]) = [0, 2, 4, 5] := by decide

example : denom (k := 2) 5 ![2, 4] = Nat.factorial 2 * Nat.factorial 2 * Nat.factorial 1 := by decide

/-- Repeated indices give empty middle blocks (`i = (2, 2)`, `n = 3`): columns `0,1` block 0, column `2`
block 2, and the denominator is `2! 0! 1!`. -/
example : (List.range 3).map (blockOf (k := 2) ![2, 2]) = [0, 0, 2] ∧
    denom (k := 2) 3 ![2, 2] = Nat.factorial 2 * Nat.factorial 0 * Nat.factorial 1 := by decide

/-- The row values: block 0 is `F(x_1)`, block 1 is `F(x_2) - F(x_1)`, block 2 is `1 - F(x_2)`. -/
example (F : ℝ → ℝ) (xs : Fin 2 → ℝ) :
    level F xs 1 - level F xs 0 = F (xs 0) ∧
    level F xs 2 - level F xs 1 = F (xs 1) - F (xs 0) ∧
    level F xs 3 - level F xs 2 = 1 - F (xs 1) := by
  simp [level]

end TuriMath.BapatBeg.A
