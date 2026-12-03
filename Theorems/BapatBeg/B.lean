import Mathlib

/-!
# Bapat–Beg theorem, statement B (Gauss, blind)

Source (issue TuriMath/bapat-beg-theorem#1, Wikipedia "Bapat–Beg theorem"; Bapat and Beg,
Sankhyā Ser. A 51 (1989)): for independent real random variables `X_1, …, X_n` with cdfs
`F_1, …, F_n`, the joint cdf of the order statistics `X_(n_1), …, X_(n_k)`
(`n_1 < ⋯ < n_k`, `x_1 < ⋯ < x_k`) is a nested sum of permanents of block matrices divided by
products of factorials. No continuity assumption.

This version is written in an elementary, 1-indexed way, as close to the page as possible.

Mapping, source → Lean (one line each):
* "X_1, …, X_n real valued random variables"      → `X : Fin n → Ω → ℝ`, `∀ i, Measurable (X i)`,
  on a probability space `(Ω, P)`, `IsProbabilityMeasure P`. Variable `X_r` is `X (r-1)`.
* "independent"                                    → `iIndepFun X P` (mutual independence).
* "cumulative distribution functions F_i(x)"       → `cdfOf P X r x = P{X_r ≤ x}` as a real number.
* "X_(1), …, X_(n) the order statistics"          → `orderStat X ω m`: the `m`-th entry (1-indexed)
  of the list of values `X_1 ω, …, X_n ω` sorted increasingly (`Multiset.sort`); ties allowed.
* "n_1 < n_2 < ⋯ < n_k" (with 1 ≤ n_1, n_k ≤ n, k ≥ 1) → `ns : ℕ → ℕ` read at `1, …, k`:
  `1 ≤ k`, `1 ≤ ns 1`, `ns k ≤ n`, `ns j < ns (j+1)` for `1 ≤ j < k`.
* "x_1 < x_2 < ⋯ < x_k"                            → `xs : ℕ → ℝ` read at `1, …, k`, `xs j < xs (j+1)`.
* "Pr(X_(n_1) ≤ x_1 ∧ ⋯ ∧ X_(n_k) ≤ x_k)"          → `(P {ω | ∀ j ∈ [1,k], orderStat X ω (ns j) ≤ xs j}).toReal`.
* "∑_{i_k=n_k}^{n} ⋯ ∑_{i_2=n_2}^{i_3} ∑_{i_1=n_1}^{i_2}" → `nestedSum ns k n`: the outermost sum is
  `i_k ∈ [n_k, n]`, and each `i_j` runs over `[n_j, i_{j+1}]`, recorded in the tuple `i : ℕ → ℕ`.
* "i_1! (i_2−i_1)! ⋯ (n−i_k)!"                     → `denom n k i = i_1! · ∏_{m=2}^{k} (i_m − i_{m−1})! · (n − i_k)!`.
* "the block matrix" (n × n; row r for F_r)        → `blockMatrix`: column `c` (0-indexed) lies in
  block `b = 1 + #{j ∈ [1,k] | i_j ≤ c}`; block 1 (i_1 columns) holds `F_r(x_1)`, block m for
  `2 ≤ m ≤ k` (i_m − i_{m−1} columns) holds `F_r(x_m) − F_r(x_{m−1})`, block k+1 (n − i_k columns)
  holds `1 − F_r(x_k)`. (Row 2's "1−F_1(x_k)" in the source is the typo noted on the issue.)
* "per"                                            → `Matrix.permanent`.
* "P_{i_1,…,i_k} / (…)" summed                     → `nestedSum … (fun i => permanent … / denom …)`.
* "No assumption of continuity"                    → no hypothesis on the `F_r` at all.
-/

namespace TuriMath.BapatBeg.B

open MeasureTheory ProbabilityTheory

/-- `F_r(x) = P{X_r ≤ x}` for the variable with 0-based index `r`, as a real number. -/
noncomputable def cdfOf {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) (r : Fin n) (x : ℝ) : ℝ :=
  (P {ω | X r ω ≤ x}).toReal

/-- The values `X_1 ω, …, X_n ω` sorted increasingly (a list of length `n`, ties kept). -/
noncomputable def sortedValues {Ω : Type} {n : ℕ} (X : Fin n → Ω → ℝ) (ω : Ω) : List ℝ :=
  (Finset.univ.val.map fun r : Fin n => X r ω).sort (· ≤ ·)

/-- The order statistic `X_(m)(ω)`, `m` 1-indexed: the `m`-th smallest of the values.
(For `1 ≤ m ≤ n` the default `0` is never used; see `length_sortedValues` below.) -/
noncomputable def orderStat {Ω : Type} {n : ℕ} (X : Fin n → Ω → ℝ) (ω : Ω) (m : ℕ) : ℝ :=
  (sortedValues X ω).getD (m - 1) 0

/-- The nested sum `∑_{i_j=lo_j}^{upper} ⋯ ∑_{i_1=lo_1}^{i_2} f(i)`: sums over `i_j`, then recurses
with upper limit `i_j` for `i_{j-1}`. The chosen values are written into the tuple `acc`. -/
noncomputable def nestedSumAux (lo : ℕ → ℕ) (f : (ℕ → ℕ) → ℝ) : ℕ → ℕ → (ℕ → ℕ) → ℝ
  | 0, _, acc => f acc
  | j + 1, upper, acc =>
      ∑ t ∈ Finset.Icc (lo (j + 1)) upper, nestedSumAux lo f j t (Function.update acc (j + 1) t)

/-- `∑_{i_k=lo_k}^{n} ∑_{i_{k-1}=lo_{k-1}}^{i_k} ⋯ ∑_{i_1=lo_1}^{i_2} f(i_1, …, i_k)`. -/
noncomputable def nestedSum (lo : ℕ → ℕ) (k n : ℕ) (f : (ℕ → ℕ) → ℝ) : ℝ :=
  nestedSumAux lo f k n (fun _ => 0)

/-- Block number (1 to k+1) of the 0-indexed column `c`: one more than the number of
boundaries `i_1, …, i_k` that are `≤ c`. -/
def block (k : ℕ) (i : ℕ → ℕ) (c : ℕ) : ℕ :=
  1 + ((Finset.Icc 1 k).filter fun j => i j ≤ c).card

/-- The `n × n` block matrix of the source: row `r` belongs to `F_r`, columns split into blocks
of sizes `i_1, i_2 − i_1, …, i_k − i_{k−1}, n − i_k`. -/
noncomputable def blockMatrix {n : ℕ} (F : Fin n → ℝ → ℝ) (k : ℕ) (xs : ℕ → ℝ) (i : ℕ → ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun r c =>
    let b := block k i c.val
    if b = 1 then F r (xs 1)
    else if b = k + 1 then 1 - F r (xs k)
    else F r (xs b) - F r (xs (b - 1))

/-- `i_1! (i_2 − i_1)! ⋯ (i_k − i_{k−1})! (n − i_k)!`. -/
def denom (n k : ℕ) (i : ℕ → ℕ) : ℕ :=
  (i 1).factorial * (∏ m ∈ Finset.Icc 2 k, (i m - i (m - 1)).factorial) * (n - i k).factorial

/-- **Bapat–Beg theorem** (statement B). -/
def Statement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (X : Fin n → Ω → ℝ),
    (∀ r, Measurable (X r)) → iIndepFun X P →
    ∀ (k : ℕ) (ns : ℕ → ℕ) (xs : ℕ → ℝ),
      1 ≤ k → 1 ≤ ns 1 → ns k ≤ n →
      (∀ j, 1 ≤ j → j < k → ns j < ns (j + 1)) →
      (∀ j, 1 ≤ j → j < k → xs j < xs (j + 1)) →
      (P {ω | ∀ j ∈ Finset.Icc 1 k, orderStat X ω (ns j) ≤ xs j}).toReal =
        nestedSum ns k n (fun i =>
          (blockMatrix (cdfOf P X) k xs i).permanent / (denom n k i : ℝ))

/-! ## Sanity section -/

/-- The sorted list has exactly `n` entries, so `orderStat X ω m` for `1 ≤ m ≤ n` is a real entry. -/
theorem length_sortedValues {Ω : Type} {n : ℕ} (X : Fin n → Ω → ℝ) (ω : Ω) :
    (sortedValues X ω).length = n := by
  simp [sortedValues]

/-- All hypotheses hold at once: one variable on a one-point space, `k = 1`, `n_1 = 1`. -/
example : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (n : ℕ) (X : Fin n → Ω → ℝ), (∀ r, Measurable (X r)) ∧ iIndepFun X P ∧
    ∃ (k : ℕ) (ns : ℕ → ℕ) (xs : ℕ → ℝ), 1 ≤ k ∧ 1 ≤ ns 1 ∧ ns k ≤ n ∧
      (∀ j, 1 ≤ j → j < k → ns j < ns (j + 1)) ∧ (∀ j, 1 ≤ j → j < k → xs j < xs (j + 1)) :=
  ⟨Unit, inferInstance, Measure.dirac (), inferInstance, 1, fun _ _ => 0,
    fun _ => measurable_const, iIndepFun.of_subsingleton,
    1, fun _ => 1, fun j => j, le_rfl, le_rfl, le_rfl,
    fun _ h1 h2 => absurd h2 (by omega), fun _ h1 h2 => absurd h2 (by omega)⟩

/-- The hypotheses also hold together with `k = 2` and two variables (n_1 = 1 < n_2 = 2,
x_1 = 0 < x_2 = 1), so the joint (k ≥ 2) case is not vacuous. -/
example : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (X : Fin 2 → Ω → ℝ), (∀ r, Measurable (X r)) ∧ iIndepFun X P ∧
    ∃ (ns : ℕ → ℕ) (xs : ℕ → ℝ), 1 ≤ ns 1 ∧ ns 2 ≤ 2 ∧
      (∀ j, 1 ≤ j → j < 2 → ns j < ns (j + 1)) ∧ (∀ j, 1 ≤ j → j < 2 → xs j < xs (j + 1)) := by
  refine ⟨Fin 2 → ℝ, inferInstance, Measure.pi (fun r : Fin 2 => Measure.dirac (r : ℝ)),
    inferInstance, fun r ω => ω r, fun r => measurable_pi_apply r,
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id),
    fun j => j, fun j => (j : ℝ) - 1, le_rfl, le_rfl, ?_, ?_⟩
  · intro j _ _; simp
  · intro j _ _; push_cast; linarith

/-! ## Concrete checks -/

/-- A 2 × 2 permanent, written out: `a d + b c`. -/
theorem permanent_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A.permanent = A 0 0 * A 1 1 + A 0 1 * A 1 0 := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [Matrix.permanent, h, Finset.sum_pair (by decide)]
  simp [Fin.prod_univ_two]
  ring

/-- n = 2, k = 1, n_1 = 2 (the maximum): only i_1 = 2, `per [[a, a], [b, b]] / 2! = a b`,
i.e. `P(max ≤ x) = F_1(x) F_2(x)`. -/
example (F : Fin 2 → ℝ → ℝ) (xs : ℕ → ℝ) :
    nestedSum (fun _ => 2) 1 2 (fun i =>
      (blockMatrix F 1 xs i).permanent / (denom 2 1 i : ℝ)) = F 0 (xs 1) * F 1 (xs 1) := by
  simp [nestedSum, nestedSumAux, blockMatrix, block, denom, permanent_two]

/-- n = 2, k = 1, n_1 = 1 (the minimum): i_1 = 1 gives `a(1−b) + b(1−a)`, i_1 = 2 gives `a b`;
total `1 − (1−a)(1−b)`, i.e. `P(min ≤ x)`. -/
example (F : Fin 2 → ℝ → ℝ) (xs : ℕ → ℝ) :
    nestedSum (fun _ => 1) 1 2 (fun i =>
      (blockMatrix F 1 xs i).permanent / (denom 2 1 i : ℝ)) =
      1 - (1 - F 0 (xs 1)) * (1 - F 1 (xs 1)) := by
  simp only [nestedSum, nestedSumAux]
  rw [show Finset.Icc 1 2 = {1, 2} from by decide, Finset.sum_pair (by decide)]
  simp [blockMatrix, block, denom, permanent_two, Finset.filter_singleton, Function.update]
  ring

/-- Order statistics on a sample: the values (3, 1, 2) sort to (1, 2, 3). -/
theorem sortedValues_example :
    sortedValues (fun r : Fin 3 => fun _ : Unit => ([3, 1, 2] : List ℝ).getD r 0) () = [1, 2, 3] := by
  have h : (Finset.univ.val.map fun r : Fin 3 => ([3, 1, 2] : List ℝ).getD r 0) =
      (1 : ℝ) ::ₘ (2 : ℝ) ::ₘ {(3 : ℝ)} := by
    rw [Fin.univ_val_map]
    simp only [List.ofFn_succ, List.ofFn_zero]
    norm_num
    exact Multiset.coe_eq_coe.mpr
      ((List.Perm.swap (1 : ℝ) 3 [2]).trans (List.Perm.cons 1 (List.Perm.swap (2 : ℝ) 3 [])))
  rw [sortedValues, h, Multiset.sort_cons, Multiset.sort_cons, Multiset.sort_singleton]
  · norm_num
  · norm_num
/-- So X_(1) = 1, X_(2) = 2, X_(3) = 3 there. -/
example : orderStat (fun r : Fin 3 => fun _ : Unit => ([3, 1, 2] : List ℝ).getD r 0) () 1 = 1 ∧
    orderStat (fun r : Fin 3 => fun _ : Unit => ([3, 1, 2] : List ℝ).getD r 0) () 2 = 2 ∧
    orderStat (fun r : Fin 3 => fun _ : Unit => ([3, 1, 2] : List ℝ).getD r 0) () 3 = 3 := by
  simp only [orderStat, sortedValues_example]
  norm_num

/-- A joint case, n = 2, k = 2, (n_1, n_2) = (1, 2): pairs (i_1, i_2) = (1, 2), (2, 2). With
a_r = F_r(x_1), d_r = F_r(x_2) − F_r(x_1) this is `a_1 d_2 + d_1 a_2 + a_1 a_2`, which equals
`P(min ≤ x_1, max ≤ x_2) = F_1(x_2) F_2(x_2) − d_1 d_2` (both in (x_1, x_2] is the only failure). -/
example (F : Fin 2 → ℝ → ℝ) (xs : ℕ → ℝ) :
    nestedSum (fun j => j) 2 2 (fun i =>
      (blockMatrix F 2 xs i).permanent / (denom 2 2 i : ℝ)) =
      F 0 (xs 2) * F 1 (xs 2) - (F 0 (xs 2) - F 0 (xs 1)) * (F 1 (xs 2) - F 1 (xs 1)) := by
  simp only [nestedSum, nestedSumAux]
  rw [show Finset.Icc 2 2 = {2} from by decide, Finset.sum_singleton,
    show Finset.Icc 1 2 = {1, 2} from by decide, Finset.sum_pair (by decide)]
  have b0 : block 2 (Function.update (Function.update (fun _ => 0) (1 + 1) 2) (0 + 1) 1) 0 = 1 := by
    decide
  have b1 : block 2 (Function.update (Function.update (fun _ => 0) (1 + 1) 2) (0 + 1) 1) 1 = 2 := by
    decide
  have b2 : block 2 (Function.update (Function.update (fun _ => 0) (1 + 1) 2) (0 + 1) 2) 0 = 1 := by
    decide
  have b3 : block 2 (Function.update (Function.update (fun _ => 0) (1 + 1) 2) (0 + 1) 2) 1 = 1 := by
    decide
  have d1 : denom 2 2 (Function.update (Function.update (fun _ => 0) (1 + 1) 2) (0 + 1) 1) = 1 := by
    decide
  have d2 : denom 2 2 (Function.update (Function.update (fun _ => 0) (1 + 1) 2) (0 + 1) 2) = 2 := by
    decide
  simp only [permanent_two, blockMatrix, Fin.val_zero, Fin.val_one, b0, b1, b2, b3, d1, d2]
  norm_num
  ring
end TuriMath.BapatBeg.B
