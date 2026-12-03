import Theorems.BapatBeg.A
import Theorems.BapatBeg.B

namespace TuriMath.BapatBeg

open MeasureTheory ProbabilityTheory

/-- Write the tuple `i : Fin j → ℕ` into positions `1, …, j` of `acc`. -/
def patch (acc : ℕ → ℕ) (j : ℕ) (i : Fin j → ℕ) : ℕ → ℕ :=
  fun m => if h : 1 ≤ m ∧ m ≤ j then i ⟨m - 1, by omega⟩ else acc m

/-- Index set of the nested sum. -/
def S (lo : ℕ → ℕ) (N j upper : ℕ) : Finset (Fin j → ℕ) :=
  (Fintype.piFinset fun _ : Fin j => Finset.range (N + 1)).filter
    (fun i => (∀ t : Fin j, lo ((t : ℕ) + 1) ≤ i t) ∧ Monotone i ∧ ∀ t, i t ≤ upper)

lemma monotone_snoc {j : ℕ} (i : Fin j → ℕ) (t : ℕ) :
    Monotone (Fin.snoc (α := fun _ => ℕ) i t) ↔ Monotone i ∧ ∀ s, i s ≤ t := by
  constructor
  · intro h
    refine ⟨fun a b hab => ?_, fun s => ?_⟩
    · have := h (Fin.castSucc_le_castSucc_iff.2 hab)
      simpa using this
    · have := h (Fin.le_last (Fin.castSucc s))
      simpa using this
  · rintro ⟨h1, h2⟩ a b hab
    induction b using Fin.lastCases with
    | last =>
      induction a using Fin.lastCases with
      | last => exact le_rfl
      | cast a => simpa using h2 a
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (by simp [Fin.le_def])
      | cast a => simpa using h1 (Fin.castSucc_le_castSucc_iff.1 hab)

lemma patch_snoc (acc : ℕ → ℕ) (j : ℕ) (i : Fin j → ℕ) (t : ℕ) :
    patch acc (j + 1) (Fin.snoc (α := fun _ => ℕ) i t) = patch (Function.update acc (j + 1) t) j i := by
  funext m
  simp only [patch, Function.update]
  by_cases h1 : 1 ≤ m
  · by_cases h2 : m ≤ j
    · have h3 : m ≠ j + 1 := by omega
      have h4 : m - 1 < j := by omega
      have h5 : m ≤ j + 1 := by omega
      simp [Fin.snoc, h1, h2, h4, h5]
    · by_cases h3 : m = j + 1
      · subst h3; simp [Fin.snoc]
      · have : ¬ m ≤ j + 1 := by omega
        simp [h2, h3, this]
  · have : m = 0 := by omega
    subst this; simp

theorem nestedSumAux_eq (lo : ℕ → ℕ) (f : (ℕ → ℕ) → ℝ) (N : ℕ) :
    ∀ (j upper : ℕ) (acc : ℕ → ℕ), upper ≤ N →
      B.nestedSumAux lo f j upper acc = ∑ i ∈ S lo N j upper, f (patch acc j i) := by
  intro j
  induction j with
  | zero =>
    intro upper acc _
    have : S lo N 0 upper = {Fin.elim0} := by
      ext i; simp only [S, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun _ => Subsingleton.elim _ _, fun h => by
        subst h; exact ⟨Fintype.mem_piFinset.2 (fun t => t.elim0), fun t => t.elim0, fun a => a.elim0, fun t => t.elim0⟩⟩
    rw [this, Finset.sum_singleton, B.nestedSumAux]
    congr 1; funext m; simp only [patch]; split_ifs with h <;> first | rfl | omega
  | succ j ih =>
    intro upper acc hu
    rw [B.nestedSumAux]
    have e : ∀ t ∈ Finset.Icc (lo (j + 1)) upper, B.nestedSumAux lo f j t (Function.update acc (j + 1) t)
        = ∑ i ∈ S lo N j t, f (patch (Function.update acc (j + 1) t) j i) := fun t ht =>
      ih t _ (by have := (Finset.mem_Icc.1 ht).2; omega)
    rw [Finset.sum_congr rfl e, ← Finset.sum_sigma
      (Finset.Icc (lo (j + 1)) upper) (fun t => S lo N j t)
      (fun x => f (patch (Function.update acc (j + 1) x.1) j x.2))]
    symm
    refine Finset.sum_nbij' (fun i => ⟨i (Fin.last j), Fin.init i⟩)
      (fun x => Fin.snoc (α := fun _ => ℕ) x.2 x.1) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hi
      obtain ⟨h0, h1, h2, h3⟩ := hi
      simp only [Finset.mem_sigma, Finset.mem_Icc, S, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_range]
      refine ⟨⟨by simpa using h1 (Fin.last j), h3 _⟩, fun t => h0 _, fun t => h1 t.castSucc, ?_, fun t => ?_⟩
      · intro a b hab; exact h2 (Fin.castSucc_le_castSucc_iff.2 hab)
      · exact h2 (Fin.le_last _)
    · rintro ⟨t, i⟩ hi
      simp only [Finset.mem_sigma, Finset.mem_Icc, S, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_range] at hi
      obtain ⟨⟨ht1, ht2⟩, h0, h1, h2, h3⟩ := hi
      simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      refine ⟨fun s => ?_, fun s => ?_, (monotone_snoc i t).2 ⟨h2, h3⟩, fun s => ?_⟩
      · induction s using Fin.lastCases with
        | last => simp; omega
        | cast s => simp; have := h3 s; have := h0 s; omega
      · induction s using Fin.lastCases with
        | last => simpa using ht1
        | cast s => simpa using h1 s
      · induction s using Fin.lastCases with
        | last => simpa using ht2
        | cast s => simpa using (h3 s).trans ht2
    · intro i hi; funext s
      induction s using Fin.lastCases with
      | last => simp
      | cast s => simp only [Fin.snoc_castSucc]; rfl
    · rintro ⟨t, i⟩ hi
      simp [Fin.init]
    · intro i hi
      simp only [Fin.init]
      rw [← patch_snoc]
      congr 2
      funext s
      induction s using Fin.lastCases with
      | last => simp
      | cast s => simp only [Fin.snoc_castSucc]; rfl

lemma sortedValues_eq {Ω : Type} {n : ℕ} (X : Fin n → Ω → ℝ) (ω : Ω) :
    B.sortedValues X ω = List.ofFn (fun r => X (Tuple.sort (fun i => X i ω) r) ω) := by
  have hl : (List.ofFn (fun r => X (Tuple.sort (fun i => X i ω) r) ω)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_ofFn]
    intro a b hab
    exact Tuple.monotone_sort (fun i => X i ω) hab.le
  have hs : (B.sortedValues X ω).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  refine List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h1 h2) hs hl ?_
  rw [← Multiset.coe_eq_coe]
  have h1 : ((B.sortedValues X ω : List ℝ) : Multiset ℝ) = Finset.univ.val.map fun r : Fin n => X r ω :=
    Multiset.sort_eq _ _
  rw [h1, ← Fin.univ_val_map (fun r => X (Tuple.sort (fun i => X i ω) r) ω)]
  have := congrArg Finset.val (Finset.map_univ_equiv (Tuple.sort (fun i => X i ω)))
  rw [Finset.map_val] at this
  conv_lhs => rw [← this]
  rw [Multiset.map_map]
  rfl

lemma orderStat_eq {Ω : Type} {n : ℕ} (X : Fin n → Ω → ℝ) (r : Fin n) (ω : Ω) :
    A.orderStat X r ω = B.orderStat X ω ((r : ℕ) + 1) := by
  simp [B.orderStat, sortedValues_eq, A.orderStat]

lemma ext_apply {k : ℕ} (i : Fin k → ℕ) (t : Fin k) : patch (fun _ => 0) k i ((t : ℕ) + 1) = i t := by
  simp [patch]

lemma block_eq {k : ℕ} (i : Fin k → ℕ) (c : ℕ) :
    B.block k (patch (fun _ => 0) k i) c = A.blockOf i c + 1 := by
  rw [B.block, add_comm, A.blockOf]
  congr 1
  symm
  refine Finset.card_nbij (fun t => (t : ℕ) + 1) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, Set.mem_ofPred_eq] at ht ⊢
    exact ⟨⟨by omega, by omega⟩, by rw [ext_apply]; exact ht⟩
  · intro a _ b _ h; exact Fin.ext (by simpa using h)
  · intro m hm
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hm
    obtain ⟨⟨h1, h2⟩, h3⟩ := hm
    refine ⟨⟨m - 1, by omega⟩, ?_, by simp; omega⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    have := ext_apply i ⟨m - 1, by omega⟩
    simp only [show m - 1 + 1 = m from by omega] at this
    rw [← this]; exact h3

lemma blockOf_le {k : ℕ} (i : Fin k → ℕ) (c : ℕ) : A.blockOf i c ≤ k := by
  simpa [A.blockOf] using Finset.card_le_univ (Finset.univ.filter (fun t : Fin k => i t ≤ c))

lemma entry_eq {k : ℕ} (hk : 0 < k) (F : ℝ → ℝ) (xsA : Fin k → ℝ) (xsB : ℕ → ℝ)
    (hx : ∀ t : Fin k, xsB ((t : ℕ) + 1) = xsA t) (m : ℕ) (hm : m ≤ k) :
    A.level F xsA (m + 1) - A.level F xsA m =
      (if m + 1 = 1 then F (xsB 1) else if m + 1 = k + 1 then 1 - F (xsB k)
        else F (xsB (m + 1)) - F (xsB (m + 1 - 1))) := by
  by_cases h0 : m = 0
  · subst h0
    have := hx ⟨0, hk⟩
    simp [A.level, hk, show 1 ≤ k from hk, ← this]
  · by_cases h1 : m = k
    · subst h1
      have := hx ⟨m - 1, by omega⟩
      simp only [show m - 1 + 1 = m from by omega] at this
      simp [A.level, h0, ← this]
    · have e1 := hx ⟨m, by omega⟩
      have e2 := hx ⟨m - 1, by omega⟩
      simp only [show m - 1 + 1 = m from by omega] at e2
      simp [A.level, h0, h1, show m + 1 ≤ k from by omega, hm, e1, e2]

lemma blockMatrix_eq {n k : ℕ} (hk : 0 < k) (F : Fin n → ℝ → ℝ) (xsA : Fin k → ℝ) (xsB : ℕ → ℝ)
    (hx : ∀ t : Fin k, xsB ((t : ℕ) + 1) = xsA t) (i : Fin k → ℕ) :
    A.blockMatrix F xsA i = B.blockMatrix F k xsB (patch (fun _ => 0) k i) := by
  funext r c
  simp only [A.blockMatrix, B.blockMatrix, block_eq]
  exact entry_eq hk (F r) xsA xsB hx _ (blockOf_le i _)

lemma denom_eq {n k : ℕ} (hk : 0 < k) (i : Fin k → ℕ) :
    A.denom n i = B.denom n k (patch (fun _ => 0) k i) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hb : ∀ m, 1 ≤ m → m ≤ k + 1 → A.bound n i m = patch (fun _ => 0) (k + 1) i m := by
    intro m h1 h2
    simp [A.bound, patch, show m ≠ 0 from by omega, h1, h2]
  rw [A.denom, Finset.prod_range_succ', Finset.prod_range_succ, B.denom]
  have hlast : A.bound n i (k + 1) = patch (fun _ => 0) (k + 1) i (k + 1) := hb _ (by omega) le_rfl
  have hfirst : A.bound n i 0 = 0 := by simp [A.bound]
  have hbn : A.bound n i (k + 1 + 1) = n := by simp [A.bound]
  have hmid : ∏ m ∈ Finset.range k, (A.bound n i (m + 1 + 1) - A.bound n i (m + 1)).factorial =
      ∏ m ∈ Finset.Icc 2 (k + 1), (patch (fun _ => 0) (k + 1) i m -
        patch (fun _ => 0) (k + 1) i (m - 1)).factorial := by
    have : Finset.Icc 2 (k + 1) = Finset.Ico 2 (k + 1 + 1) := rfl
    rw [this, Finset.prod_Ico_eq_prod_range]
    simp only [show k + 1 + 1 - 2 = k from by omega]
    refine Finset.prod_congr rfl fun m hm => ?_
    have hm := Finset.mem_range.1 hm
    rw [hb (m + 1 + 1) (by omega) (by omega), hb (m + 1) (by omega) (by omega)]
    simp only [show 2 + m - 1 = m + 1 from by omega, show m + 1 + 1 = 2 + m from by omega]
  rw [hmid, hbn, hlast, hfirst, hb 1 le_rfl (by omega), Nat.sub_zero]
  ring

lemma lhs_eq {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {n k : ℕ} (X : Fin n → Ω → ℝ)
    (nsA : Fin k → Fin n) (xsA : Fin k → ℝ) (nsB : ℕ → ℕ) (xsB : ℕ → ℝ)
    (hn : ∀ t : Fin k, nsB ((t : ℕ) + 1) = (nsA t : ℕ) + 1)
    (hx : ∀ t : Fin k, xsB ((t : ℕ) + 1) = xsA t) :
    P.real {ω | ∀ t, A.orderStat X (nsA t) ω ≤ xsA t} =
      (P {ω | ∀ j ∈ Finset.Icc 1 k, B.orderStat X ω (nsB j) ≤ xsB j}).toReal := by
  rw [Measure.real]
  congr 2
  ext ω
  simp only [Set.mem_ofPred_eq, Finset.mem_Icc]
  constructor
  · intro h j hj
    obtain ⟨h1, h2⟩ := hj
    have := h ⟨j - 1, by omega⟩
    rw [orderStat_eq] at this
    have e1 := hn ⟨j - 1, by omega⟩
    have e2 := hx ⟨j - 1, by omega⟩
    simp only [show j - 1 + 1 = j from by omega] at e1 e2
    rw [e1, e2]; exact this
  · intro h t
    have := h ((t : ℕ) + 1) ⟨by omega, by omega⟩
    rw [hn, hx] at this
    rw [orderStat_eq]; exact this

lemma rhs_eq {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {n k : ℕ} (hk : 0 < k) (X : Fin n → Ω → ℝ)
    (nsA : Fin k → Fin n) (xsA : Fin k → ℝ) (nsB : ℕ → ℕ) (xsB : ℕ → ℝ)
    (hn : ∀ t : Fin k, nsB ((t : ℕ) + 1) = (nsA t : ℕ) + 1)
    (hx : ∀ t : Fin k, xsB ((t : ℕ) + 1) = xsA t) :
    ∑ i ∈ Finset.univ.filter
            (fun i : Fin k → Fin (n + 1) => (∀ t, (nsA t : ℕ) + 1 ≤ (i t : ℕ)) ∧ Monotone i),
          A.permTerm (fun j x => P.real {ω | X j ω ≤ x}) xsA (fun t => (i t : ℕ)) /
            (A.denom n (fun t => (i t : ℕ)) : ℝ) =
      B.nestedSum nsB k n (fun i =>
          (B.blockMatrix (B.cdfOf P X) k xsB i).permanent / (B.denom n k i : ℝ)) := by
  rw [B.nestedSum, nestedSumAux_eq nsB _ n k n _ le_rfl]
  refine Finset.sum_nbij' (fun i t => (i t : ℕ)) (fun i t => (⟨i t % (n + 1), Nat.mod_lt _ (by omega)⟩ : Fin (n + 1)))
    ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun t => by have := (i t).2; omega, fun t => ?_, fun a b hab => hi.2 hab, fun t => by have := (i t).2; omega⟩
    rw [hn]; exact hi.1 t
  · intro i hi
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨h0, h1, h2, h3⟩ := hi
    refine ⟨fun t => ?_, fun a b hab => ?_⟩
    · have := h1 t; rw [hn] at this
      simp only [Nat.mod_eq_of_lt (show i t < n + 1 from by have := h0 t; omega)]; exact this
    · have := h2 hab
      show i a % (n + 1) ≤ i b % (n + 1)
      rw [Nat.mod_eq_of_lt (by have := h0 a; omega), Nat.mod_eq_of_lt (by have := h0 b; omega)]; exact this
  · intro i _; funext t; exact Fin.ext (Nat.mod_eq_of_lt (i t).2)
  · intro i hi
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hi
    funext t
    exact Nat.mod_eq_of_lt (by have := hi.1 t; omega)
  · intro i hi
    simp only [A.permTerm]
    rw [blockMatrix_eq hk _ xsA xsB hx, denom_eq hk]
    rfl
lemma chain_mono (ns : ℕ → ℕ) (k : ℕ) (h : ∀ j, 1 ≤ j → j < k → ns j < ns (j + 1))
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ k) : ns a ≤ ns b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact (ih (by omega)).trans (h b (by omega) (by omega)).le

lemma chain_strict {α : Type} [Preorder α] (ns : ℕ → α) (k : ℕ)
    (h : ∀ j, 1 ≤ j → j < k → ns j < ns (j + 1))
    {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ k) : ns a < ns b := by
  induction b, hab using Nat.le_induction with
  | base => exact h a ha (by omega)
  | succ b hab ih => exact (ih (by omega)).trans (h b (by omega) (by omega))

/-- **Statements A and B are equivalent.** -/
theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA Ω _ P _ n X hm hi k nsB xsB hk h1 hnk hns hxs
    have hmono := fun {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ k) => chain_mono nsB k hns ha hab hb
    have hlo : ∀ t : Fin k, 1 ≤ nsB ((t : ℕ) + 1) := fun t =>
      h1.trans (hmono le_rfl (by omega) (by omega))
    have hhi : ∀ t : Fin k, nsB ((t : ℕ) + 1) ≤ n := fun t =>
      (hmono (by omega) (by omega) le_rfl).trans hnk
    let nsA : Fin k → Fin n := fun t => ⟨nsB ((t : ℕ) + 1) - 1, by have := hlo t; have := hhi t; omega⟩
    let xsA : Fin k → ℝ := fun t => xsB ((t : ℕ) + 1)
    have hn : ∀ t : Fin k, nsB ((t : ℕ) + 1) = (nsA t : ℕ) + 1 := fun t => by
      have := hlo t; simp only [nsA]; omega
    have hx : ∀ t : Fin k, xsB ((t : ℕ) + 1) = xsA t := fun t => rfl
    have smn : StrictMono nsA := by
      intro a b hab
      have := chain_strict nsB k hns (show 1 ≤ (a : ℕ) + 1 from by omega)
        (show (a : ℕ) + 1 < (b : ℕ) + 1 from by simpa using hab) (by omega)
      have e1 := hlo a
      show nsB ((a : ℕ) + 1) - 1 < nsB ((b : ℕ) + 1) - 1
      omega
    have smx : StrictMono xsA := by
      intro a b hab
      exact chain_strict xsB k hxs (show 1 ≤ (a : ℕ) + 1 from by omega)
        (show (a : ℕ) + 1 < (b : ℕ) + 1 from by simpa using hab) (by omega)
    have := hA Ω P n X hm hi k nsA xsA hk smn smx
    rw [lhs_eq P X nsA xsA nsB xsB hn hx, rhs_eq P hk X nsA xsA nsB xsB hn hx] at this
    exact this
  · intro hB Ω _ P _ n X hm hi k nsA xsA hk smn smx
    let nsB : ℕ → ℕ := patch (fun _ => 0) k (fun t => (nsA t : ℕ) + 1)
    let xsB : ℕ → ℝ := fun m => if h : 1 ≤ m ∧ m ≤ k then xsA ⟨m - 1, by omega⟩ else 0
    have hn : ∀ t : Fin k, nsB ((t : ℕ) + 1) = (nsA t : ℕ) + 1 := fun t => ext_apply _ t
    have hx : ∀ t : Fin k, xsB ((t : ℕ) + 1) = xsA t := fun t => by
      simp [xsB]
    have := hB Ω P n X hm hi k nsB xsB hk
      (by have h0 : nsB 1 = (nsA ⟨0, hk⟩ : ℕ) + 1 := hn ⟨0, hk⟩; omega)
      (by
        have := hn ⟨k - 1, by omega⟩
        simp only [show k - 1 + 1 = k from by omega] at this
        rw [this]; have := (nsA ⟨k - 1, by omega⟩).2; omega)
      (fun j h1 h2 => by
        have a := hn ⟨j - 1, by omega⟩
        have b := hn ⟨j, h2⟩
        simp only [show j - 1 + 1 = j from by omega] at a
        rw [a, b]
        have := smn (show (⟨j - 1, by omega⟩ : Fin k) < ⟨j, h2⟩ from by simp [Fin.lt_def]; omega)
        have : (nsA ⟨j - 1, by omega⟩ : ℕ) < nsA ⟨j, h2⟩ := this
        omega)
      (fun j h1 h2 => by
        have a := hx ⟨j - 1, by omega⟩
        have b := hx ⟨j, h2⟩
        simp only [show j - 1 + 1 = j from by omega] at a
        rw [a, b]
        exact smx (show (⟨j - 1, by omega⟩ : Fin k) < ⟨j, h2⟩ from by simp [Fin.lt_def]; omega))
    rw [← lhs_eq P X nsA xsA nsB xsB hn hx, ← rhs_eq P hk X nsA xsA nsB xsB hn hx] at this
    exact this

end TuriMath.BapatBeg
