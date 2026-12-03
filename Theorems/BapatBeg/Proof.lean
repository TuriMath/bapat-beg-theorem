import Theorems.BapatBeg.Equiv

/-!
# Bapat–Beg theorem: proof (Euler)

Plan: every variable `X_j` falls in one of `k+1` bins cut out by `x_1 < … < x_k`. Summing over bin
assignments `b : Fin n → Fin (k+1)` gives the probability; the permanent of the block matrix, divided
by the factorials, counts exactly the assignments with prescribed bin sizes.
-/

namespace TuriMath.BapatBeg

open MeasureTheory ProbabilityTheory Finset

/-- A down-closed predicate along a monotone sequence: `Q (g r)` iff at least `r+1` terms satisfy `Q`. -/
lemma downset_card {α : Type*} [LinearOrder α] {m : ℕ} (g : Fin m → α) (hg : Monotone g)
    (Q : α → Prop) [DecidablePred Q] (hQ : ∀ y y', y' ≤ y → Q y → Q y') (r : Fin m) :
    Q (g r) ↔ (r : ℕ) + 1 ≤ (univ.filter fun c => Q (g c)).card := by
  constructor
  · intro h
    have : (Finset.Iic r) ⊆ univ.filter fun c => Q (g c) := by
      intro c hc
      simp only [mem_Iic] at hc
      simp only [mem_filter, mem_univ, true_and]
      exact hQ _ _ (hg hc) h
    have := Finset.card_le_card this
    simpa using this
  · intro h
    by_contra hn
    have : (univ.filter fun c => Q (g c)) ⊆ Finset.Iio r := by
      intro c hc
      simp only [mem_filter, mem_univ, true_and] at hc
      simp only [mem_Iio]
      by_contra hcr
      exact hn (hQ _ _ (hg (not_lt.1 hcr)) hc)
    have := Finset.card_le_card this
    simp at this
    omega

/-- Number of the `c : Fin n` whose bin is `< m`. -/
def chat {n k : ℕ} (f : Fin n → Fin (k + 1)) (m : ℕ) : ℕ :=
  (univ.filter fun c => (f c : ℕ) < m).card

/-- The bin of column `c` in the block matrix with boundaries `i`. -/
def beta {n k : ℕ} (i : Fin k → ℕ) : Fin n → Fin (k + 1) :=
  fun c => ⟨A.blockOf i c, Nat.lt_succ_of_le (blockOf_le i c)⟩

lemma blockOf_lt_iff {n k : ℕ} (i : Fin k → ℕ) (hi : Monotone i) (c m : ℕ) (hc : c < n)
    (hm : m ≤ k + 1) : A.blockOf i c < m ↔ c < A.bound n i m := by
  by_cases h0 : m = 0
  · subst h0; simp [A.bound]
  by_cases h1 : m = k + 1
  · subst h1
    have := blockOf_le i c
    simp [A.bound, hc]
    omega
  · have hmk : m ≤ k := by omega
    have := downset_card i hi (fun y => y ≤ c) (fun y y' h1 h2 => h2.trans' h1) ⟨m - 1, by omega⟩
    simp only [show m - 1 + 1 = m from by omega] at this
    have e : A.bound n i m = i ⟨m - 1, by omega⟩ := by simp [A.bound, h0, hmk]
    rw [e]
    simp only [A.blockOf]
    omega

lemma chat_beta {n k : ℕ} (i : Fin k → ℕ) (hi : Monotone i) (hn : ∀ t, i t ≤ n) (m : ℕ)
    (hm : m ≤ k + 1) : chat (beta (n := n) i) m = A.bound n i m := by
  have hb : A.bound n i m ≤ n := by
    simp only [A.bound]
    split_ifs
    · exact Nat.zero_le _
    · exact hn _
    · exact le_rfl
  simp only [chat]
  rw [Finset.filter_congr (q := fun c : Fin n => (c : ℕ) < A.bound n i m)
    (fun c _ => by simpa [beta] using blockOf_lt_iff (n := n) i hi c m c.2 hm),
    Fin.card_filter_val_lt]
  omega

/-- Number of `c` with bin exactly `m`. -/
def cnt {n k : ℕ} (f : Fin n → Fin (k + 1)) (m : Fin (k + 1)) : ℕ :=
  (univ.filter fun c => f c = m).card

lemma chat_zero {n k : ℕ} (f : Fin n → Fin (k + 1)) : chat f 0 = 0 := by simp [chat]

lemma chat_top {n k : ℕ} (f : Fin n → Fin (k + 1)) : chat f (k + 1) = n := by
  simp [chat, (f _).2]

lemma chat_succ {n k : ℕ} (f : Fin n → Fin (k + 1)) (m : Fin (k + 1)) :
    chat f ((m : ℕ) + 1) = chat f m + cnt f m := by
  simp only [chat, cnt, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have : (f c : ℕ) = m ↔ f c = m := Fin.val_inj
  split_ifs <;> omega

lemma cnt_eq_iff {n k : ℕ} (f g : Fin n → Fin (k + 1)) :
    (∀ m, cnt f m = cnt g m) ↔ ∀ t : Fin k, chat f ((t : ℕ) + 1) = chat g ((t : ℕ) + 1) := by
  have key : (∀ m, cnt f m = cnt g m) ↔ ∀ m : ℕ, m ≤ k + 1 → chat f m = chat g m := by
    constructor
    · intro h m
      induction m with
      | zero => intro _; rw [chat_zero, chat_zero]
      | succ m ih =>
        intro hm
        have := chat_succ f ⟨m, by omega⟩
        have := chat_succ g ⟨m, by omega⟩
        have := h ⟨m, by omega⟩
        have := ih (by omega)
        simp only at *
        omega
    · intro h m
      have h1 := h ((m : ℕ) + 1) (by omega)
      have h2 := h m (by omega)
      have := chat_succ f m
      have := chat_succ g m
      omega
  rw [key]
  constructor
  · intro h t; exact h _ (by omega)
  · intro h m hm
    by_cases h0 : m = 0
    · subst h0; rw [chat_zero, chat_zero]
    by_cases h1 : m = k + 1
    · subst h1; rw [chat_top, chat_top]
    · have := h ⟨m - 1, by omega⟩
      simpa [show m - 1 + 1 = m from by omega] using this

lemma card_perm {n k : ℕ} (β b : Fin n → Fin (k + 1)) :
    (univ.filter fun σ : Equiv.Perm (Fin n) => β ∘ σ = b).card =
      if (∀ m, cnt b m = cnt β m) then ∏ m, (cnt β m).factorial else 0 := by
  split_ifs with h
  · -- nonempty: a coset of the stabiliser of `β`
    have hex : ∃ τ : Equiv.Perm (Fin n), β ∘ τ = b := by
      have e : ∀ m, {c // b c = m} ≃ {c // β c = m} := fun m =>
        Fintype.equivOfCardEq (by
          simpa [Fintype.card_subtype, cnt] using h m)
      refine ⟨Equiv.ofFiberEquiv e, ?_⟩
      funext c
      exact Equiv.ofFiberEquiv_map e c
    obtain ⟨τ, hτ⟩ := hex
    have hstab := DomMulAct.stabilizer_card β
    simp only [Fintype.card_subtype] at hstab
    have hc : ∏ m, (cnt β m).factorial = (univ.filter fun g : Equiv.Perm (Fin n) => β ∘ g = β).card := by
      rw [hstab]; rfl
    rw [hc]
    refine Finset.card_nbij' (fun σ => σ * τ⁻¹) (fun g => g * τ) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
      funext x
      have := congrFun (hσ.trans hτ.symm) (τ⁻¹ x)
      simpa using this
    · intro g hg
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
      rw [← hτ]
      funext x
      have := congrFun hg (τ x)
      simpa using this
    · intro σ _; simp
    · intro g _; simp
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _ hσ
    apply h
    intro m
    subst hσ
    simp only [cnt]
    refine Finset.card_bij (fun c _ => σ c) ?_ ?_ ?_
    · intro c hc; simpa using hc
    · intro a _ b _ hab; exact σ.injective hab
    · intro c hc
      exact ⟨σ.symm c, by simpa using hc, by simp⟩

lemma denom_eq_prod {n k : ℕ} (i : Fin k → ℕ) (hi : Monotone i) (hn : ∀ t, i t ≤ n) :
    A.denom n i = ∏ m : Fin (k + 1), (cnt (beta (n := n) i) m).factorial := by
  rw [A.denom, ← Fin.prod_univ_eq_prod_range (fun m => (A.bound n i (m + 1) - A.bound n i m).factorial)]
  refine Finset.prod_congr rfl fun m _ => ?_
  have h1 := chat_succ (beta (n := n) i) m
  rw [chat_beta i hi hn _ (by omega), chat_beta i hi hn _ (by omega)] at h1
  congr 1
  omega

theorem perm_eq {n k : ℕ} (p : Fin n → ℕ → ℝ) (i : Fin k → ℕ) (hi : Monotone i)
    (hn : ∀ t, i t ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) (hM : ∀ r c, M r c = p r (A.blockOf i c)) :
    M.permanent = (A.denom n i : ℝ) *
      ∑ b : Fin n → Fin (k + 1), if (∀ t : Fin k, chat b ((t : ℕ) + 1) = i t) then
        ∏ j, p j (b j) else 0 := by
  set G : (Fin n → Fin (k + 1)) → ℝ := fun b => ∏ j, p j (b j) with hG
  have h1 : M.permanent = ∑ σ : Equiv.Perm (Fin n), G (beta i ∘ σ) := by
    rw [Matrix.permanent]
    rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))) (fun σ => G (beta i ∘ σ))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Equiv.inv_apply, hG, hM, Function.comp_apply]
    rw [← Equiv.prod_comp σ (fun j => p j (((beta i (σ⁻¹ j)) : Fin (k + 1)) : ℕ))]
    simp [beta]
  rw [h1, ← Finset.sum_fiberwise (s := univ) (fun σ : Equiv.Perm (Fin n) => beta i ∘ σ)]
  have h2 : ∀ b : Fin n → Fin (k + 1),
      ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => beta i ∘ σ = b), G (beta i ∘ σ) =
        (univ.filter (fun σ : Equiv.Perm (Fin n) => beta i ∘ σ = b)).card * G b := by
    intro b
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun σ hσ => by simp at hσ; rw [hσ]
  simp_rw [h2, card_perm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hc : (∀ m, cnt b m = cnt (beta (n := n) i) m) ↔ ∀ t : Fin k, chat b ((t : ℕ) + 1) = i t := by
    rw [cnt_eq_iff]
    refine forall_congr' fun t => ?_
    rw [chat_beta i hi hn _ (by omega)]
    simp [A.bound]
  by_cases h : ∀ t : Fin k, chat b ((t : ℕ) + 1) = i t
  · rw [if_pos (hc.2 h), if_pos h, denom_eq_prod i hi hn]
  · rw [if_neg (fun h' => h (hc.1 h')), if_neg h]; simp

lemma chat_mono {n k : ℕ} (b : Fin n → Fin (k + 1)) {m m' : ℕ} (h : m ≤ m') : chat b m ≤ chat b m' := by
  apply Finset.card_le_card
  intro c hc
  simp only [mem_filter, mem_univ, true_and] at hc ⊢
  omega

lemma chat_le {n k : ℕ} (b : Fin n → Fin (k + 1)) (m : ℕ) : chat b m ≤ n := by
  unfold chat
  have := Finset.card_le_univ (univ.filter fun c => (b c : ℕ) < m)
  simpa using this

theorem alg_sum {n k : ℕ} (p : Fin n → ℕ → ℝ) (ns : Fin k → Fin n) :
    ∑ i ∈ univ.filter
        (fun i : Fin k → Fin (n + 1) => (∀ t, (ns t : ℕ) + 1 ≤ (i t : ℕ)) ∧ Monotone i),
      (Matrix.of fun r c : Fin n => p r (A.blockOf (fun t => (i t : ℕ)) c)).permanent /
        (A.denom n (fun t => (i t : ℕ)) : ℝ) =
    ∑ b ∈ univ.filter (fun b : Fin n → Fin (k + 1) => ∀ t : Fin k, (ns t : ℕ) + 1 ≤ chat b ((t : ℕ) + 1)),
      ∏ j, p j (b j) := by
  set I := univ.filter
        (fun i : Fin k → Fin (n + 1) => (∀ t, (ns t : ℕ) + 1 ≤ (i t : ℕ)) ∧ Monotone i) with hI
  have hperm : ∀ i ∈ I, (Matrix.of fun r c : Fin n => p r (A.blockOf (fun t => (i t : ℕ)) c)).permanent /
        (A.denom n (fun t => (i t : ℕ)) : ℝ) =
      ∑ b : Fin n → Fin (k + 1), if (∀ t : Fin k, chat b ((t : ℕ) + 1) = (i t : ℕ)) then
        ∏ j, p j (b j) else 0 := by
    intro i hi
    simp only [hI, mem_filter, mem_univ, true_and] at hi
    have hmono : Monotone (fun t => (i t : ℕ)) := fun a b h => Fin.val_fin_le.2 (hi.2 h)
    have hle : ∀ t, (i t : ℕ) ≤ n := fun t => Nat.lt_succ_iff.1 (i t).2
    rw [perm_eq p (fun t => (i t : ℕ)) hmono hle (Matrix.of fun r c : Fin n => p r (A.blockOf (fun t => (i t : ℕ)) c)) (fun r c => rfl)]
    have hpos : (A.denom n (fun t => (i t : ℕ)) : ℝ) ≠ 0 := by
      rw [denom_eq_prod _ hmono hle]
      exact_mod_cast (Finset.prod_pos fun m _ => Nat.factorial_pos _).ne'
    field_simp
  rw [Finset.sum_congr rfl hperm, Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  let ib : Fin k → Fin (n + 1) := fun t => ⟨chat b ((t : ℕ) + 1), Nat.lt_succ_of_le (chat_le b _)⟩
  have hcond : ∀ i : Fin k → Fin (n + 1), (∀ t : Fin k, chat b ((t : ℕ) + 1) = (i t : ℕ)) ↔ i = ib := by
    intro i
    constructor
    · intro h; funext t; exact Fin.ext (h t).symm
    · rintro rfl t; rfl
  simp_rw [hcond]
  rw [Finset.sum_ite_eq' I ib]
  have hmem : ib ∈ I ↔ ∀ t : Fin k, (ns t : ℕ) + 1 ≤ chat b ((t : ℕ) + 1) := by
    simp only [hI, mem_filter, mem_univ, true_and]
    constructor
    · intro h t; exact h.1 t
    · intro h
      refine ⟨h, fun a c hac => ?_⟩
      exact chat_mono b (Nat.succ_le_succ (Fin.val_fin_le.2 hac))
  by_cases h : ∀ t : Fin k, (ns t : ℕ) + 1 ≤ chat b ((t : ℕ) + 1)
  · rw [if_pos (hmem.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hmem.1 h')), if_neg h]

/-! ## Probability side -/

/-- The bin of a real `x`: the number of cut points strictly below `x`. -/
noncomputable def binOf {k : ℕ} (xs : Fin k → ℝ) (x : ℝ) : Fin (k + 1) :=
  ⟨(univ.filter fun s : Fin k => xs s < x).card, Nat.lt_succ_of_le (by
    simpa using Finset.card_le_univ (univ.filter fun s : Fin k => xs s < x))⟩

lemma binOf_lt_succ_iff {k : ℕ} (xs : Fin k → ℝ) (hxs : StrictMono xs) (x : ℝ) (t : Fin k) :
    x ≤ xs t ↔ (binOf xs x : ℕ) < (t : ℕ) + 1 := by
  have := downset_card xs hxs.monotone (fun y => y < x) (fun y y' h1 h2 => lt_of_le_of_lt h1 h2) t
  simp only [binOf]
  rw [← not_lt, this]
  omega

/-- The set of reals with bin `< m`. -/
def Lset {k : ℕ} (xs : Fin k → ℝ) (m : ℕ) : Set ℝ :=
  if h0 : m = 0 then ∅ else if h : m ≤ k then Set.Iic (xs ⟨m - 1, by omega⟩) else Set.univ

lemma mem_Lset {k : ℕ} (xs : Fin k → ℝ) (hxs : StrictMono xs) (m : ℕ) (hm : m ≤ k + 1) (x : ℝ) :
    x ∈ Lset xs m ↔ (binOf xs x : ℕ) < m := by
  have hb : (binOf xs x : ℕ) ≤ k := Nat.lt_succ_iff.1 (binOf xs x).2
  by_cases h0 : m = 0
  · subst h0; simp [Lset]
  by_cases h : m ≤ k
  · simp only [Lset, h0, h, dif_neg, dif_pos, not_false_eq_true, Set.mem_Iic]
    rw [binOf_lt_succ_iff xs hxs x ⟨m - 1, by omega⟩]
    simp only [show m - 1 + 1 = m from by omega]
  · simp only [Lset, h0, h, dif_neg, not_false_eq_true, Set.mem_univ, true_iff]
    omega

lemma measurableSet_Lset {k : ℕ} (xs : Fin k → ℝ) (m : ℕ) : MeasurableSet (Lset xs m) := by
  unfold Lset
  split_ifs
  · exact MeasurableSet.empty
  · exact measurableSet_Iic
  · exact MeasurableSet.univ

section prob

variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {n k : ℕ}
  (X : Fin n → Ω → ℝ) (xs : Fin k → ℝ)

lemma real_Lset (j : Fin n) (m : ℕ) :
    P.real (X j ⁻¹' Lset xs m) = A.level (fun x => P.real {ω | X j ω ≤ x}) xs m := by
  unfold Lset A.level
  split_ifs
  · simp
  · rfl
  · simp

lemma real_bin (hxs : StrictMono xs) (hX : ∀ j, Measurable (X j)) (j : Fin n) (m : Fin (k + 1)) :
    P.real {ω | binOf xs (X j ω) = m} =
      A.level (fun x => P.real {ω | X j ω ≤ x}) xs ((m : ℕ) + 1) -
        A.level (fun x => P.real {ω | X j ω ≤ x}) xs m := by
  have hm : (m : ℕ) < k + 1 := m.2
  have e : {ω | binOf xs (X j ω) = m} = X j ⁻¹' Lset xs ((m : ℕ) + 1) \ X j ⁻¹' Lset xs m := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_diff, Set.mem_preimage]
    rw [mem_Lset xs hxs _ (by omega), mem_Lset xs hxs _ (by omega), Fin.ext_iff]
    omega
  rw [e, measureReal_diff, real_Lset P X xs, real_Lset P X xs]
  · intro ω hω
    simp only [Set.mem_preimage] at hω ⊢
    rw [mem_Lset xs hxs _ (by omega)] at hω
    rw [mem_Lset xs hxs _ (by omega)]
    omega
  · exact (hX j) (measurableSet_Lset xs _)

lemma real_joint (hxs : StrictMono xs) (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X P)
    (b : Fin n → Fin (k + 1)) :
    P.real {ω | ∀ j, binOf xs (X j ω) = b j} =
      ∏ j, (A.level (fun x => P.real {ω | X j ω ≤ x}) xs ((b j : ℕ) + 1) -
        A.level (fun x => P.real {ω | X j ω ≤ x}) xs (b j)) := by
  have e : ∀ j, {ω | binOf xs (X j ω) = b j} =
      X j ⁻¹' (Lset xs ((b j : ℕ) + 1) \ Lset xs (b j)) := by
    intro j
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_diff, Set.mem_preimage]
    have hm : ((b j : Fin (k + 1)) : ℕ) < k + 1 := (b j).2
    rw [mem_Lset xs hxs _ (by omega), mem_Lset xs hxs _ (by omega), Fin.ext_iff]
    omega
  have e2 : {ω | ∀ j, binOf xs (X j ω) = b j} = ⋂ j, {ω | binOf xs (X j ω) = b j} := by
    ext ω; simp
  rw [e2, Measure.real, hind.meas_iInter (s := fun j => {ω | binOf xs (X j ω) = b j}) ?_,
    ENNReal.toReal_prod]
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Measure.real, real_bin P X xs hxs hX j (b j)]
  · intro j
    rw [e j]
    exact ⟨_, (measurableSet_Lset xs _).diff (measurableSet_Lset xs _), rfl⟩

lemma orderStat_le_iff (r : Fin n) (ω : Ω) (x : ℝ) :
    A.orderStat X r ω ≤ x ↔ (r : ℕ) + 1 ≤ (univ.filter fun j => X j ω ≤ x).card := by
  have h := downset_card (fun c => X (Tuple.sort (fun i => X i ω) c) ω)
    (Tuple.monotone_sort (fun i => X i ω)) (fun y => y ≤ x) (fun y y' h1 h2 => h2.trans' h1) r
  have hc : (univ.filter fun c => X (Tuple.sort (fun i => X i ω) c) ω ≤ x).card =
      (univ.filter fun j => X j ω ≤ x).card := by
    refine Finset.card_bij (fun c _ => Tuple.sort (fun i => X i ω) c) ?_ ?_ ?_
    · intro c hc; simpa using hc
    · intro a _ b _ hab; exact (Tuple.sort (fun i => X i ω)).injective hab
    · intro j hj
      exact ⟨(Tuple.sort (fun i => X i ω)).symm j, by simpa using hj, by simp⟩
  rw [← hc]
  exact h

lemma event_eq (hxs : StrictMono xs) (ns : Fin k → Fin n) :
    {ω | ∀ t, A.orderStat X (ns t) ω ≤ xs t} =
      ⋃ b ∈ univ.filter (fun b : Fin n → Fin (k + 1) =>
          ∀ t : Fin k, (ns t : ℕ) + 1 ≤ chat b ((t : ℕ) + 1)),
        {ω | ∀ j, binOf xs (X j ω) = b j} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_filter, mem_univ, true_and, exists_prop]
  constructor
  · intro h
    refine ⟨fun j => binOf xs (X j ω), fun t => ?_, fun j => rfl⟩
    have := (orderStat_le_iff X (ns t) ω (xs t)).1 (h t)
    convert this using 2
    simp only [chat]
    exact congrArg Finset.card (Finset.filter_congr fun j _ => (binOf_lt_succ_iff xs hxs (X j ω) t).symm)
  · rintro ⟨b, hb, hω⟩ t
    rw [orderStat_le_iff]
    have := hb t
    have e : chat b ((t : ℕ) + 1) = (univ.filter fun j => X j ω ≤ xs t).card := by
      simp only [chat]
      refine congrArg Finset.card (Finset.filter_congr fun j _ => ?_)
      rw [← hω j]; exact (binOf_lt_succ_iff xs hxs _ t).symm
    omega

end prob

/-- **Bapat–Beg theorem** (statement A). -/
theorem main : A.Statement := by
  intro Ω _ P _ n X hX hind k ns xs _ _ hxs
  rw [event_eq X xs hxs ns]
  set Good := univ.filter (fun b : Fin n → Fin (k + 1) =>
          ∀ t : Fin k, (ns t : ℕ) + 1 ≤ chat b ((t : ℕ) + 1)) with hGood
  have hmeas : ∀ b : Fin n → Fin (k + 1), MeasurableSet {ω | ∀ j, binOf xs (X j ω) = b j} := by
    intro b
    have e : {ω | ∀ j, binOf xs (X j ω) = b j} =
        ⋂ j, X j ⁻¹' (Lset xs ((b j : ℕ) + 1) \ Lset xs (b j)) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_diff]
      refine forall_congr' fun j => ?_
      have hm : ((b j : Fin (k + 1)) : ℕ) < k + 1 := (b j).2
      rw [mem_Lset xs hxs _ (by omega), mem_Lset xs hxs _ (by omega), Fin.ext_iff]
      omega
    rw [e]
    exact MeasurableSet.iInter fun j =>
      hX j ((measurableSet_Lset xs _).diff (measurableSet_Lset xs _))
  rw [measureReal_biUnion_finset]
  · have := alg_sum (fun j m => A.level (fun x => P.real {ω | X j ω ≤ x}) xs (m + 1) -
      A.level (fun x => P.real {ω | X j ω ≤ x}) xs m) ns
    refine Eq.trans (Finset.sum_congr rfl fun b _ => real_joint P X xs hxs hX hind b) ?_
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rfl
  · intro b _ b' _ hbb'
    refine Set.disjoint_left.2 fun ω h1 h2 => hbb' ?_
    funext j
    rw [← h1 j, ← h2 j]
  · intro b _; exact hmeas b

end TuriMath.BapatBeg
