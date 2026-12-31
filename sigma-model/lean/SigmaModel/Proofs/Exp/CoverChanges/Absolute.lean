module

public import SigmaModel.Proofs.Exp.Joining.Proof

/-!
# Absolute bounds for changes in the cover (L1743–L1748)

The marked weights are amplified to the common smallness scale before applying the
connected-set bound of L1703–L1711. A marked entry restores the original amplitude.
-/

public section

namespace SigmaModel

open Bg.Polymer Finset

namespace CoverChangesProof

open Classical

private theorem exp_sub_one_bound {𝕜 : Type} [RCLike 𝕜] (z : 𝕜) (hz : ‖z‖ ≤ 1) :
    ‖NormedSpace.exp z - 1‖ ≤ 2 * ‖z‖ := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h | h
  · let e := RCLike.realRingEquiv h
    have he : ∀ x : 𝕜, ‖e x‖ = ‖x‖ := (RCLike.realLinearIsometryEquiv h).norm_map
    have hc : Continuous e := (RCLike.realLinearIsometryEquiv h).continuous
    rw [← he (NormedSpace.exp z - 1), map_sub, map_one, NormedSpace.map_exp e hc,
      ← Real.exp_eq_exp_ℝ]
    exact Real.abs_exp_sub_one_le (by rw [← Real.norm_eq_abs, he]; exact hz) |>.trans_eq
      (by rw [← Real.norm_eq_abs, he])
  · let e := RCLike.complexRingEquiv h
    have he : ∀ x : 𝕜, ‖e x‖ = ‖x‖ := (RCLike.complexLinearIsometryEquiv h).norm_map
    have hc : Continuous e := (RCLike.complexLinearIsometryEquiv h).continuous
    rw [← he (NormedSpace.exp z - 1), map_sub, map_one, NormedSpace.map_exp e hc,
      ← Complex.exp_eq_exp_ℂ, ← he z]
    exact Complex.norm_exp_sub_one_le (by rwa [he])

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G I : Type} [AddCommGroup G]

private theorem nonempty_of_active {T : Periods G} {P : Finset G} {J : Finset (EdgeOf G)}
    (hJ : J.Nonempty) (hP : T.sites J ⊆ P) : P.Nonempty := by
  obtain ⟨e, he⟩ := hJ
  exact ⟨e.1, hP (mem_union_left _ (mem_image_of_mem Prod.fst he))⟩

private theorem site_single {L : Type} {T : Periods G} {M : ℕ} {s b : ℝ}
    {supp : L → Finset G} {a : L → ℝ} (hs : 0 ≤ s) (ha : ∀ l, 0 ≤ a l)
    (h : SiteLe T M s supp a b) (l : L) (hl : (supp l).Nonempty) : a l ≤ b := by
  obtain ⟨y, hy⟩ := hl
  have hh := h y {l} (by simpa)
  simp only [sum_singleton] at hh
  calc
    a l = 1 * a l := (one_mul _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.one_le_exp (by positivity)) (ha l)
    _ ≤ b := hh

omit [AddCommGroup G] in
private theorem join_right_nonempty {supp : I → Finset G}
    {E : Finset (I ⊕ Selections.CorrKey G)}
    (hc : connected (Sum.elim supp Prod.fst) E)
    (hl : ∀ l ∈ E.toLeft, ∃ α ∈ E.toRight, ¬ Disjoint (supp l) α.1) :
    E.toRight.Nonempty := by
  obtain ⟨x⟩ := hc.nonempty
  rcases x with ⟨x, hx⟩
  cases x with
  | inl l =>
    obtain ⟨a, ha, _⟩ := hl l (mem_toLeft.mpr hx)
    exact ⟨a, ha⟩
  | inr a => exact ⟨a, mem_toRight.mpr hx⟩

omit [AddCommGroup G] in
private theorem support_congr {L : Type} {f g : L → Finset G} {E : Finset L}
    (h : ∀ x ∈ E, f x = g x) : supportUnion f E = supportUnion g E :=
  Finset.biUnion_congr rfl h

omit [AddCommGroup G] in
private theorem connected_congr {L : Type} {f g : L → Finset G} {E : Finset L}
    (h : ∀ x ∈ E, f x = g x) : connected f E ↔ connected g E := by
  have hh : (overlapGraph f).induce (E : Set L) = (overlapGraph g).induce (E : Set L) := by
    ext a b
    change (_ ∧ _) ↔ (_ ∧ _)
    simp only [Function.Embedding.subtype_apply, h a a.property, h b b.property]
  unfold connected
  rw [hh]

private theorem bound_product {L : Type} (E : Finset L) (a b : L → ℝ)
    (ν : ℝ) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hle : ∀ x ∈ E, 2 * b x ≤ a x) {x : L} (hx : x ∈ E)
    (hxle : 2 * b x ≤ ν * a x) :
    2 ^ E.card * (∏ x ∈ E, b x) ≤ ν * ∏ x ∈ E, a x := by
  rw [← prod_const, ← prod_mul_distrib,
    ← prod_erase_mul E (fun x => 2 * b x) hx, ← prod_erase_mul E a hx]
  calc
    _ ≤ (∏ y ∈ E.erase x, a y) * (ν * a x) :=
      mul_le_mul (prod_le_prod₀ (fun y _ => mul_nonneg (by norm_num) (hb y))
        (fun y hy => hle y (mem_of_mem_erase hy))) hxle (mul_nonneg (by norm_num) (hb x))
        (prod_nonneg fun y _ => ha y)
    _ = _ := by ring

private noncomputable def pad {L : Type} (f : L → Finset G) (x : L) : Finset G :=
  if (f x).Nonempty then f x else {0}

private theorem site_pad {L : Type} {T : Periods G} {M : ℕ} {s B : ℝ}
    {f : L → Finset G} {a : L → ℝ} (h : SiteLe T M s f a B)
    (hz : ∀ x, ¬ (f x).Nonempty → a x = 0) : SiteLe T M s (pad f) a B := by
  intro y Y hY
  have hf : ∀ x ∈ Y.filter (fun x => (f x).Nonempty), y ∈ f x := by
    intro x hx
    obtain ⟨hx, hn⟩ := mem_filter.mp hx
    simpa only [pad, ite_eq_left hn] using hY x hx
  calc
    _ = ∑ x ∈ Y.filter (fun x => (f x).Nonempty),
        Real.exp (s * T.load M (f x)) * a x := by
      rw [sum_filter]
      apply sum_congr rfl
      intro x _
      by_cases hn : (f x).Nonempty
      · simp [pad, hn]
      · simp [hn, hz x hn]
    _ ≤ B := h y _ hf

private theorem site_sum {L H : Type} {T : Periods G} {M : ℕ} {s B C : ℝ}
    {f : L → Finset G} {g : H → Finset G} {a : L → ℝ} {b : H → ℝ}
    (ha : SiteLe T M s f a B) (hb : SiteLe T M s g b C) :
    SiteLe T M s (Sum.elim f g) (Sum.elim a b) (B + C) := by
  intro y Y hY
  have hl := ha y Y.toLeft (fun x hx => hY (.inl x) (mem_toLeft.mp hx))
  have hr := hb y Y.toRight (fun x hx => hY (.inr x) (mem_toRight.mp hx))
  calc
    _ = ∑ x ∈ Y.toLeft, Real.exp (s * T.load M (f x)) * a x +
        ∑ x ∈ Y.toRight, Real.exp (s * T.load M (g x)) * b x := by
      have he := sum_sumElim Y.toLeft Y.toRight
        (fun x => Real.exp (s * T.load M (f x)) * a x)
        (fun x => Real.exp (s * T.load M (g x)) * b x)
      rw [toLeft_disjSum_toRight] at he
      refine (sum_congr rfl ?_).trans he
      intro x _
      cases x <;> rfl
    _ ≤ _ := add_le_add hl hr

private theorem site_scale {L : Type} {T : Periods G} {M : ℕ} {s B c : ℝ}
    {f : L → Finset G} {a : L → ℝ} (hc : 0 ≤ c) (h : SiteLe T M s f a B) :
    SiteLe T M s f (fun x => c * a x) (c * B) := by
  intro y Y hY
  calc
    _ = c * ∑ x ∈ Y, Real.exp (s * T.load M (f x)) * a x := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h y Y hY) hc

/-- Finite subsums at a site control the absolute majorant restricted to a fixed support. -/
theorem summable_at_support {L : Type} {T : Periods G} {M : ℕ} {s B : ℝ}
    {f : L → Finset G} {a : L → ℝ} (ha : ∀ x, 0 ≤ a x) (hs : 0 ≤ s)
    (h : SiteLe T M s f a B) {P : Finset G} (hP : P.Nonempty) :
    Summable (fun x => if f x = P then a x else 0) := by
  obtain ⟨y, hy⟩ := hP
  apply summable_of_sum_le (c := B) (fun x => by split <;> simp_all)
  intro Y
  rw [← sum_filter]
  calc
    _ ≤ ∑ x ∈ Y.filter (fun x => f x = P), Real.exp (s * T.load M (f x)) * a x :=
      sum_le_sum fun x _ => by
        have hh := mul_le_mul_of_nonneg_right
          (Real.one_le_exp (show 0 ≤ s * T.load M (f x) by positivity)) (ha x)
        simpa only [one_mul] using hh
    _ ≤ B := h y _ (fun x hx => (mem_filter.mp hx).2.symm ▸ hy)

private theorem abs_summand {K : WeightFamily 𝕜 n G} {T : Periods G}
    {M : ℕ} {u s κ : ℝ} {supp : I → Finset G} {D : I → Config G n → 𝕜}
    {k : Selections.CorrKey G → ℝ} {d : I → ℝ}
    (hK : K.IsRegular T M u s κ) (hsupp : ∀ l, (supp l).Nonempty)
    (hk : ∀ P J V, ‖K P J V‖ ≤ k (P, J))
    (hd : ∀ l V, ‖D l V‖ ≤ d l) (hd1 : ∀ l, d l ≤ 1)
    (hb : ∀ x, 0 ≤ Sum.elim (fun l => 2 * d l) k x)
    (P : Finset G) (J : Finset (EdgeOf G)) (E : Finset (I ⊕ Selections.CorrKey G))
    (V : Config G n) :
    ‖joinCoverSummand K supp D P J E V‖ ≤
      if connected (Sum.elim supp Prod.fst) E ∧ E.toRight.Nonempty ∧
        (∀ x ∈ E, (Sum.elim supp Prod.fst x).Nonempty) then
        ∏ x ∈ E, Sum.elim (fun l => 2 * d l) k x else 0 := by
  by_cases hz : joinCoverSummand K supp D P J E V = 0
  · rw [hz, norm_zero]
    split
    · exact prod_nonneg fun x _ => hb x
    · exact le_rfl
  unfold joinCoverSummand at hz ⊢
  split at hz
  · rename_i hE
    rw [ite_eq_left hE]
    have hprod := prod_ne_zero_iff.mp hz
    have hne : ∀ x ∈ E, (Sum.elim supp Prod.fst x).Nonempty := by
      intro x hx
      cases x with
      | inl l => exact hsupp l
      | inr a =>
        have h := hK.active a.1 a.2 V (hprod (.inr a) hx)
        exact nonempty_of_active h.1 h.2.1
    have hh : connected (Sum.elim supp Prod.fst) E ∧ E.toRight.Nonempty ∧
        (∀ x ∈ E, (Sum.elim supp Prod.fst x).Nonempty) :=
      ⟨hE.1, join_right_nonempty hE.1 hE.2.2.1, hne⟩
    rw [ite_eq_left hh, norm_prod]
    apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro x _
    cases x with
    | inl l =>
      exact (exp_sub_one_bound _ ((hd l V).trans (hd1 l))).trans
        (mul_le_mul_of_nonneg_left (hd l V) (by norm_num))
    | inr a => exact hk a.1 a.2 V
  · exact (hz rfl).elim

private theorem trimmed_bound {K : WeightFamily 𝕜 n G} {T : Periods G}
    {M : ℕ} {u s κ : ℝ} (hK : K.IsRegular T M u s κ)
    (V₀ : Config G n) :
    ∃ k : Selections.CorrKey G → ℝ, (∀ a, 0 ≤ k a) ∧
      (∀ P J V, ‖K P J V‖ ≤ k (P, J)) ∧
      SiteLe T M s Prod.fst k κ ∧ (∀ a, ¬ a.1.Nonempty → k a = 0) := by
  obtain ⟨k, hk, hsite⟩ := hK.bound
  let b : Selections.CorrKey G → ℝ := fun a => if a.1.Nonempty then k a.1 a.2 else 0
  have hb : ∀ a, 0 ≤ b a := by
    intro a
    dsimp [b]
    split
    · exact (norm_nonneg (K a.1 a.2 V₀)).trans (hk a.1 a.2 V₀)
    · exact le_rfl
  refine ⟨b, hb, ?_, ?_, ?_⟩
  · intro P J V
    dsimp [b]
    split
    · exact hk P J V
    · rename_i hP
      have hz : K P J V = 0 := by
        by_contra hn
        exact hP (nonempty_of_active (hK.active P J V hn).1 (hK.active P J V hn).2.1)
      simp [hz]
  · intro y Y hY
    have h := hsite y Y hY
    refine le_trans (le_of_eq ?_) h
    apply sum_congr rfl
    intro a ha
    simp [b, show a.1.Nonempty from ⟨y, hY a ha⟩]
  · intro a ha
    simp [b, ha]

private theorem absolute_completion {K : WeightFamily 𝕜 n G} {supp : I → Finset G}
    {D : I → Config G n → 𝕜} {T : Periods G} {M : ℕ} {s B : ℝ}
    (hs : 0 ≤ s) (N : Finset (I ⊕ Selections.CorrKey G) → ℝ) (hN : ∀ E, 0 ≤ N E)
    (hbd : ∀ P J E V, ‖joinCoverSummand K supp D P J E V‖ ≤ N E)
    (hsite : SiteLe T M s (supportUnion (Sum.elim supp Prod.fst))
      (fun E => 2 ^ E.card * N E) B)
    (hzero : ∀ E, ¬ (supportUnion (Sum.elim supp Prod.fst) E).Nonempty → N E = 0)
    (P : Finset G) (J : Finset (EdgeOf G)) (V : Config G n) :
    Summable fun E => ‖joinCoverSummand K supp D P J E V‖ := by
  let f : Finset (I ⊕ Selections.CorrKey G) → Finset G :=
    supportUnion (Sum.elim supp Prod.fst)
  have hh : ∀ E, ‖joinCoverSummand K supp D P J E V‖ ≤
      if f E = P then 2 ^ E.card * N E else 0 := by
    intro E
    by_cases h : f E = P
    · rw [ite_eq_left h]
      refine (hbd P J E V).trans ?_
      have he : (1 : ℝ) ≤ 2 ^ E.card := one_le_pow₀ (by norm_num)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right he (hN E)
    · rw [ite_eq_right h]
      have h' : supportUnion (Sum.elim supp Prod.fst) E ≠ P := h
      simp [joinCoverSummand, h']
  by_cases hP : P.Nonempty
  · exact (summable_at_support (fun E => mul_nonneg (by positivity) (hN E)) hs hsite hP)
      |>.of_nonneg_of_le (fun _ => norm_nonneg _) hh
  · have hzero' : ∀ E, ‖joinCoverSummand K supp D P J E V‖ = 0 := by
      intro E
      apply le_antisymm _ (norm_nonneg _)
      refine (hh E).trans ?_
      split
      · rename_i he
        have hn : ¬ (f E).Nonempty := he.symm ▸ hP
        simp [hzero E hn]
      · exact le_rfl
    simpa only [hzero'] using
      (summable_zero : Summable (fun _ : Finset (I ⊕ Selections.CorrKey G) => (0 : ℝ)))

private theorem site_estimate {T : Periods G} {M : ℕ} {s s₁ A B ν : ℝ}
    {f : I ⊕ Selections.CorrKey G → Finset G} {a w : I ⊕ Selections.CorrKey G → ℝ}
    (hjoin : ∀ (G' Λ : Type) [AddCommGroup G'] (T' : Periods G') (M' : ℕ)
      (supp : Λ → Finset G') (a : Λ → ℝ) (ε : ℝ), 1 ≤ M' →
      (∀ l, (supp l).Nonempty) → (∀ l, 0 ≤ a l) → SiteLe T' M' s₁ supp a ε →
      A * (M' : ℝ) ^ 2 * ε ≤ 1 → ∀ (y : G') (Y : Finset (Finset Λ)),
      (∀ D ∈ Y, connected supp D ∧ y ∈ supportUnion supp D) →
      ∑ D ∈ Y, Real.exp (s * T'.load M' (supportUnion supp D)) *
        (∑ l ∈ D, (T'.load M' (supp l) : ℝ)) ^ (0 : ℕ) * ∏ l ∈ D, a l ≤ A * ε)
    (hM : 1 ≤ M) (hν : 0 ≤ ν) (ha : ∀ x, 0 ≤ a x) (hw : ∀ x, 0 ≤ w x)
    (hle : ∀ x, 2 * w x ≤ a x) (hr : ∀ x, 2 * w (.inr x) ≤ ν * a (.inr x))
    (hsite : SiteLe T M s₁ (pad f) a B) (hsmall : A * (M : ℝ) ^ 2 * B ≤ 1) :
    SiteLe T M s (supportUnion f) (fun E => 2 ^ E.card *
      (if connected f E ∧ E.toRight.Nonempty ∧ (∀ x ∈ E, (f x).Nonempty)
        then ∏ x ∈ E, w x else 0)) (ν * (A * B)) := by
  intro y Y hY
  let good := fun E : Finset (I ⊕ Selections.CorrKey G) =>
    connected f E ∧ E.toRight.Nonempty ∧ (∀ x ∈ E, (f x).Nonempty)
  let Z := Y.filter good
  have hcongr (E : Finset (I ⊕ Selections.CorrKey G)) (hE : good E) :
      ∀ x ∈ E, f x = pad f x := fun x hx => by simp [pad, hE.2.2 x hx]
  have hZY : ∀ E ∈ Z, connected (pad f) E ∧ y ∈ supportUnion (pad f) E := by
    intro E hE
    obtain ⟨hEY, hg⟩ := mem_filter.mp hE
    exact ⟨(connected_congr (hcongr E hg)).mp hg.1,
      support_congr (hcongr E hg) ▸ hY E hEY⟩
  have hJ := hjoin G _ T M (pad f) a B hM (fun x => by
    unfold pad
    split <;> simp_all) ha hsite hsmall y Z hZY
  simp only [pow_zero, mul_one] at hJ
  calc
    _ = ∑ E ∈ Z, Real.exp (s * T.load M (supportUnion f E)) *
        (2 ^ E.card * ∏ x ∈ E, w x) := by
      unfold Z
      rw [sum_filter]
      apply sum_congr rfl
      intro E _
      by_cases hE : good E <;> simp [good, hE]
    _ ≤ ∑ E ∈ Z, ν * (Real.exp (s * T.load M (supportUnion (pad f) E)) *
        ∏ x ∈ E, a x) := by
      apply sum_le_sum
      intro E hE
      have hg := (mem_filter.mp hE).2
      obtain ⟨x, hx⟩ := hg.2.1
      rw [support_congr (hcongr E hg)]
      have hh := mul_le_mul_of_nonneg_left
        (bound_product E a w ν ha hw (fun x _ => hle x) (mem_toRight.mp hx) (hr x))
        (Real.exp_pos (s * T.load M (supportUnion (pad f) E))).le
      convert hh using 1; ring
    _ = ν * ∑ E ∈ Z, Real.exp (s * T.load M (supportUnion (pad f) E)) *
        ∏ x ∈ E, a x := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hJ hν

private theorem majorant {T : Periods G} {M : ℕ} {s s₁ A κ ε : ℝ}
    {supp : I → Finset G} {k : Selections.CorrKey G → ℝ} {d : I → ℝ}
    (hjoin : ∀ (G' Λ : Type) [AddCommGroup G'] (T' : Periods G') (M' : ℕ)
      (supp : Λ → Finset G') (a : Λ → ℝ) (ε : ℝ), 1 ≤ M' →
      (∀ l, (supp l).Nonempty) → (∀ l, 0 ≤ a l) → SiteLe T' M' s₁ supp a ε →
      A * (M' : ℝ) ^ 2 * ε ≤ 1 → ∀ (y : G') (Y : Finset (Finset Λ)),
      (∀ D ∈ Y, connected supp D ∧ y ∈ supportUnion supp D) →
      ∑ D ∈ Y, Real.exp (s * T'.load M' (supportUnion supp D)) *
        (∑ l ∈ D, (T'.load M' (supp l) : ℝ)) ^ (0 : ℕ) * ∏ l ∈ D, a l ≤ A * ε)
    (hA : 1 ≤ A) (hM : 1 ≤ M) (hs₁ : 0 ≤ s₁)
    (hκ : 0 ≤ κ) (_hε : 0 ≤ ε)
    (hκsmall : (6 * A) * (M : ℝ) ^ 2 * κ ≤ 1)
    (hεsmall : (6 * A) * (M : ℝ) ^ 2 * ε ≤ 1)
    (hsupp : ∀ l, (supp l).Nonempty) (hk : ∀ a, 0 ≤ k a) (hd : ∀ l, 0 ≤ d l)
    (hzero : ∀ a, ¬ a.1.Nonempty → k a = 0)
    (hsiteK : SiteLe T M s₁ Prod.fst k κ) (hsiteD : SiteLe T M s₁ supp d ε) :
    SiteLe T M s (supportUnion (Sum.elim supp Prod.fst))
      (fun E => 2 ^ E.card *
        (if connected (Sum.elim supp Prod.fst) E ∧ E.toRight.Nonempty ∧
          (∀ x ∈ E, (Sum.elim supp Prod.fst x).Nonempty) then
          ∏ x ∈ E, Sum.elim (fun l => 2 * d l) k x else 0)) (6 * A * κ) := by
  let c : ℝ := 6 * A * (M : ℝ) ^ 2
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hc : 0 < c := by dsimp [c]; positivity
  let ν := c * κ
  have hν : 0 ≤ ν := mul_nonneg hc.le hκ
  have hν1 : ν ≤ 1 := hκsmall
  let a : I ⊕ Selections.CorrKey G → ℝ :=
    Sum.elim (fun l => 4 * d l) (fun x => (2 / ν) * k x)
  let w : I ⊕ Selections.CorrKey G → ℝ := Sum.elim (fun l => 2 * d l) k
  let f : I ⊕ Selections.CorrKey G → Finset G := Sum.elim supp Prod.fst
  have ha : ∀ x, 0 ≤ a x := by
    intro x
    cases x with
    | inl l => exact mul_nonneg (by norm_num) (hd l)
    | inr x => exact mul_nonneg (div_nonneg (by norm_num) hν) (hk x)
  have hw : ∀ x, 0 ≤ w x := by
    intro x
    cases x with
    | inl l => exact mul_nonneg (by norm_num) (hd l)
    | inr x => exact hk x
  have hr : ∀ x, 2 * w (.inr x) ≤ ν * a (.inr x) := by
    intro x
    change 2 * k x ≤ ν * (2 / ν * k x)
    by_cases hz : ν = 0
    · have hκz : κ = 0 := (mul_eq_zero.mp hz).resolve_left hc.ne'
      have hkz : k x = 0 := by
        by_cases hn : x.1.Nonempty
        · exact le_antisymm ((site_single hs₁ hk hsiteK x hn).trans_eq hκz) (hk x)
        · exact hzero x hn
      simp [hkz]
    · rw [show ν * (2 / ν * k x) = 2 * k x by field_simp]
  have hle : ∀ x, 2 * w x ≤ a x := by
    intro x
    cases x with
    | inl l =>
      change 2 * (2 * d l) ≤ 4 * d l
      linarith
    | inr x =>
      exact (hr x).trans (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hν1 (ha (.inr x)))
  have hB : 4 * ε + (2 / ν) * κ ≤ 6 / c := by
    have hε' : ε ≤ 1 / c := (le_div_iff₀ hc).2 (by
      rw [mul_comm]
      exact hεsmall)
    have hκ' : (2 / ν) * κ ≤ 2 / c := by
      by_cases hz : κ = 0
      · rw [hz, mul_zero]
        exact div_nonneg (by norm_num) hc.le
      · rw [show (2 / ν) * κ = 2 / c by dsimp [ν]; field_simp]
    calc
      _ ≤ 4 * (1 / c) + 2 / c :=
        add_le_add (mul_le_mul_of_nonneg_left hε' (by norm_num)) hκ'
      _ = _ := by ring
  have hsa : SiteLe T M s₁ f a (6 / c) := by
    intro y Y hY
    exact (site_sum (site_scale (by norm_num : 0 ≤ (4 : ℝ)) hsiteD)
      (site_scale (div_nonneg (by norm_num) hν) hsiteK) y Y hY).trans hB
  have hpad : SiteLe T M s₁ (pad f) a (6 / c) := by
    apply site_pad hsa
    intro x h
    cases x with
    | inl l => exact (h (hsupp l)).elim
    | inr x =>
      change 2 / ν * k x = 0
      rw [hzero x h, mul_zero]
  have hcsmall : A * (M : ℝ) ^ 2 * (6 / c) ≤ 1 := by
    apply le_of_eq
    dsimp [c]
    field_simp
  have h := site_estimate hjoin hM hν ha hw hle hr hpad hcsmall
  have he : ν * (A * (6 / c)) = 6 * A * κ := by
    dsimp [ν]
    field_simp
  rw [he] at h
  exact h

end CoverChangesProof

open CoverChangesProof

theorem CoverChangesAbsolute.proof : CoverChangesAbsolute.Stmt := by
  classical
  intro s hs
  obtain ⟨s₁, hs₁, hjoin⟩ := JoinSets.proof s hs
  obtain ⟨A, hA, hjoin⟩ := hjoin 0
  refine ⟨s₁, 6 * A, hs₁, by linarith, ?_⟩
  intro 𝕜 _ n G I _ _ T u M K κ ε supp D d _ hM hK hκsmall hεsmall
    hsupp _ _ _ _ _ hd hsiteD
  have hκ : 0 ≤ κ := by
    obtain ⟨_, _, h⟩ := hK.bound
    simpa using h (0 : G) ∅ (by simp)
  have hε : 0 ≤ ε := by simpa using hsiteD (0 : G) ∅ (by simp)
  rcases isEmpty_or_nonempty (Config G n) with hempty | hV
  · refine ⟨fun _ => 0, fun _ => le_rfl, ?_, ?_, ?_⟩
    · intro P J E V
      exact isEmptyElim V
    · intro y Y _
      simpa using mul_nonneg (show 0 ≤ 6 * A by linarith) hκ
    · intro P J V
      exact isEmptyElim V
  obtain ⟨V₀⟩ := hV
  obtain ⟨k, hk, hkv, hsiteK, hkzero⟩ := trimmed_bound hK V₀
  have hd0 : ∀ l, 0 ≤ d l := fun l => (norm_nonneg (D l V₀)).trans (hd l V₀)
  have hs₁' := hs.trans hs₁
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hε1 : ε ≤ 1 := by
    have hh : (1 : ℝ) ≤ (6 * A) * (M : ℝ) ^ 2 := by
      nlinarith
    exact (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hh hε : ε ≤ _)
      |>.trans hεsmall
  have hd1 : ∀ l, d l ≤ 1 := fun l =>
    (site_single hs₁' hd0 hsiteD l (hsupp l)).trans hε1
  let f : I ⊕ Selections.CorrKey G → Finset G := Sum.elim supp Prod.fst
  let w : I ⊕ Selections.CorrKey G → ℝ := Sum.elim (fun l => 2 * d l) k
  let N : Finset (I ⊕ Selections.CorrKey G) → ℝ := fun E =>
    if connected f E ∧ E.toRight.Nonempty ∧ (∀ x ∈ E, (f x).Nonempty)
      then ∏ x ∈ E, w x else 0
  have hw : ∀ x, 0 ≤ w x := by
    intro x
    cases x with
    | inl l => exact mul_nonneg (by norm_num) (hd0 l)
    | inr x => exact hk x
  have hN : ∀ E, 0 ≤ N E := by
    intro E
    unfold N
    split
    · exact prod_nonneg fun x _ => hw x
    · exact le_rfl
  have hb := abs_summand hK hsupp hkv hd hd1 hw
  have hsite := majorant hjoin hA hM hs₁' hκ hε hκsmall hεsmall hsupp hk hd0 hkzero
    hsiteK hsiteD
  have hz : ∀ E, ¬ (supportUnion f E).Nonempty → N E = 0 := by
    intro E hE
    unfold N
    split
    · rename_i hg
      obtain ⟨x, hx⟩ := hg.2.1
      obtain ⟨y, hy⟩ := hg.2.2 (.inr x) (mem_toRight.mp hx)
      exact (hE ⟨y, mem_biUnion.mpr ⟨_, mem_toRight.mp hx, hy⟩⟩).elim
    · rfl
  exact ⟨N, hN, hb, hsite, absolute_completion hs N hN hb hsite hz⟩

end SigmaModel
