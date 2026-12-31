module

public import SigmaModel.Statements.Stiff.RegularJets
public import SigmaModel.Proofs.Compact.Minimum.Chart
public import SigmaModel.Proofs.Stiff.Taylor.Quartic
public import SigmaModel.Proofs.Stiff.SpinLiftDifference.Calculus

/-!
# The jets of a function with `FieldControl`, as multilinear maps at ambient points

`SpinLiftDifference` (P2:L2684–2691). Size and agreement for arbitrary directions, the size at
points near the spheres, and the change along a short arc of the fine spins.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace SigmaModel.SpinLiftDifference

open SigmaModel.Compact SigmaModel.Stiff

/-- A bound for directions of norm at most one is a bound for all directions. -/
theorem multilinear_le_of_unit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin k => V) ℝ) {B : ℝ}
    (hA : ∀ v : Fin k → V, (∀ i, ‖v i‖ ≤ 1) → |A v| ≤ B) (w : Fin k → V) :
    |A w| ≤ B * ∏ i, ‖w i‖ := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hA 0 fun _ => by simp)
  by_cases h : ∃ i, w i = 0
  · obtain ⟨i, hi⟩ := h
    rw [A.map_coord_zero i hi, abs_zero]
    exact mul_nonneg hB (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  push Not at h
  have he : A w = (∏ i, ‖w i‖) * A fun i => ‖w i‖⁻¹ • w i := by
    have hw : w = fun i => ‖w i‖ • (‖w i‖⁻¹ • w i) := by
      funext i
      rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr (h i))]
    conv_lhs => rw [hw]
    rw [A.map_smul_univ, smul_eq_mul]
  have hp : 0 ≤ ∏ i, ‖w i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  rw [he, abs_mul, abs_of_nonneg hp, mul_comm B]
  refine mul_le_mul_of_nonneg_left (hA _ fun i => le_of_eq ?_) hp
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (h i))]

section
variable {g : Grid} {d : ℕ}

/-- The radial extension of `F` as a function of one field on all labels. -/
noncomputable abbrev outerFun (F : Config g.X (d+1) × Config g.Y (d+1) → ℝ) :
    (g.X ⊕ g.Y → Amb (d+1)) → ℝ :=
  normalizedExtension (F ∘ splitState)

/-- A state as an ambient field. -/
def amb (r : Config g.X (d+1) × Config g.Y (d+1)) : g.X ⊕ g.Y → Amb (d+1) :=
  fun a => (joinState r a : Amb (d+1))

/-- A jet of the radial extension at `w`, in directions at single labels. -/
noncomputable def outerJet (F : Config g.X (d+1) × Config g.Y (d+1) → ℝ)
    (w : g.X ⊕ g.Y → Amb (d+1)) {k : ℕ} (J : Fin k → g.X ⊕ g.Y) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => Amb (d+1)) ℝ :=
  (iteratedFDeriv ℝ k (outerFun F) w).compContinuousLinearMap fun t =>
    ContinuousLinearMap.single ℝ (fun _ : g.X ⊕ g.Y => Amb (d+1)) (J t)

theorem outerJet_apply (F : Config g.X (d+1) × Config g.Y (d+1) → ℝ)
    (w : g.X ⊕ g.Y → Amb (d+1)) {k : ℕ} (J : Fin k → g.X ⊕ g.Y) (h : Fin k → Amb (d+1)) :
    outerJet F w J h = iteratedFDeriv ℝ k (outerFun F) w fun t => Pi.single (J t) (h t) := rfl

theorem outerJet_amb (F : Config g.X (d+1) × Config g.Y (d+1) → ℝ)
    (r : Config g.X (d+1) × Config g.Y (d+1)) {k : ℕ} (J : Fin k → g.X ⊕ g.Y)
    (h : Fin k → Amb (d+1)) : outerJet F (amb r) J h = Hist.jointJet F r J h := rfl

/-- The domain of the history, `chart τ × chart 4τ`. -/
def stateDomain (g : Grid) (d : ℕ) (τ : ℝ) :
    Set (Config g.X (d+1) × Config g.Y (d+1)) := chart τ ×ˢ chart (4*τ)

theorem outerFun_contDiffAt {F : Config g.X (d+1) × Config g.Y (d+1) → ℝ} {τ X Y rate : ℝ}
    (hF : FieldControl τ F X Y rate) {w : g.X ⊕ g.Y → Amb (d+1)}
    (hw : w ∈ ambientChart (splitState ⁻¹' stateDomain g d τ)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (outerFun F) w := by
  have hc : Continuous fun q : Config (g.X ⊕ g.Y) (d+1) => splitState q :=
    Continuous.prodMk (continuous_pi fun x => continuous_apply (Sum.inl x))
      (continuous_pi fun y => continuous_apply (Sum.inr y))
  have hD : IsOpen (splitState ⁻¹' stateDomain g d τ) :=
    ((CompactMinimumTools.isOpen_chart τ).prod
      (CompactMinimumTools.isOpen_chart (4*τ))).preimage hc
  have h : ContDiffOn ℝ (⊤ : ℕ∞) (outerFun F)
      (ambientChart (splitState ⁻¹' stateDomain g d τ)) := hF.1
  exact h.contDiffAt ((CompactMinimumTools.isOpen_ambientChart hD).mem_nhds hw)

theorem amb_mem {r : Config g.X (d+1) × Config g.Y (d+1)} {τ : ℝ} (hr : r ∈ stateDomain g d τ) :
    amb r ∈ ambientChart (splitState ⁻¹' stateDomain g d τ) := by
  have h1 (a : g.X ⊕ g.Y) : ‖amb r a‖ = 1 := by simp [amb]
  have h0 (a : g.X ⊕ g.Y) : amb r a ≠ 0 := by
    intro h
    have := h1 a
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have he : (fun a => unitSpin (amb r a) (h0 a)) = joinState r := by
    funext a
    apply Subtype.ext
    change ‖amb r a‖⁻¹ • amb r a = (joinState r a : Amb (d+1))
    rw [h1 a, inv_one, one_smul]
    rfl
  refine ⟨h0, ?_⟩
  rw [mem_preimage, he]
  exact hr

theorem outerJet_size {F : Config g.X (d+1) × Config g.Y (d+1) → ℝ} {τ X Y rate : ℝ}
    (hF : FieldControl τ F X Y rate) {r : Config g.X (d+1) × Config g.Y (d+1)}
    (hr : r ∈ stateDomain g d τ) {k : ℕ} (hk : 1 ≤ k) (hk8 : k ≤ 8) (J : Fin k → g.X ⊕ g.Y)
    (h : Fin k → Amb (d+1)) :
    |outerJet F (amb r) J h| ≤
      X * Real.exp (-rate * diameter (blockLabel g ∘ J)) * ∏ t, ‖h t‖ :=
  multilinear_le_of_unit _ (fun v hv => (hF.2 r hr k hk hk8 J v hv).1) h

theorem outerJet_agree {F : Config g.X (d+1) × Config g.Y (d+1) → ℝ} {τ X Y rate : ℝ}
    (hF : FieldControl τ F X Y rate) {r r' : Config g.X (d+1) × Config g.Y (d+1)}
    (hr : r ∈ stateDomain g d τ) (hr' : r' ∈ stateDomain g d τ) {k : ℕ} (hk : 1 ≤ k)
    (hk7 : k ≤ 7) (J : Fin k → g.X ⊕ g.Y) (t0 : Fin k) (l : ℕ)
    (hag : ∀ a, siteDist (blockLabel g a) (blockLabel g (J t0)) ≤ l →
      joinState r a = joinState r' a) (h : Fin k → Amb (d+1)) :
    |outerJet F (amb r) J h - outerJet F (amb r') J h| ≤
      Y * Real.exp (-rate * l) * ∏ t, ‖h t‖ :=
  multilinear_le_of_unit (outerJet F (amb r) J - outerJet F (amb r') J)
    (fun v hv => (hF.2 r hr k hk (by omega) J v hv).2 hk7 r' hr' t0 l hag) h

theorem outerFun_scale (F : Config g.X (d+1) × Config g.Y (d+1) → ℝ)
    {c : g.X ⊕ g.Y → ℝ} (hc : ∀ a, 0 < c a) (w : g.X ⊕ g.Y → Amb (d+1)) :
    outerFun F (fun a => c a • w a) = outerFun F w := by
  unfold outerFun normalizedExtension
  have hiff : (∀ a, c a • w a ≠ 0) ↔ ∀ a, w a ≠ 0 :=
    forall_congr' fun a => by simp [(hc a).ne']
  by_cases h : ∀ a, w a ≠ 0
  · rw [dite_eq_left (hiff.mpr h), dite_eq_left h]
    congr 1
    funext a
    apply Subtype.ext
    change ‖c a • w a‖⁻¹ • (c a • w a) = ‖w a‖⁻¹ • w a
    rw [norm_smul, Real.norm_of_nonneg (hc a).le, mul_inv, smul_smul, mul_right_comm,
      inv_mul_cancel₀ (hc a).ne', one_mul]
  · rw [dite_eq_right (mt hiff.mp h), dite_eq_right h]

/-- The size bound at a point whose components have norm at least one half. -/
theorem outerJet_size_near {F : Config g.X (d+1) × Config g.Y (d+1) → ℝ} {τ X Y rate : ℝ}
    (hF : FieldControl τ F X Y rate) (hX : 0 ≤ X) {w : g.X ⊕ g.Y → Amb (d+1)}
    (hw : ∀ a, 1/2 ≤ ‖w a‖) (r : Config g.X (d+1) × Config g.Y (d+1))
    (hr : r ∈ stateDomain g d τ) (hrw : ∀ a, amb r a = ‖w a‖⁻¹ • w a) {k : ℕ} (hk : 1 ≤ k)
    (hk8 : k ≤ 8) (J : Fin k → g.X ⊕ g.Y) (h : Fin k → Amb (d+1)) :
    |outerJet F w J h| ≤
      X * 2^k * Real.exp (-rate * diameter (blockLabel g ∘ J)) * ∏ t, ‖h t‖ := by
  have hpos (a : g.X ⊕ g.Y) : 0 < ‖w a‖ := lt_of_lt_of_le (by norm_num) (hw a)
  let L : (g.X ⊕ g.Y → Amb (d+1)) ≃L[ℝ] (g.X ⊕ g.Y → Amb (d+1)) :=
    ContinuousLinearEquiv.piCongrRight fun a =>
      ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := Amb (d+1))
        (Units.mk0 ‖w a‖⁻¹ (inv_ne_zero (hpos a).ne'))
  have hL (v : g.X ⊕ g.Y → Amb (d+1)) : L v = fun a => ‖w a‖⁻¹ • v a := rfl
  have hinv : ∀ v, outerFun F (L v) = outerFun F v := fun v =>
    outerFun_scale F (fun a => inv_pos.mpr (hpos a)) v
  have hLw : L w = amb r := by
    rw [hL]
    funext a
    exact (hrw a).symm
  have he : outerJet F w J h = outerJet F (amb r) J fun t => ‖w (J t)‖⁻¹ • h t := by
    rw [outerJet_apply, outerJet_apply, iteratedFDeriv_of_invariant L hinv, hLw]
    congr 1
    funext t a
    rw [hL]
    by_cases ha : a = J t
    · subst ha
      simp
    · simp [ha]
  have hp : ∏ t, ‖‖w (J t)‖⁻¹ • h t‖ ≤ 2^k * ∏ t, ‖h t‖ := by
    have h2 : (2 : ℝ)^k * ∏ t, ‖h t‖ = ∏ t : Fin k, 2 * ‖h t‖ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h2]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun t _ => ?_
    rw [norm_smul, norm_inv, norm_norm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 1/2) (hw (J t))
    norm_num at this
    exact this
  rw [he]
  refine (outerJet_size hF hr hk hk8 J _).trans ?_
  refine (mul_le_mul_of_nonneg_left hp (mul_nonneg hX (Real.exp_nonneg _))).trans_eq ?_
  ring

/-- The change of a jet along a short arc of the spins at the labels. -/
theorem outerJet_segment {F : Config g.X (d+1) × Config g.Y (d+1) → ℝ} {τ X Y rate ε : ℝ}
    (hF : FieldControl τ F X Y rate) (hX : 0 ≤ X) (hrate : 0 ≤ rate)
    (r₀ r₁ : Config g.X (d+1) × Config g.Y (d+1)) (δ : g.X → Amb (d+1))
    (hδ : ∀ x, ‖δ x‖ ≤ ε) (Δ : g.X ⊕ g.Y → Amb (d+1))
    (hΔ : Δ = ∑ x, Pi.single (Sum.inl x) (δ x)) (h01 : amb r₁ = amb r₀ + Δ)
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ a, 1/2 ≤ ‖(amb r₀ + s • Δ) a‖) ∧ ∃ r ∈ stateDomain g d τ,
        ∀ a, amb r a = ‖(amb r₀ + s • Δ) a‖⁻¹ • (amb r₀ + s • Δ) a)
    {k : ℕ} (hk : 1 ≤ k) (hk7 : k ≤ 7) (J : Fin k → g.X ⊕ g.Y) (t0 : Fin k)
    (h : Fin k → Amb (d+1)) :
    |outerJet F (amb r₁) J h - outerJet F (amb r₀) J h| ≤
      X * 2^(k+1) *
        (∑ x : g.X, Real.exp (-rate * siteDist (blockLabel g (J t0)) (g.index x))) * ε *
        ∏ t, ‖h t‖ := by
  set m : Fin k → g.X ⊕ g.Y → Amb (d+1) := fun t => Pi.single (J t) (h t) with hm
  set w : ℝ → g.X ⊕ g.Y → Amb (d+1) := fun s => amb r₀ + s • Δ with hw
  set f : ℝ → ℝ := fun s => iteratedFDeriv ℝ k (outerFun F) (w s) m with hf
  have hsm (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ (⊤ : ℕ∞) (outerFun F) (w s) := by
    obtain ⟨hn, r, hr, hrw⟩ := hseg s hs
    have h0 (a : g.X ⊕ g.Y) : w s a ≠ 0 := by
      intro hz
      have h2 : 1/2 ≤ ‖w s a‖ := hn a
      rw [hz, norm_zero] at h2
      norm_num at h2
    have he : (fun a => unitSpin (w s a) (h0 a)) = joinState r := by
      funext a
      apply Subtype.ext
      exact (hrw a).symm
    refine outerFun_contDiffAt hF ⟨h0, ?_⟩
    rw [mem_preimage, he]
    exact hr
  have hder (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt f (iteratedFDeriv ℝ (k+1) (outerFun F) (w s) (Fin.cons Δ m)) s := by
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k (outerFun F)) (w s) :=
      (hsm s hs).differentiableAt_iteratedFDeriv
        (by exact_mod_cast ENat.natCast_lt_top k)
    have hl : HasDerivAt w Δ s := by
      have h1 : HasDerivAt (fun x : ℝ => amb r₀ + x • Δ) ((1 : ℝ) • Δ) s :=
        ((hasDerivAt_id s).smul_const Δ).const_add (amb r₀)
      rw [one_smul] at h1
      exact h1
    have hc := hd.hasFDerivAt.comp_hasDerivAt s hl
    have ha := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => g.X ⊕ g.Y → Amb (d+1))
      ℝ m).hasFDerivAt.comp_hasDerivAt s hc
    refine ha.congr_deriv ?_
    rw [iteratedFDeriv_succ_apply_left]
    simp
  have hbd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖iteratedFDeriv ℝ (k+1) (outerFun F) (w s) (Fin.cons Δ m)‖ ≤
        X * 2^(k+1) *
          (∑ x : g.X, Real.exp (-rate * siteDist (blockLabel g (J t0)) (g.index x))) * ε *
          ∏ t, ‖h t‖ := by
    obtain ⟨hn, r, hr, hrw⟩ := hseg s hs
    have hsum : iteratedFDeriv ℝ (k+1) (outerFun F) (w s) (Fin.cons Δ m) =
        ∑ x, outerJet F (w s) (Fin.cons (Sum.inl x) J : Fin (k+1) → g.X ⊕ g.Y)
          (Fin.cons (δ x) h) := by
      rw [hΔ]
      have hc := map_sum ((iteratedFDeriv ℝ (k+1) (outerFun F) (w s)).curryLeft)
        (fun x => (Pi.single (Sum.inl x) (δ x) : g.X ⊕ g.Y → Amb (d+1))) Finset.univ
      have := congrArg (fun A => A m) hc
      rw [_root_.sum_apply] at this
      refine this.trans (Finset.sum_congr rfl fun x _ => ?_)
      rw [outerJet_apply, ContinuousMultilinearMap.curryLeft_apply]
      congr 1
      funext t
      refine Fin.cases ?_ (fun t => ?_) t <;> simp [hm]
    rw [hsum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [Real.norm_eq_abs]
    refine (outerJet_size_near hF hX hn r hr hrw (Nat.le_add_left 1 k) (by omega) _ _).trans ?_
    have hdiam : siteDist (blockLabel g (J t0)) (g.index x) ≤
        diameter (blockLabel g ∘ (Fin.cons (Sum.inl x) J : Fin (k+1) → g.X ⊕ g.Y)) := by
      have h := ConditionalTaylor.siteDist_le_diameter
        (blockLabel g ∘ (Fin.cons (Sum.inl x) J : Fin (k+1) → g.X ⊕ g.Y)) t0.succ 0
      simpa [blockLabel] using h
    have hexp : Real.exp (-rate * diameter (blockLabel g ∘
          (Fin.cons (Sum.inl x) J : Fin (k+1) → g.X ⊕ g.Y))) ≤
        Real.exp (-rate * siteDist (blockLabel g (J t0)) (g.index x)) := by
      refine Real.exp_le_exp.mpr ?_
      exact mul_le_mul_of_nonpos_left (by exact_mod_cast hdiam) (by linarith)
    have hprod : ∏ t : Fin (k+1), ‖(Fin.cons (δ x) h : Fin (k+1) → Amb (d+1)) t‖ =
        ‖δ x‖ * ∏ t, ‖h t‖ := by
      rw [Fin.prod_univ_succ]
      simp
    rw [hprod]
    have hP : 0 ≤ ∏ t, ‖h t‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have hA : 0 ≤ X * 2^(k+1) := mul_nonneg hX (by positivity)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hexp hA)
      (mul_le_mul_of_nonneg_right (hδ x) hP) (mul_nonneg (norm_nonneg _) hP)
      (mul_nonneg hA (Real.exp_nonneg _))).trans_eq ?_
    ring
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := f)
    (fun s hs => (hder s hs).hasDerivWithinAt) (fun s hs => hbd s (Ico_subset_Icc_self hs))
  have h1 : f 1 = outerJet F (amb r₁) J h := by
    change iteratedFDeriv ℝ k (outerFun F) (amb r₀ + (1 : ℝ) • Δ) m = _
    rw [one_smul, ← h01]
    rfl
  have h0 : f 0 = outerJet F (amb r₀) J h := by
    change iteratedFDeriv ℝ k (outerFun F) (amb r₀ + (0 : ℝ) • Δ) m = _
    rw [zero_smul, add_zero]
    rfl
  rw [h1, h0, Real.norm_eq_abs] at hmvt
  exact hmvt

end
end SigmaModel.SpinLiftDifference
