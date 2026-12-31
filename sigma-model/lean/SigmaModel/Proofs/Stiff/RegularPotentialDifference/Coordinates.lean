module

public import SigmaModel.Proofs.Stiff.RegularPotentialDifference.Frame
public import SigmaModel.Proofs.Stiff.Convexity.Spin
public import SigmaModel.Proofs.Compact.Minimum.LinearCompose

/-! # Local coordinate derivatives in RegularPotentialDifference (P2:L2645, L2683–2687). -/

public section

open Filter Set SigmaModel.Compact SigmaModel.Stiff SigmaModel.ConditionalConvexity
open scoped Topology

namespace SigmaModel.RegularPotentialDifference

noncomputable section

variable {g : Grid} {d : ℕ}

/-- Each fine derivative outside the identity region may cost one inverse radius. -/
@[expose] def coordScale (τ : ℝ) (z : EuclidCoords g.X d) : g.X ⊕ g.Y → ℝ
  | .inl x => if τ/32 ≤ ‖euclidSite z x‖ then τ⁻¹ else 1
  | .inr _ => 1

theorem one_le_coordScale {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    (z : EuclidCoords g.X d) (q : g.X ⊕ g.Y) : 1 ≤ coordScale τ z q := by
  cases q with
  | inr y => exact le_rfl
  | inl x =>
    simp only [coordScale]
    split
    · exact (one_le_inv₀ hτ).mpr hτ₁
    · exact le_rfl

theorem prod_coordScale_le {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    {m : ℕ} (z : EuclidCoords g.X d) (I : Fin m → g.X ⊕ g.Y) :
    ∏ i, coordScale τ z (I i) ≤ cutLoss τ z I := by
  classical
  unfold cutLoss
  split
  next h =>
    rw [← inv_pow, show τ⁻¹ ^ m = ∏ _ : Fin m, τ⁻¹ by simp]
    refine Finset.prod_le_prod₀ (fun i _ => zero_le_one.trans
      (one_le_coordScale hτ hτ₁ z (I i))) fun i _ => ?_
    have h1 : 1 ≤ τ⁻¹ := (one_le_inv₀ hτ).2 hτ₁
    cases I i with
    | inr y => exact h1
    | inl x =>
      simp only [coordScale]
      split
      · exact le_rfl
      · exact h1
  next h =>
    refine Finset.prod_le_one₀ (fun i _ => zero_le_one.trans
      (one_le_coordScale hτ hτ₁ z (I i))) fun i _ => ?_
    cases hi : I i with
    | inr y => exact le_rfl
    | inl x =>
      have hx : ¬τ/32 ≤ ‖euclidSite z x‖ := fun hx => h ⟨x, ⟨i, hi⟩, hx⟩
      rw [coordScale, ite_eq_right hx]

theorem one_le_cutLoss {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    {m : ℕ} (z : EuclidCoords g.X d) (I : Fin m → g.X ⊕ g.Y) :
    1 ≤ cutLoss τ z I :=
  calc
    1 = ∏ _i : Fin m, (1 : ℝ) := by simp
    _ ≤ ∏ i, coordScale τ z (I i) :=
      Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => one_le_coordScale hτ hτ₁ z (I i)
    _ ≤ _ := prod_coordScale_le hτ hτ₁ z I

/-- Read a coordinate, before or after the one-site cutoff. -/
@[expose] def coord (χ : PassProfile (1/32) (1/16)) (τ : ℝ) (cut : Bool) (u : Amb d) : Amb d :=
  if cut then cutCoord χ τ u else u

theorem coord_smooth (χ : PassProfile (1/32) (1/16)) {τ : ℝ} (hτ : 0 < τ) (cut : Bool) :
    ContDiff ℝ (⊤ : ℕ∞) (coord (d := d) χ τ cut) := by
  cases cut
  · exact contDiff_id
  · exact cut_contDiff χ hτ

private theorem norm_coord_le (χ : PassProfile (1/32) (1/16)) (τ : ℝ) (cut : Bool) (u : Amb d) :
    ‖coord χ τ cut u‖ ≤ ‖u‖ := by
  cases cut
  · exact le_rfl
  · change ‖cutCoord χ τ u‖ ≤ _
    rw [cutCoord, norm_smul, Real.norm_of_nonneg (χ.bounds _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.bounds _).2

private theorem linear_jets {j : ℕ} (hj : 1 ≤ j) (u : Amb d) (v : Fin j → Amb d)
    (hv : ∀ i, ‖v i‖ ≤ 1) :
    ‖iteratedFDeriv ℝ j (id : Amb d → Amb d) u v‖ ≤ 1 := by
  rcases eq_or_lt_of_le hj with rfl | h
  · simpa [iteratedFDeriv_one_apply] using hv 0
  · cases j with
    | zero => omega
    | succ j =>
      rw [iteratedFDeriv_succ_apply_right,
        show (fun y : Amb d => fderiv ℝ id y) = fun _ => ContinuousLinearMap.id ℝ (Amb d)
          from funext fun _ => fderiv_id,
        iteratedFDeriv_const_of_ne (by omega : j ≠ 0)]
      simp

/-- Uniform bounds for cutoff jets, with loss only outside the identity region. -/
theorem coord_derivative_bound (d : ℕ) (χ : PassProfile (1/32) (1/16)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {τ : ℝ}, 0 < τ → τ ≤ 1 → ∀ cut (u : Amb d),
    ∀ j, 1 ≤ j → j ≤ 7 → ∀ v : Fin j → Amb d, (∀ i, ‖v i‖ ≤ 1) →
      ‖iteratedFDeriv ℝ j (coord χ τ cut) u v‖ ≤
        K * (if τ/32 ≤ ‖u‖ then τ⁻¹ else 1)^j := by
  have hs := cut_contDiff (d := d) χ zero_lt_one
  have hc := cut_compact (d := d) χ zero_lt_one
  choose A hA using fun j : ℕ => (hc.iteratedFDeriv (𝕜 := ℝ) j).exists_bound_of_continuous
    (hs.continuous_iteratedFDeriv (by simp))
  let K := 1 + ∑ j ∈ Finset.range 8, max 0 (A j)
  have hK : 1 ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => le_max_left _ _)
  refine ⟨K, hK, ?_⟩
  intro τ hτ hτ₁ b u j hj hj7 v hv
  by_cases hsmall : ‖u‖ < τ/32
  · rw [ite_eq_right (not_le.mpr hsmall), one_pow, mul_one]
    have he : coord χ τ b =ᶠ[𝓝 u] id := by
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const hsmall] with w hw
      cases b
      · rfl
      · exact cut_eq_self χ hτ hw.le
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
    exact (linear_jets hj u v hv).trans hK
  rw [ite_eq_left (le_of_not_gt hsmall)]
  have hpow : 1 ≤ τ⁻¹ ^ j := one_le_pow₀ ((one_le_inv₀ hτ).2 hτ₁)
  cases b
  · exact (linear_jets hj u v hv).trans (by nlinarith)
  · let L : Amb d →L[ℝ] Amb d := τ⁻¹ • ContinuousLinearMap.id ℝ (Amb d)
    have he : coord χ τ true = fun w => τ • (cutCoord χ 1 ∘ L) w := by
      funext w
      change cutCoord χ τ w = τ • cutCoord χ 1 (τ⁻¹ • w)
      simp only [cutCoord, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hτ),
        div_eq_inv_mul, inv_one, one_mul]
      rw [smul_comm τ, smul_smul, smul_smul]
      congr 1
      rw [mul_assoc, mul_inv_cancel₀ hτ.ne', mul_one]
    have hsm : ContDiffAt ℝ j (cutCoord χ 1 ∘ L) u :=
      ((hs.of_le (by simp : (j : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞))).comp L.contDiff).contDiffAt
    rw [he, iteratedFDeriv_const_smul_apply' hsm, smul_apply]
    rw [CompactMinimumTools.iteratedFDeriv_comp_linear_at L (cutCoord χ 1) u j
      (hs.contDiffAt.of_le (by simp)) v]
    have hmul : ‖τ • (iteratedFDeriv ℝ j (cutCoord χ 1) (L u)) (L ∘ v)‖ ≤
        τ * (K * τ⁻¹ ^ j) := by
      rw [norm_smul, Real.norm_of_nonneg hτ.le]
      refine mul_le_mul_of_nonneg_left ?_ hτ.le
      have hAK : A j ≤ K := by
        have := Finset.single_le_sum (f := fun j => max 0 (A j))
          (fun k _ => le_max_left _ _) (Finset.mem_range.mpr (by omega : j < 8))
        exact (le_max_right _ _).trans (this.trans (by dsimp [K]; linarith))
      refine ((iteratedFDeriv ℝ j (cutCoord χ 1) (L u)).le_of_opNorm_le
        ((hA j _).trans hAK) _).trans ?_
      rw [show τ⁻¹ ^ j = ∏ _ : Fin j, τ⁻¹ by simp]
      refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_)
        (zero_le_one.trans hK)
      intro i _
      change ‖τ⁻¹ • v i‖ ≤ τ⁻¹
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ.le)]
      exact mul_le_of_le_one_right (inv_nonneg.mpr hτ.le) (hv i)
    exact hmul.trans (mul_le_of_le_one_left (by positivity) hτ₁)

@[expose] def coordProj (x : g.X) : Joint g d →L[ℝ] Amb d :=
  (siteL x).comp (ContinuousLinearMap.snd ℝ (Coarse g d) (EuclidCoords g.X d))

@[expose] def localCoord (χ : PassProfile (1/32) (1/16)) (τ : ℝ) (b : Bool)
    (z : EuclidCoords g.X d) (x : g.X) : Joint g d → Amb d :=
  (fun u => coord χ τ b (euclidSite z x + u)) ∘ coordProj x

theorem localCoord_apply (χ : PassProfile (1/32) (1/16)) (τ : ℝ) (b : Bool)
    (z : EuclidCoords g.X d) (x : g.X) (p : Joint g d) :
    localCoord χ τ b z x p = coord χ τ b (euclidSite (z + p.2) x) :=
  congrArg (coord χ τ b) ((siteL x).map_add z p.2).symm

private theorem translated_coord_smooth (χ : PassProfile (1/32) (1/16)) {τ : ℝ}
    (hτ : 0 < τ) (b : Bool) (u : Amb d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun w => coord χ τ b (u+w)) :=
  (coord_smooth χ hτ b).comp (contDiff_const.add contDiff_id)

theorem localCoord_smooth (χ : PassProfile (1/32) (1/16)) {τ : ℝ} (hτ : 0 < τ)
    (b : Bool) (z : EuclidCoords g.X d) (x : g.X) :
    ContDiff ℝ (⊤ : ℕ∞) (localCoord χ τ b z x) :=
  (translated_coord_smooth χ hτ b (euclidSite z x)).comp (coordProj x).contDiff

private theorem coordProj_direction (x : g.X) (i : g.X ⊕ g.Y) (v : Amb d × Amb (d+1)) :
    coordProj x (direction i v) = if i = .inl x then v.1 else 0 := by
  cases i with
  | inl y =>
    change siteL x (insL y v.1) = _
    simp only [siteL_insL, Sum.inl.injEq, eq_comm]
  | inr y => simp [coordProj, direction]

private theorem localCoord_derivative {χ : PassProfile (1/32) (1/16)} {τ : ℝ} (hτ : 0 < τ)
    (b : Bool) (z : EuclidCoords g.X d) (x : g.X) {j : ℕ} (v : Fin j → Joint g d) :
    iteratedFDeriv ℝ j (localCoord χ τ b z x) 0 v =
      iteratedFDeriv ℝ j (coord χ τ b) (euclidSite z x) (coordProj x ∘ v) := by
  rw [localCoord, (coordProj x).iteratedFDeriv_comp_right
    (translated_coord_smooth χ hτ b (euclidSite z x)) 0 (by simp), map_zero]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_comp_add_left, add_zero]
  rfl

theorem localCoord_jet {χ : PassProfile (1/32) (1/16)} {K : ℝ} (hK : 1 ≤ K)
    {τ : ℝ} (hτ : 0 < τ)
    (h : ∀ b (w : Amb d), ∀ j, 1 ≤ j → j ≤ 7 → ∀ v : Fin j → Amb d, (∀ i, ‖v i‖ ≤ 1) →
      ‖iteratedFDeriv ℝ j (coord χ τ b) w v‖ ≤ K * (if τ/32 ≤ ‖w‖ then τ⁻¹ else 1)^j)
    (b : Bool) (z : EuclidCoords g.X d) (x : g.X) {m j : ℕ} (hj : j ≤ 7)
    (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb d × Amb (d+1)) (hv : ∀ i, ‖(v i).1‖ ≤ 1)
    (σ : Fin j → Fin m) {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hwx : ∀ i, I i = .inl x → coordScale τ z (I i) ≤ w i) :
    ‖iteratedFDeriv ℝ j (localCoord χ τ b z x) 0 (fun i => direction (I (σ i)) (v (σ i)))‖ ≤
      (K * (1 + ‖euclidSite z x‖)) * ∏ i, w (σ i) := by
  rw [localCoord_derivative hτ]
  by_cases hz : j = 0
  · subst j
    simp only [iteratedFDeriv_zero_apply, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact (norm_coord_le χ τ b _).trans (by nlinarith [norm_nonneg (euclidSite z x)])
  by_cases hall : ∀ i : Fin j, I (σ i) = .inl x
  · have he : coordProj x ∘ (fun i : Fin j => direction (I (σ i)) (v (σ i))) =
        (fun i => (v (σ i)).1) := by
      funext i
      exact (coordProj_direction x _ _).trans (ite_eq_left (hall i))
    rw [he]
    have hb := h b (euclidSite z x) j (Nat.one_le_iff_ne_zero.mpr hz) hj
      (fun i => (v (σ i)).1) (fun i => hv (σ i))
    refine hb.trans ?_
    have hprod : (if τ/32 ≤ ‖euclidSite z x‖ then τ⁻¹ else 1)^j ≤ ∏ i, w (σ i) := by
      rw [show (if τ/32 ≤ ‖euclidSite z x‖ then τ⁻¹ else 1)^j =
        ∏ _ : Fin j, (if τ/32 ≤ ‖euclidSite z x‖ then τ⁻¹ else 1) by simp]
      refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
      · split <;> positivity
      · simpa only [hall i, coordScale] using hwx (σ i) (hall i)
    exact mul_le_mul (by nlinarith [norm_nonneg (euclidSite z x)]) hprod
      (by positivity) (by positivity)
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    rw [(iteratedFDeriv ℝ j (coord χ τ b) (euclidSite z x)).map_coord_zero i
      (by simp [coordProj_direction, hi]),
      norm_zero]
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => hw (σ i))

end
end SigmaModel.RegularPotentialDifference


