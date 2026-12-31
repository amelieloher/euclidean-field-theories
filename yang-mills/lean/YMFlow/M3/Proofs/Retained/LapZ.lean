module

public import YMFlow.Lib.Laplace.RQ4
public import YMFlow.Lib.Gaussian.Gaussian03
public import YMFlow.Lib.Gaussian.Gaussian05

/-!
# x.retained, stage D1: the first two coefficients of Laplace's method

For the data `LapSetup φ c A R` the function `G(B,0)` of `LapSetup.expansion` is `-log M(B,0)` (`exp2`), and `M(B,0)` is the Gaussian
integral `A(c(B),B,0) ∫ exp(-½⟨z, Sz⟩) dz`, `S` the second derivative of `φ` at the critical point (`M_zero`). So
`-log M(B,0) = -log A(c(B),B,0) + ½ log det S + const` (`log_M`).
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology MeasureTheory Matrix
open YMFlow.Lib.Laplace YMFlow.Lib.Gaussian

namespace YMFlow.M3.Proofs.Retained

section Gauss

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The Gaussian integral of a positive definite form.** -/
theorem gauss_int {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hd : S.det ≠ 0) :
    ∫ z : EuclideanSpace ℝ ι, Real.exp (-(z.ofLp ⬝ᵥ S *ᵥ z.ofLp / 2)) =
      (Real.sqrt S.det)⁻¹ * ∫ z : EuclideanSpace ℝ ι, Real.exp (-(‖z‖ ^ 2 / 2)) := by
  obtain ⟨C, hC⟩ := exists_factor hS
  have hdet : S.det = C.det ^ 2 := by rw [← hC, det_mul, det_transpose, sq]
  have hC0 : C.det ≠ 0 := fun h => hd (by rw [hdet, h]; norm_num)
  have h := integral_comp_matCLM Cᵀ (by rwa [det_transpose]) fun z => Real.exp (-(‖z‖ ^ 2 / 2))
  simp only [norm_matCLM_sq, hC, det_transpose] at h
  rw [h, hdet, Real.sqrt_sq_eq_abs]

end Gauss

section Main

variable {ι : Type} [Fintype ι] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {φ : EuclideanSpace ℝ ι × P → ℝ} {c : P → EuclideanSpace ℝ ι} {A : EuclideanSpace ℝ ι × P × ℝ → ℝ} {R Kc : Set (EuclideanSpace ℝ ι)}
  {r₀ r₁ ρ lam : ℝ}

omit [FiniteDimensional ℝ P] in
/-- The scaled phase at `s = 0` is half of the second derivative. -/
theorem hadQ_at_zero (B : P) (z : EuclideanSpace ℝ ι) : hadQ φ c (B, 0, z) = pd2 φ (c B, B) z z / 2 := by
  have e : hadQ φ c (B, 0, z) = ∫ t in (0 : ℝ)..1, (1 - t) * pd2 φ (c B, B) z z := by
    unfold hadQ; simp
  rw [e, intervalIntegral.integral_mul_const, intervalIntegral.integral_sub (by simp) (by simp)]
  simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

/-- The second derivative of `φ` at the critical point as a matrix. -/
def hesM [DecidableEq ι] (φ : EuclideanSpace ℝ ι × P → ℝ) (c : P → EuclideanSpace ℝ ι) (B : P) : Matrix ι ι ℝ := fun i j =>
  pd2 φ (c B, B) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

omit [FiniteDimensional ℝ P] in
theorem hesM_quad [DecidableEq ι] (B : P) (z : EuclideanSpace ℝ ι) : pd2 φ (c B, B) z z = z.ofLp ⬝ᵥ hesM φ c B *ᵥ z.ofLp := by
  have e : z = ∑ i, z i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  conv_lhs => rw [e]
  simp only [map_sum, map_smul, _root_.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, dotProduct, mulVec, hesM,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [FiniteDimensional ℝ P] in
/-- **`M(B,0)`.** -/
theorem M_zero [DecidableEq ι] (h : LapSetup φ c A R Kc r₀ r₁ ρ lam) {B : P} (hS : (hesM φ c B).PosSemidef) (hd : (hesM φ c B).det ≠ 0) :
    h.M (B, 0) = A (c B, B, 0) * ((Real.sqrt (hesM φ c B).det)⁻¹ * ∫ z : EuclideanSpace ℝ ι, Real.exp (-(‖z‖ ^ 2 / 2))) := by
  rw [← gauss_int hS hd]
  show ∫ z, lapF φ c h.chi A z (B, 0) = _
  simp only [lapF_zero, hadQ_at_zero, hesM_quad]
  rw [integral_const_mul, h.chi.one_of_mem_closedBall (mem_closedBall_self (half_pos h.hρ).le), one_mul]

/-- The coefficient of order zero. -/
theorem log_M [DecidableEq ι] (h : LapSetup φ c A R Kc r₀ r₁ ρ lam) {B : P} (hB : B ∈ closedBall (0 : P) r₁) (hS : (hesM φ c B).PosSemidef)
    (hd : (hesM φ c B).det ≠ 0) :
    -Real.log (h.M (B, 0)) = -Real.log (A (c B, B, 0)) + Real.log (hesM φ c B).det / 2 -
      Real.log (∫ z : EuclideanSpace ℝ ι, Real.exp (-(‖z‖ ^ 2 / 2))) := by
  have hp : 0 < (hesM φ c B).det := lt_of_le_of_ne hS.det_nonneg hd.symm
  have hA := h.pos B hB
  have hM := h.M_zero_pos hB
  rw [M_zero h hS hd] at hM ⊢
  have hg := pos_of_mul_pos_right hM hA.le
  have hs : 0 < (Real.sqrt (hesM φ c B).det)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hp)
  have hI := pos_of_mul_pos_right hg hs.le
  rw [Real.log_mul hA.ne' hg.ne', Real.log_mul hs.ne' hI.ne', Real.log_inv, Real.log_sqrt hp.le]
  ring

/-- The rescaled integral converges to `M(B,0)`. -/
theorem scaled_tendsto (h : LapSetup φ c A R Kc r₀ r₁ ρ lam) {B : P} (hB : B ∈ ball (0 : P) r₁) :
    Tendsto (fun s : ℝ => lapI φ A R B s * (Real.exp (φ (c B, B) / s ^ 2) * (s ^ Fintype.card ι)⁻¹)) (𝓝[>] 0) (𝓝 (h.M (B, 0))) := by
  have hB' := ball_subset_closedBall hB
  obtain ⟨C₁, hC₁, hout⟩ := h.outer_bound
  have ha : 0 < lam * ρ ^ 2 / 8 := by have := h.hlam; have := h.hρ; positivity
  obtain ⟨K, hK, hKe⟩ := exp_neg_div_sq_le ha (Fintype.card ι + 1)
  have hM : Tendsto (fun s : ℝ => h.M (B, s)) (𝓝[>] 0) (𝓝 (h.M (B, 0))) := by
    have hc := (h.contDiffOn_M.continuousOn.continuousAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds
      (⟨hB, by norm_num, by norm_num⟩ : (B, (0 : ℝ)) ∈ ball (0 : P) r₁ ×ˢ Ioo (-1 : ℝ) 1))).tendsto
    have hi : Tendsto (fun s : ℝ => (B, s)) (𝓝[>] 0) (𝓝 (B, (0 : ℝ))) :=
      ((continuous_const.prodMk continuous_id).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact hc.comp hi
  have hz : Tendsto (fun s : ℝ => C₁ * K * s) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun s : ℝ => C₁ * K * s) (𝓝 0) (𝓝 (C₁ * K * 0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  refine (tendsto_iff_of_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hz)).2 hM
  filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
  have hs0 := hs.1
  have hsd : 0 < s ^ Fintype.card ι := pow_pos hs0 _
  have e := h.lapI_split hB' s
  rw [integral_scale (χ := h.chi) h.hφ B hs0 (h.crit B hB')] at e
  have hb := hout B hB' s ⟨hs0, hs.2.le⟩
  set O := ∫ y in R, (1 - h.chi (y - c B)) * (A (y, B, s) * Real.exp (-(φ (y, B) / s ^ 2)))
  have e1 : Real.exp (-(φ (c B, B) / s ^ 2)) * Real.exp (φ (c B, B) / s ^ 2) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have e2 : lapI φ A R B s * (Real.exp (φ (c B, B) / s ^ 2) * (s ^ Fintype.card ι)⁻¹) - h.M (B, s) =
      O * (Real.exp (φ (c B, B) / s ^ 2) * (s ^ Fintype.card ι)⁻¹) := by
    rw [e, add_mul]
    have : s ^ Fintype.card ι * Real.exp (-(φ (c B, B) / s ^ 2)) * lapM φ c h.chi A (B, s) *
        (Real.exp (φ (c B, B) / s ^ 2) * (s ^ Fintype.card ι)⁻¹) = h.M (B, s) := by
      calc _ = (Real.exp (-(φ (c B, B) / s ^ 2)) * Real.exp (φ (c B, B) / s ^ 2)) * (s ^ Fintype.card ι * (s ^ Fintype.card ι)⁻¹) *
            lapM φ c h.chi A (B, s) := by ring
        _ = _ := by rw [e1, mul_inv_cancel₀ hsd.ne', one_mul, one_mul]; rfl
    rw [this, add_sub_cancel_left]
  have hp : 0 < Real.exp (φ (c B, B) / s ^ 2) * (s ^ Fintype.card ι)⁻¹ := mul_pos (Real.exp_pos _) (inv_pos.2 hsd)
  rw [Real.dist_eq, e2, abs_mul, abs_of_pos hp]
  calc |O| * (Real.exp (φ (c B, B) / s ^ 2) * (s ^ Fintype.card ι)⁻¹)
      ≤ C₁ * Real.exp (-(φ (c B, B) / s ^ 2)) * Real.exp (-(lam * ρ ^ 2 / 8 / s ^ 2)) * (Real.exp (φ (c B, B) / s ^ 2) * (s ^ Fintype.card ι)⁻¹) :=
        mul_le_mul_of_nonneg_right hb hp.le
    _ = C₁ * (Real.exp (-(φ (c B, B) / s ^ 2)) * Real.exp (φ (c B, B) / s ^ 2)) * (Real.exp (-(lam * ρ ^ 2 / 8 / s ^ 2)) * (s ^ Fintype.card ι)⁻¹) := by
        ring
    _ ≤ C₁ * (K * s ^ (2 * (Fintype.card ι + 1)) * (s ^ Fintype.card ι)⁻¹) := by
        rw [e1, mul_one]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hKe s hs0) (inv_pos.2 hsd).le) hC₁
    _ = C₁ * K * s ^ (Fintype.card ι + 2) := by
        rw [show 2 * (Fintype.card ι + 1) = (Fintype.card ι + 2) + Fintype.card ι by ring, pow_add s (Fintype.card ι + 2)]
        field_simp
    _ ≤ C₁ * K * s := mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one hs0.le hs.2.le (by omega)).trans (pow_one s).le) (mul_nonneg hC₁ hK)

/-- **The expansion with its first two coefficients.** -/
theorem exp2 (h : LapSetup φ c A R Kc r₀ r₁ ρ lam) :
    ∃ G : P × ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G ∧ (∀ B s, G (B, -s) = G (B, s)) ∧
      (∀ B ∈ closedBall (0 : P) r₀, G (B, 0) = -Real.log (h.M (B, 0))) ∧
      ∃ s₀ C : ℝ, 0 < s₀ ∧ ∀ B ∈ closedBall (0 : P) r₀, ∀ s ∈ Ioc 0 s₀, 0 < lapI φ A R B s ∧
        |Real.log (lapI φ A R B s) - (Fintype.card ι * Real.log s - φ (c B, B) / s ^ 2 - G (B, s))| ≤ C * s ^ 6 := by
  obtain ⟨G, hG, hGe, s₀, C, hs₀, hb⟩ := h.expansion
  refine ⟨G, hG, hGe, fun B hB => ?_, s₀, C, hs₀, hb⟩
  have hB1 : B ∈ ball (0 : P) r₁ := mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hB) h.hr)
  have l1 := (scaled_tendsto h hB1).log (h.M_zero_pos (ball_subset_closedBall hB1)).ne'
  have hg : Tendsto (fun s : ℝ => -G (B, s)) (𝓝[>] 0) (𝓝 (-G (B, 0))) :=
    ((hG.continuous.comp (continuous_const.prodMk continuous_id)).neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hz : Tendsto (fun s : ℝ => C * s ^ 6) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun s : ℝ => C * s ^ 6) (𝓝 0) (𝓝 (C * 0 ^ 6)) := (continuous_const.mul (continuous_id.pow 6)).tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have l2 : Tendsto (fun s : ℝ => Real.log (lapI φ A R B s * (Real.exp (φ (c B, B) / s ^ 2) * (s ^ Fintype.card ι)⁻¹))) (𝓝[>] 0) (𝓝 (-G (B, 0))) := by
    refine (tendsto_iff_of_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hz)).2 hg
    filter_upwards [Ioc_mem_nhdsGT hs₀] with s hs
    obtain ⟨hp, hl⟩ := hb B hB s hs
    have hsd : 0 < s ^ Fintype.card ι := pow_pos hs.1 _
    rw [Real.log_mul hp.ne' (mul_pos (Real.exp_pos _) (inv_pos.2 hsd)).ne', Real.log_mul (Real.exp_pos _).ne' (inv_pos.2 hsd).ne', Real.log_exp,
      Real.log_inv, Real.log_pow, Real.dist_eq]
    refine le_trans (le_of_eq (congrArg _ ?_)) hl
    ring
  linarith [tendsto_nhds_unique l1 l2]

end Main

end YMFlow.M3.Proofs.Retained
