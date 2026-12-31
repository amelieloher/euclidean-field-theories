module

public import SigmaModel.Proofs.Exp.TransferSmooth.Noise
public import SigmaModel.Proofs.Exp.TransferSmooth.TransportBounds

/-! Bounds for the transported ambient Gaussian in `DensityTransferSmooth` (L1514). -/

public section

namespace SigmaModel.TransferSmooth

open Set GaussianCoordinates

noncomputable section

variable {ι : Type} [Fintype ι] {n : ℕ}

private def fieldLinear : (ι → Amb n →L[ℝ] Amb n) →L[ℝ] ((ι → Amb n) →L[ℝ] (ι → Amb n)) :=
  ({ toFun := fun R => ContinuousLinearMap.pi fun i => (R i).comp (ContinuousLinearMap.proj i)
     map_add' := by intro R S; ext v i; rfl
     map_smul' := by intro a R; ext v i; rfl } :
      (ι → Amb n →L[ℝ] Amb n) →ₗ[ℝ] ((ι → Amb n) →L[ℝ] (ι → Amb n))).toContinuousLinearMap

theorem fieldRotation_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (R : P → ι → Amb n ≃ₗᵢ[ℝ] Amb n) {r : WithTop ℕ∞}
    (hR : ∀ i, ContDiff ℝ r (fun t => (R t i).toContinuousLinearEquiv.toContinuousLinearMap)) :
    ContDiff ℝ r (fun t => fieldRotation (R t)) := by
  change ContDiff ℝ r (fieldLinear ∘ fun t i =>
    (R t i).toContinuousLinearEquiv.toContinuousLinearMap)
  exact fieldLinear.contDiff.comp (contDiff_pi.mpr hR)

private def noiseLinear {P : Type*} (R : P → ι → Amb n ≃ₗᵢ[ℝ] Amb n) (g : ℝ) (t : P) :=
  g⁻¹ • fieldRotation (R t)

private def noiseCorrection {P : Type*} (T : ι → Sph n) (S : Finset ι)
    (R : P → ι → Amb n ≃ₗᵢ[ℝ] Amb n) (m : P → ι → Amb n) (g : ℝ)
    (p : P × (ι → Amb n)) : ι → Amb n :=
  g⁻¹ • (fieldRotation (R p.1) (transferField T S (R p.1) p.2 - p.2) - m p.1)

private theorem noiseCorrection_smooth {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (T : ι → Sph n) (S : Finset ι) (R : P → ι → Amb n ≃ₗᵢ[ℝ] Amb n)
    (m : P → ι → Amb n) (g : ℝ) (r : ℕ)
    (hR : ∀ i, ContDiff ℝ r (fun t =>
      (R t i).toContinuousLinearEquiv.toContinuousLinearMap))
    (hRi : ∀ i, ContDiff ℝ r (fun t =>
      (R t i).symm.toContinuousLinearEquiv.toContinuousLinearMap))
    (hm : ContDiff ℝ r m) (y : ι → Amb n) (hy : ‖y‖ ≤ 1 / 3) :
    ContDiffAt ℝ r (noiseCorrection T S R m g) (0, y) := by
  have hq : y ∈ heldDomain T S 1 := by
    intro i hi
    exact ((SpinOutput.project_norm_le (T i) (y i)).trans (norm_le_pi_norm _ _)).trans_lt
      (hy.trans_lt (by norm_num))
  have hh := transferField_contDiffAt T S (fun p : P × (ι → Amb n) => R p.1)
    (r := r) (x := (0, y)) (fun i => (hRi i).contDiffAt.comp _ contDiffAt_fst)
    contDiffAt_snd hq
  have hlin : ContDiffAt ℝ r (fun p : P × (ι → Amb n) => fieldRotation (R p.1)) (0, y) :=
    (fieldRotation_smooth R hR).contDiffAt.comp (0, y) contDiffAt_fst
  have hm' : ContDiffAt ℝ r (fun p : P × (ι → Amb n) => m p.1) (0, y) :=
    hm.contDiffAt.comp (0, y) contDiffAt_fst
  exact ((hlin.clm_apply (hh.sub contDiffAt_snd)).sub hm').const_smul _

private theorem noiseCorrection_zero {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (T : ι → Sph n) (S : Finset ι) (R : P → ι → Amb n ≃ₗᵢ[ℝ] Amb n)
    (m : P → ι → Amb n) (g : ℝ)
    (hR₀ : ∀ i, R 0 i = LinearIsometryEquiv.refl ℝ (Amb n))
    (y : ι → Amb n) (hy : y ∈ Metric.ball 0 1) :
    noiseCorrection T S R m g (0, y) = g⁻¹ • (-m 0) := by
  classical
  have h : transferField T S (R 0) y = y := by
    funext i
    by_cases hi : i ∈ S
    · simp only [transferField, hi, ite_true, hR₀, holdCoord]
      change tang (T i : Amb n) (chartSpin (T i) (y i) : Amb n) + radial (T i) (y i) = y i
      rw [tang_chartSpin (T i) (y i) ?_, tang_add_radial]
      exact ((SpinOutput.project_norm_le (T i) (y i)).trans (norm_le_pi_norm _ _)).trans
        (by simpa only [Metric.mem_ball, dist_zero_right] using (Metric.mem_ball.mp hy).le)
    · simp [transferField, hi]
  simp [noiseCorrection, h]

private theorem noiseCorrection_det {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (T : ι → Sph n) (S : Finset ι) (R : P → ι → Amb n ≃ₗᵢ[ℝ] Amb n)
    (m : P → ι → Amb n) {g : ℝ} (hg : 0 < g)
    (hR₀ : ∀ i, R 0 i = LinearIsometryEquiv.refl ℝ (Amb n))
    (y : ι → Amb n) (hy : ‖y‖ ≤ 1 / 3)
    (hb : DifferentiableAt ℝ (noiseCorrection T S R m g) (0, y)) :
    (noiseLinear R g 0 + ((fderiv ℝ (noiseCorrection T S R m g) (0, y)).comp
      (affinePartial (0 : P))).comp (heldProjection T S)).det ≠ 0 := by
  have hye : y ∈ Metric.ball (0 : ι → Amb n) 1 :=
    Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hy.trans_lt (by norm_num))
  have hh : (fun z => noiseCorrection T S R m g (0, z)) =ᶠ[nhds y] fun _ => g⁻¹ • (-m 0) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hye] with z hz
    exact noiseCorrection_zero T S R m g hR₀ z hz
  have hz := hh.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (fun z => noiseCorrection T S R m g (0, z)) y =
    fderiv ℝ (Function.const (ι → Amb n) (g⁻¹ • (-m 0))) y at hz
  rw [fderiv_const, Pi.zero_apply] at hz
  rw [fderiv_partial hb] at hz
  rw [hz, ContinuousLinearMap.zero_comp, add_zero]
  have hL0 : noiseLinear R g 0 = g⁻¹ • ContinuousLinearMap.id ℝ _ := by
    ext v i
    simp [noiseLinear, fieldRotation_apply, hR₀, LinearIsometryEquiv.coe_refl]
  rw [hL0]
  simp [ContinuousLinearMap.det, LinearMap.det_smul, hg.ne']

theorem noiseChange_bounds {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
    (T : ι → Sph n) (S : Finset ι) (R : P → ι → Amb n ≃ₗᵢ[ℝ] Amb n)
    (m : P → ι → Amb n) {g : ℝ} (hg : 0 < g) (r : ℕ)
    (hR : ∀ i, ContDiff ℝ (r + 1 : ℕ) (fun t =>
      (R t i).toContinuousLinearEquiv.toContinuousLinearMap))
    (hRi : ∀ i, ContDiff ℝ (r + 1 : ℕ) (fun t =>
      (R t i).symm.toContinuousLinearEquiv.toContinuousLinearMap))
    (hR₀ : ∀ i, R 0 i = LinearIsometryEquiv.refl ℝ (Amb n))
    (hm : ContDiff ℝ (r + 1 : ℕ) m) :
    ∃ ε > 0, ∃ C ≥ 1, ∀ t ∈ Metric.ball (0 : P) ε, ∀ v ∈ heldDomain T S (1 / 3),
      let N := fun (p : P) (w : ι → Amb n) => noiseChange T S (R p) g (m p) w
      (ContDiffAt ℝ r (fun p => N p v) t ∧
        ∀ j ≤ r, ‖iteratedFDeriv ℝ j (fun p => N p v) t‖ ≤ C * (1 + ‖v‖)) ∧
      (ContDiffAt ℝ r (fun p => |(fderiv ℝ (N p) v).det|) t ∧
        ∀ j ≤ r, ‖iteratedFDeriv ℝ j (fun p => |(fderiv ℝ (N p) v).det|) t‖ ≤ C) ∧
      g⁻¹ * ‖v‖ ≤ ‖N t v‖ + C := by
  classical
  let K := Metric.closedBall (0 : ι → Amb n) (1 / 3)
  have hK : IsCompact K := isCompact_closedBall _ _
  let Q := heldProjection T S
  let L : P → (ι → Amb n) →L[ℝ] (ι → Amb n) := noiseLinear R g
  let b : P × (ι → Amb n) → (ι → Amb n) := noiseCorrection T S R m g
  have he (t : P) (v : ι → Amb n) :
      noiseChange T S (R t) g (m t) v = L t v + b (t, Q v) := by
    rw [noiseChange, transferField_eq, map_add, add_sub_assoc, smul_add]
    rfl
  have hL : ContDiff ℝ (r + 1 : ℕ) L := (fieldRotation_smooth R hR).const_smul _
  have hb (y : ι → Amb n) (hy : y ∈ K) : ContDiffAt ℝ (r + 1 : ℕ) b (0, y) :=
    noiseCorrection_smooth T S R m g (r + 1) hR hRi hm y (by simpa [K] using hy)
  have hdet (y : ι → Amb n) (hy : y ∈ K) :
      (L 0 + ((fderiv ℝ b (0, y)).comp (affinePartial (0 : P))).comp Q).det ≠ 0 :=
    noiseCorrection_det T S R m hg hR₀ y (by simpa [K] using hy)
      ((hb y hy).differentiableAt (by simp))
  obtain ⟨ε, hε, C, hC, hj⟩ := affine_correction_jet r K hK L b Q hL.contDiffAt hb hdet
  refine ⟨ε, hε, C, hC, fun t ht v hv => ?_⟩
  have hQ : Q v ∈ K := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact heldProjection_norm_le T S (by norm_num) v hv
  obtain ⟨hn, hj', hs⟩ := hj t ht v hQ
  have hl : ‖L t v‖ = g⁻¹ * ‖v‖ := by
    change ‖g⁻¹ • fieldRotation (R t) v‖ = _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg.le), fieldRotation_norm]
  simp only [he]
  exact ⟨hn, hj', hl ▸ hs⟩

end

end SigmaModel.TransferSmooth
