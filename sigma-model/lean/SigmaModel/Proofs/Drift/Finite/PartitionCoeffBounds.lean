module

public import SigmaModel.Proofs.Drift.Finite.PartitionExpansion

/-! # DriftPartitionCoeffBounds, L2458–L2470 -/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix Kronecker

namespace SigmaModel

open DriftFinite DriftTorus

private theorem frame_growth {ι : Type} [Fintype ι] {n : ℕ} (e : Sph n)
    (v : EuclideanSpace ℝ (ι × Fin (n - 1))) :
    1 + ‖frameEquiv e v.ofLp‖ ≤ (1 + Real.sqrt ((n - 1 : ℕ) : ℝ)) * (1 + ‖v‖) := by
  have h := frame_norm e v.ofLp
  have hv : ‖v.ofLp‖ ≤ ‖v‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr (PiLp.norm_apply_le v)
  have hc := Real.sqrt_nonneg ((n - 1 : ℕ) : ℝ)
  have h₁ := h.trans (mul_le_mul_of_nonneg_left hv hc)
  nlinarith only [h₁, hc, norm_nonneg v]

theorem DriftPartitionCoeffBounds.proof : DriftPartitionCoeffBounds.Stmt := by
  intro n hn F σ K _ hK
  classical
  let d := n - 1
  let C₀ := (4 * F.lower)⁻¹
  have hC₀ : 0 < C₀ := inv_pos.mpr (mul_pos (by norm_num) F.lower_pos)
  obtain ⟨C₁, hC₁, hphase⟩ := phase_growth n F K hK
  let M := C₁ * (1 + Real.sqrt (d : ℝ)) ^ 6
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨C, hC, hmoment⟩ := gaussian_log_coefficient_bound d 6 hC₀ hM
  refine ⟨C, hC, 2 * (2 + 4 * 6), ?_⟩
  intro κ a hκ ha s _ hs U χ hχ
  let e : Sph n :=
    ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
  let I := FreeSites (0 : Site s s)
  let A := Bg.pinnedMatrix (kinetic s κ) 0
  let P := A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)
  obtain ⟨hA, hdiag⟩ := pinned_form_covariance (s := s) hκ
  change A.PosDef at hA
  obtain ⟨hP, hdiagP⟩ := frame_variance (d := d) hA hdiag
  have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hdiag' (i : I × Fin d) : P⁻¹ i i ≤ C₀ * (s : ℝ) ^ 4 := by
    refine (hdiagP i).trans ?_
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs₁ (by norm_num)) hC₀.le
  let ν := Bg.gaussianCoords 0 P⁻¹
  let νE := multivariateGaussian 0 P⁻¹
  let X (z : I × Fin d → ℝ) :=
    phaseFirst κ a (frameEquiv (ι := I) e z : PinnedField (0 : Site s s) e)
  let Y (z : I × Fin d → ℝ) :=
    phaseSecond κ a (frameEquiv (ι := I) e z : PinnedField (0 : Site s s) e)
  have he : Measurable (frameEquiv (ι := I) e) := (frameEquiv e).measurable
  obtain ⟨hFc, hSc⟩ := phase_coefficients_continuous (s := s) e κ a
  have hX : Measurable X := hFc.measurable.comp he
  have hY : Measurable Y := hSc.measurable.comp he
  have hXY : Measurable (fun z => Y z + X z ^ 2 / 2) := hY.add ((hX.pow_const _).div_const _)
  have ho : Measurable (WithLp.ofLp : EuclideanSpace ℝ (I × Fin d) → I × Fin d → ℝ) :=
    (PiLp.continuous_ofLp 2 _).measurable
  have hXint : (∫ z, X z ∂ν) = ∫ z, X z.ofLp ∂νE :=
    integral_map ho.aemeasurable hX.aestronglyMeasurable
  have hYint : (∫ z, Y z + X z ^ 2 / 2 ∂ν) = ∫ z, Y z.ofLp + X z.ofLp ^ 2 / 2 ∂νE :=
    integral_map ho.aemeasurable hXY.aestronglyMeasurable
  have hG (v : EuclideanSpace ℝ (I × Fin d)) :
      |X v.ofLp| ≤ M * (s : ℝ) ^ 2 * (1 + ‖v‖) ^ 6 ∧
      |Y v.ofLp| ≤ M * (s : ℝ) ^ 2 * (1 + ‖v‖) ^ 6 := by
    have h := hphase s κ hκ a σ ha e (frameEquiv e v.ofLp)
    have hj := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖frameEquiv e v.ofLp‖)
      (frame_growth e v) 6
    have heq : C₁ * (s : ℝ) ^ 2 * ((1 + Real.sqrt (d : ℝ)) * (1 + ‖v‖)) ^ 6 =
        M * (s : ℝ) ^ 2 * (1 + ‖v‖) ^ 6 := by dsimp [M]; rw [mul_pow]; ring
    have hb := (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ C₁ * (s : ℝ) ^ 2))
      |>.trans_eq heq
    exact ⟨h.1.trans hb, h.2.trans hb⟩
  have hB := hmoment s hs P⁻¹ hP.inv.posSemidef hdiag'
    (X ∘ WithLp.ofLp) (Y ∘ WithLp.ofLp) (hX.comp ho) (hY.comp ho)
    (fun z => (hG z).1) (fun z => (hG z).2)
  obtain ⟨c, hexp⟩ := cutoff_gaussian_expansion hn hs hκ a ha e hχ
  refine ⟨c, (∫ z, X z ∂ν), (∫ z, Y z + X z ^ 2 / 2 ∂ν) - (∫ z, X z ∂ν) ^ 2 / 2,
    hexp, ?_⟩
  rw [hXint, hYint]
  exact hB

end SigmaModel