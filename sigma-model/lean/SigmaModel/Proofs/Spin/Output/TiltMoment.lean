module

public import SigmaModel.Defs.Spin.Chart
import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Moments
import SigmaModel.Proofs.Bg.Gauss.Measure.PolynomialMoment

/-! Gaussian moments and bounded change of density in SpinOutputRegular, L5213–L5216. -/

public section

namespace SigmaModel.SpinOutput

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix

theorem gaussian_norm_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Type} [Fintype I] [DecidableEq I]
        (P : Matrix I I ℝ) (_hP : P.PosSemidef) (K : ℝ), 0 ≤ K →
        (∀ i, P i i ≤ K) → ∀ m : I → ℝ,
        (∫ z, ‖z‖ ∂Bg.gaussianCoords m P) ≤
          ‖m‖ + C * (1 + (Fintype.card I : ℝ)) * (1 + Real.sqrt K) := by
  obtain ⟨C, hC, h⟩ := Bg.GaussianPolynomialMoment.proof 1
  refine ⟨C, hC, ?_⟩
  intro I _ _ P hP K hK hd m
  let μ := Bg.gaussianCoords 0 P
  have hi : Integrable (fun z : I → ℝ => ‖z‖) μ := IsGaussian.integrable_id.norm
  have he : (∫ z, ‖z‖ ∂μ) ≤ C * (1 + (Fintype.card I : ℝ)) * (1 + Real.sqrt K) := by
    obtain ⟨hI, hB⟩ := h P K hP hK hd
    change (∫ z : I → ℝ, ‖z‖ ∂Bg.gaussianCoords 0 P) ≤ _
    rw [Bg.gaussianCoords, integral_map (by fun_prop) (by fun_prop)]
    refine (integral_mono ?_ hI ?_).trans (by simpa using hB)
    · exact (integrable_map_measure (by fun_prop) (by fun_prop)).mp hi
    · intro z
      simp only [pow_one]
      exact ((pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i => PiLp.norm_apply_le z i).trans
        (by linarith [norm_nonneg z])
  rw [← Bg.Homotopy.gaussian_coords_translate m P, integral_map (by fun_prop) (by fun_prop)]
  have hmi : Integrable (fun z : I → ℝ => ‖m + z‖) μ :=
    ((integrable_const m).add IsGaussian.integrable_id).norm
  refine (integral_mono hmi ?_ (fun z => norm_add_le _ _)).trans ?_
  · exact (integrable_const ‖m‖).add hi
  · rw [integral_add (integrable_const _) hi, integral_const]
    simp only [probReal_univ, one_smul]
    exact add_le_add_right he _

/-- Bound the normalized expectation of a nonnegative integrable function by the free law. -/
theorem tilt_integral_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (W F : X → ℝ)
    (hm : Measurable W) (hW : ∀ z, |W z| ≤ 1)
    (hF : Integrable F μ) (hF₀ : ∀ z, 0 ≤ F z) :
    (∫ z, F z ∂μ.tilted (fun z => -W z)) ≤ Real.exp 2 * ∫ z, F z ∂μ := by
  have hupper (z : X) : Real.exp (-W z) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr ((neg_le_abs _).trans (hW z))
  have hlower (z : X) : Real.exp (-1) ≤ Real.exp (-W z) :=
    Real.exp_le_exp.mpr (by linarith [(le_abs_self (W z)).trans (hW z)])
  have hρ : Integrable (fun z => Real.exp (-W z)) μ :=
    Integrable.of_bound hm.neg.exp.aestronglyMeasurable (Real.exp 1)
      (.of_forall fun z => by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hupper z)
  let Z := ∫ z, Real.exp (-W z) ∂μ
  have hZ : Real.exp (-1) ≤ Z := by
    simpa using integral_mono (integrable_const (Real.exp (-1))) hρ hlower
  have hz : 0 < Z := (Real.exp_pos _).trans_le hZ
  have hratio (z : X) : Real.exp (-W z) / Z ≤ Real.exp 2 := by
    apply (div_le_iff₀ hz).2
    calc
      _ ≤ Real.exp 1 := hupper z
      _ = Real.exp 2 * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hZ (Real.exp_nonneg _)
  rw [integral_tilted]
  have hi : Integrable (fun z => (Real.exp (-W z) / Z) * F z) μ :=
    hF.bdd_mul (hm.neg.exp.div_const Z).aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_of_nonneg (by positivity)]; exact hratio z)
  simp only [smul_eq_mul]
  rw [← integral_const_mul]
  exact integral_mono hi (hF.const_mul _) fun z => mul_le_mul_of_nonneg_right (hratio z) (hF₀ z)

end SigmaModel.SpinOutput
