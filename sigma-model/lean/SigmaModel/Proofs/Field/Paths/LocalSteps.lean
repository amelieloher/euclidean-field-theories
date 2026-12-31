module

public import SigmaModel.Proofs.Field.Paths.SpatialSteps
public import SigmaModel.Proofs.Bg.Paths.Fourier.Periodic
public import SigmaModel.Proofs.Bg.Paths.Bessel.Compatibility
public import SigmaModel.Proofs.Field.Paths.CutoffGeometry
public import SigmaModel.Defs.Dynamics

/-! Planar localization and the negative Sobolev estimate (L8289–L8297). -/

public section

open MeasureTheory Set
open scoped ENNReal SchwartzMap

namespace SigmaModel.FieldPaths

open Bg Bg.DyadicNegativeSobolev Bg.PeriodicFourier

abbrev ComplexValues (n : ℕ) := EuclideanSpace ℂ (Fin n)

theorem localize_pairing {n : ℕ} {a : E2} {L ε : ℝ} (hL : 0 < L) (hε : 0 ≤ ε)
    {ψ : 𝓢(E2, ℂ)} (hψ : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ fourierSquareInterior a L)
    (S : FourierSpace n →L[ℂ] HNeg n ε)
    (hS : ∀ z (g : 𝓢(E2, ℂ)), HasSum (fun k =>
        (∫ x, ψ x * squareMode a L k x * g x) • ((negativeWeight ε k)⁻¹ • z k))
        ((S z).toDistr g))
    {f : E2 → ComplexValues n} (hf : MemLp f 2 volume)
    (hfψ : ∀ x, f x ≠ 0 → ψ x = 1) (hfQ : ∀ x, f x ≠ 0 → x ∈ fourierSquare a L)
    (z : FourierSpace n) (hz : ∀ k, z k = weightedSquareCoeff a L ε f k)
    (g : 𝓢(E2, ℂ)) :
    (S z).toDistr g = ∫ x, g x • f x := by
  let u : 𝓢'(E2, ComplexValues n) := hf.toLp f
  have hu (b : 𝓢(E2, ℂ)) : u b = ∫ x, b x • f x := by
    dsimp only [u]
    rw [Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx => congrArg (b x • ·) hx)
  have hcoeff (k : Fin 2 → ℤ) :
      z k = ((L ^ 2)⁻¹ * negativeWeight ε k) • u (cutoffSquareMode a L (-k) ψ hψ) := by
    rw [hz, weightedSquareCoeff, hu, fourierSquareMeasure, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), smul_smul, mul_comm (negativeWeight ε k)]
    congr 1
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · apply integral_congr_ae
      refine Filter.Eventually.of_forall fun x => ?_
      by_cases hx : f x = 0
      · simp [hx]
      · change squareMode a L (-k) x • f x = cutoffSquareMode a L (-k) ψ hψ x • f x
        rw [Bg.Bessel.cutoffMode_apply, hfψ x hx, one_mul]
    · intro x hx
      simp [not_not.mp (fun hn => hx (hfQ x hn))]
  rw [BesselLocalCompatibility.proof n a L ε hL hε ψ ψ hψ hψ hψs hψs S hS u z hcoeff, hu]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  by_cases hx : f x = 0
  · simp [hx]
  · change (SchwartzMap.smulLeftCLM ℂ (fun x => ψ x * ψ x) g) x • f x = g x • f x
    have hgrowth : (fun x => ψ x * ψ x).HasTemperateGrowth :=
      ψ.hasTemperateGrowth.mul ψ.hasTemperateGrowth
    rw [SchwartzMap.smulLeftCLM_apply_apply hgrowth, hfψ x hx, one_mul, one_smul]

open Classical in
theorem fourier_step_difference_bound {n : ℕ} {a : E2} {L α ε : ℝ}
    (hL : 0 < L) (hα : 0 < α) (hα₁ : α < 1) (hαε : α ≤ ε) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (F : Lp (ComplexValues n) 2 (fourierSquareMeasure a L) →L[ℂ] FourierSpace n),
        (∀ g (hg : MemLp g 2 (fourierSquareMeasure a L)) k,
          F (hg.toLp g) k = weightedSquareCoeff a L ε g k) →
      ∀ l (v : CellIndex l → ComplexValues n) (w : CellIndex (l + 1) → ComplexValues n),
        (∀ i, v i = ∑ j ∈ Finset.univ.filter (fun j => cellParent j = i),
          (cellSide L (l + 1) ^ 2 / cellSide L l ^ 2) • w j) →
        let d := squareStepCLM a hL (l + 1) w - squareStepCLM a hL l v
        ‖F d‖ ≤ B * (2 : ℝ) ^ (-α * l) * ‖d‖ := by
  obtain ⟨B, hB, hb⟩ := DyadicNegativeSobolev.proof α hα hα₁
  refine ⟨B, hB, ?_⟩
  intro F hF l v w hw d
  let f := spatialStep a L (l + 1) w - spatialStep a L l v
  have hf : MemLp f 2 (fourierSquareMeasure a L) :=
    (spatialStep_memLp hL w).sub (spatialStep_memLp hL v)
  have hd : d = hf.toLp f := by
    simp only [d, squareStepCLM_apply]
    rfl
  have hi (i : CellIndex l) : (∫ x in dyadicCell a L l i, f x) = 0 :=
    spatialStep_cancellation hL v w hw i
  obtain ⟨z, hz, hbound⟩ := hb n a L hL l f hf hi
  rw [hd]
  refine (lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) (y := z) fun k => ?_).trans hbound
  have hbase : 1 ≤ 1 + modeSq k := le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hweight (s : ℝ) : 0 ≤ negativeWeight s k := Real.rpow_nonneg (by linarith) _
  rw [hF f hf, hz k, weightedSquareCoeff, weightedSquareCoeff, norm_smul, norm_smul,
    Real.norm_of_nonneg (hweight ε), Real.norm_of_nonneg (hweight α)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.rpow_le_rpow_of_exponent_le hbase
  linarith

end SigmaModel.FieldPaths
