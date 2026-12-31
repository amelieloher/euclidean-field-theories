module

public import SigmaModel.Proofs.Bg.Gauss.Param.ParamSmooth
public import SigmaModel.Proofs.Bg.Gauss.Jets.Exponential
public import SigmaModel.Proofs.Bg.Gauss.Charts.LocalBounds
public import SigmaModel.Proofs.Exp.TransferSmooth.Domination

/-! Differentiation with Gaussian domination for `DensityTransferSmooth` (L1514). -/

public section

namespace SigmaModel.TransferSmooth

open MeasureTheory Set
open Bg

variable {E W Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [MeasurableSpace Ω]

/-- A smooth logarithmic density with polynomially bounded positive derivatives has an
integrable derivative majorant whenever a wider Gaussian is integrable. -/
theorem contDiffOn_integral_exp_mul
    (μ : Measure Ω) (r : ℕ) (U : Set E) (f : E → Ω → W) (g : E → Ω → ℝ)
    (T : Ω → ℝ) (a K C : ℝ) (ha : 0 < a) (hK : 1 ≤ K) (hC : 1 ≤ C)
    (hU : IsOpen U) (hT : ∀ z, 0 ≤ T z)
    (hG : Integrable (fun z => Real.exp (-(a / 2) * T z)) μ)
    (hm : ∀ x ∈ U, AEStronglyMeasurable (fun z => Real.exp (g x z) • f x z) μ)
    (hf : ∀ x ∈ U, ∀ z, ContDiffAt ℝ r (f · z) x)
    (hg : ∀ x ∈ U, ∀ z, ContDiffAt ℝ r (g · z) x)
    (hfb : ∀ x ∈ U, ∀ z, ∀ j ≤ r, ‖iteratedFDeriv ℝ j (f · z) x‖ ≤ K)
    (hgb : ∀ x ∈ U, ∀ z, jetNorm r (fun y => g y z - g x z) x ≤ C * (1 + T z))
    (hge : ∀ x ∈ U, ∀ z, g x z ≤ C - a * T z) :
    ContDiffOn ℝ r (fun x => ∫ z, Real.exp (g x z) • f x z ∂μ) U := by
  obtain ⟨D, hD, hExp⟩ := JetNormExp.proof r
  obtain ⟨B, hB, hpoly⟩ := polynomial_gaussian_bound (r := r) ha
  let Q := (r.factorial : ℝ) * D * Real.exp C * (1 + C) ^ r * B
  let M := Q * K * (2 : ℝ) ^ r
  let H := fun z => M * Real.exp (-(a / 2) * T z)
  have hH : Integrable H μ := hG.const_mul _
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let F := fun x z => Real.exp (g x z) • f x z
  have hs (x : E) (hx : x ∈ U) (z : Ω) : ContDiffAt ℝ r (F · z) x :=
    (Real.contDiff_exp.contDiffAt.comp x (hg x hx z)).smul (hf x hx z)
  have hexp (x : E) (hx : x ∈ U) (z : Ω) (j : ℕ) (hj : j ≤ r) :
      ‖iteratedFDeriv ℝ j (fun y => Real.exp (g y z)) x‖ ≤
        Q * Real.exp (-(a / 2) * T z) := by
    have hn := ChartEstimates.derivativeLeJet hj (Real.exp ∘ (g · z)) x
    have he := hExp (g · z) x (hg x hx z)
    have hd : 1 + jetNorm r (fun y => g y z - g x z) x ≤ (1 + C) * (1 + T z) := by
      linarith [hgb x hx z, hT z]
    have hjn := JetNormNonneg.proof r (fun y => g y z - g x z) x
    have hp := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + jetNorm r
      (fun y => g y z - g x z) x) hd r
    have he' : Real.exp (g x z) ≤ Real.exp C * Real.exp (-a * T z) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hge x hx z])
    calc
      _ ≤ (r.factorial : ℝ) * jetNorm r (Real.exp ∘ (g · z)) x := hn
      _ ≤ (r.factorial : ℝ) *
          (D * Real.exp (g x z) * (1 + jetNorm r (fun y => g y z - g x z) x) ^ r) := by
        gcongr
      _ ≤ (r.factorial : ℝ) *
          (D * (Real.exp C * Real.exp (-a * T z)) * ((1 + C) * (1 + T z)) ^ r) := by
        gcongr
      _ = ((r.factorial : ℝ) * D * Real.exp C * (1 + C) ^ r) *
          ((1 + T z) ^ r * Real.exp (-a * T z)) := by rw [mul_pow]; ring
      _ ≤ ((r.factorial : ℝ) * D * Real.exp C * (1 + C) ^ r) *
          (B * Real.exp (-(a / 2) * T z)) := by
        exact mul_le_mul_of_nonneg_left (hpoly _ (hT z)) (by positivity)
      _ = _ := by simp [Q]; ring
  have hjets (x : E) (hx : x ∈ U) (z : Ω) (j : ℕ) (hj : j ≤ r) :
      ‖iteratedFDeriv ℝ j (F · z) x‖ ≤ H z := by
    have h := ChartEstimates.normBilinearAt ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] W →L[ℝ] W))
      ((Real.contDiff_exp.contDiffAt.comp x (hg x hx z)).of_le (by exact_mod_cast hj))
      ((hf x hx z).of_le (by exact_mod_cast hj))
    refine h.trans ?_
    have hL : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] W →L[ℝ] W)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_lsmul_le
    have hsum : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = 2 ^ j := by
      exact_mod_cast Nat.sum_range_choose j
    calc
      _ ≤ 1 * ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * (Q * Real.exp (-(a / 2) * T z)) * K := by
        gcongr with i hi
        · exact hexp x hx z i (by have := Finset.mem_range.mp hi; omega)
        · exact hfb x hx z (j - i) (by omega)
      _ = (Q * K * (2 : ℝ) ^ j) * Real.exp (-(a / 2) * T z) := by
        simp only [one_mul, ← Finset.sum_mul, hsum]
        ring
      _ ≤ H z := by
        dsimp [H, M]
        gcongr
        norm_num
  have hs' : ∀ᵐ z ∂μ, ContDiffOn ℝ r (F · z) U := ae_of_all _ fun z =>
    fun x hx => (hs x hx z).contDiffWithinAt
  have hmeas := IteratedFDerivMeasurable.proof μ r U F hU hm hs'
  exact (ParametricIntegralJet.proof (𝕜 := ℝ) μ r U F H hU hH hmeas
    (ae_of_all _ fun z => ⟨fun x hx => (hs x hx z).contDiffWithinAt,
      fun x hx j hj => hjets x hx z j hj⟩)).1

omit [FiniteDimensional ℝ E] [CompleteSpace W] in
/-- Uniform bounds for the product of a bounded scalar jet and a bounded vector jet. -/
theorem bounded_smul_jet {f : E → ℝ} {g : E → W} {x : E} {r : ℕ} {C D : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hf : ContDiffAt ℝ r f x) (hg : ContDiffAt ℝ r g x)
    (hf' : ∀ j ≤ r, ‖iteratedFDeriv ℝ j f x‖ ≤ C)
    (hg' : ∀ j ≤ r, ‖iteratedFDeriv ℝ j g x‖ ≤ D) :
    ∀ j ≤ r, ‖iteratedFDeriv ℝ j (fun y => f y • g y) x‖ ≤ (2 : ℝ) ^ r * C * D := by
  intro j hj
  have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
  have h := ChartEstimates.normBilinearAt
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] W →L[ℝ] W) (hf.of_le hj') (hg.of_le hj')
  have hL : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] W →L[ℝ] W)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_lsmul_le
  have hsum : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = 2 ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  calc
    _ ≤ _ := h
    _ ≤ 1 * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * C * D := by
      gcongr with i hi
      · exact hf' i (by have := Finset.mem_range.mp hi; omega)
      · exact hg' (j - i) (by omega)
    _ = (2 : ℝ) ^ j * C * D := by rw [one_mul, ← Finset.sum_mul, ← Finset.sum_mul, hsum]
    _ ≤ _ := by gcongr; norm_num

end SigmaModel.TransferSmooth


