module

public import Phi44.Proofs.S8a.StepCCont.Hessian
public import Phi44.Defs.S8a.Growth
import Phi44.Proofs.S8a.StepCCont.Growth
import Phi44.Proofs.S8a.StepC.Average
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-! # The averaged expansion at the original stiffness

We apply the interpolation formula to the full perturbation and to its
quadratic mass term separately (paper lines 1881–1883, 1901 and 2053).
-/

open Matrix MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N]
variable {ν t r gm : ℝ} {H : TorusField (b * N) → ℝ}

private theorem stepCCont_error_integrable {P : ℕ} [NeZero P] {ℓ : ℕ} {u R B D : ℝ}
    {E : TorusField P → ℝ} (hR : 0 < R)
    (hC : (refCov b ℓ P ν u).PosDef) (hB : ∀ x, refCov b ℓ P ν u x x ≤ B)
    (hE : ContDiff ℝ 2 E) (he : DerivBound R 2 E D) (x y : TorusSite P) :
    Integrable (fun z => hessian E z x y) (refLaw b ℓ P ν u) := by
  have hc : Continuous (fun z => hessian E z x y) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => TorusField P) ℝ
      (fun i => Pi.single (![x, y] i) 1)).continuous.comp
      (hE.continuous_iteratedFDeriv (m := 2) le_rfl)
  have hi := ((stepC_average_envelope hR hC hB ![x, y]).1).const_mul D
  refine hi.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  exact he z ![x, y]

/-- At `ν`, the centered Hessian consists of the transported remainder,
the Wick contribution and the averaged expansion error (e.B', line 2053).
The inputs are the order-two clauses of Lemma 8.6 (iii) and Lemma 8.7,
the derivative bounds of Lemma 8.8 and part (a), and the reference domains. -/
public theorem stepCCont_B_original
    {θ R B D : ℝ} (hR : 0 < R)
    (hc : IsCoords b m (b * N) θ t H ν r gm)
    (hC : (refCov b m (b * N) ν t).PosDef)
    (hC' : (refCov b (m + 1) N ν ((b : ℝ)^2 * t)).PosDef)
    (hB : ∀ x, refCov b (m + 1) N ν ((b : ℝ)^2 * t) x x ≤ B)
    (hT : (refInvDerivT b m (b * N) ν t).IsSymm)
    (hT' : (refInvDerivT b (m + 1) N ν ((b : ℝ)^2 * t)).IsSymm) :
    let t' := (b : ℝ)^2 * t
    let V := stepV b m (b * N) ν t H
    let V₂ := fun z => ν * r * massQuad b m (b * N) ν t z
    let V₄ := quarticPart b m (b * N) ν t gm
    let μ₀ := fun z : TorusField N => conditionalLaw b (refQuad b m (b * N) ν t) z
    let U := fun z : TorusField N => ∫ φ, V φ ∂μ₀ z
    let W := fun z : TorusField N => jointCumulant (μ₀ z) ![V₄, V₄]
    let E := fun z : TorusField N => rgStep b N H z - refQuad b (m + 1) N ν t' z - U z + 1 / 2 * W z
    (∀ i, 1 ≤ i → i ≤ 2 → ∃ Dv ≥ 0, DerivBound R i V Dv) →
    (∀ i, 1 ≤ i → i ≤ 2 → ∃ Dv ≥ 0, DerivBound R i V₂ Dv) →
    (∀ F : TorusField (b * N) → ℝ, HasExpGrowthDerivsThrough 2 F →
      let G := fun z : TorusField N => ∫ φ, F φ ∂μ₀ z
      ContDiff ℝ ∞ G ∧ ∀ xy, Integrable (fun z => derivEntry 2 G z xy) (refLaw b (m + 1) N ν t') ∧
        refAvgDeriv b (m + 1) N ν t' 2 G xy =
          contractJ b m N ν t (refAvgDeriv b m (b * N) ν t 2 F) xy) →
    (∃ c : ℝ, ∀ z, ∫ φ, V₂ φ ∂μ₀ z =
      1 / 2 * (b : ℝ)^2 * ν * r * (z ⬝ᵥ (refInvDerivT b (m + 1) N ν t' *ᵥ z)) + c) →
    ContDiff ℝ 2 W →
    (∀ x y, Integrable (fun z => hessian W z x y) (refLaw b (m + 1) N ν t')) →
    (∀ x y, refAvgHessian b (m + 1) N ν t' W x y = ν^4 * gm^2 * (12 * stepS b m N ν t x y)) →
    ContDiff ℝ 2 E → DerivBound R 2 E D →
    coordB b (m + 1) N t' (rgStep b N H) ν =
      (((b : ℝ)^2 * ν * r) • refInvDerivT b (m + 1) N ν t') +
        (refJ b m N ν t)ᵀ * coordF2 b m (b * N) t H ν r * refJ b m N ν t -
        (6 * (ν^4 * gm^2)) • stepS b m N ν t + refAvgHessian b (m + 1) N ν t' E := by
  intro t' V V₂ V₄ μ₀ U W E hDV hDV₂ hI hM hW hiW hVar hE he
  let J := refJ b m N ν t
  let T := refInvDerivT b m (b * N) ν t
  let T' := refInvDerivT b (m + 1) N ν t'
  have hH : ContDiff ℝ 2 H := hc.1.2.2.1.of_le (by norm_num)
  have hQ : ContDiff ℝ 2 (refQuad b m (b * N) ν t) :=
    (stepCCont_quadratic_smooth ((refCov b m (b * N) ν t)⁻¹)).of_le (by simp)
  have hV : ContDiff ℝ 2 V := (hH.sub contDiff_const).sub hQ
  have hV₂ : ContDiff ℝ 2 V₂ :=
    (contDiff_const.mul (stepCCont_quadratic_smooth T)).of_le (by simp)
  have hIV := hI V (stepCCont_growth (k := 2) hR.le (by decide) hV hDV)
  have hIV₂ := hI V₂ (stepCCont_growth (k := 2) hR.le (by decide) hV₂ hDV₂)
  have hiE := stepCCont_error_integrable hR hC' hB hE he
  have hB0 := stepCCont_averaged_expansion (H' := rgStep b N H) J hC hC' hH (hIV.1.of_le (by simp)) hW hE
    (by funext z; dsimp [E]; ring)
    (fun x y => hc.1.2.2.2.2.2 ν hc.2.1 ![x, y]) (fun x y => (hIV.2 ![x, y]).1)
    hiW hiE (fun xy => (hIV.2 xy).2) (stepS b m N ν t) hVar
  obtain ⟨c, hc₂⟩ := hM
  have hmassfun : (fun z => ∫ φ, V₂ φ ∂μ₀ z) =
       fun z => ((b : ℝ)^2 * ν * r) * (1 / 2 * (z ⬝ᵥ (T' *ᵥ z))) + c := by
    funext z
    rw [hc₂ z]
    ring
  have hMass : Jᵀ * ((ν * r) • T) * J = ((b : ℝ)^2 * ν * r) • T' := by
    ext x y
    have hh := (hIV₂.2 ![x, y]).2
    rw [hmassfun,
      stepCCont_avg_quad (b := b) (ν := ν) (ℓ := m + 1) (u := t') T' hT' _ _,
      show V₂ = (fun z => (ν * r) * (1 / 2 * (z ⬝ᵥ (T *ᵥ z))) + 0) by
        funext z; exact (add_zero _).symm,
      stepCCont_avg_quad (b := b) (ν := ν) (ℓ := m) (u := t) T hT _ _] at hh
    change ((b : ℝ)^2 * ν * r) * T' x y =
      contract (fun _ : Fin 2 => J) (fun zs => ((ν * r) • T) (zs 0) (zs 1)) ![x, y] at hh
    rw [stepCCont_contract_two] at hh
    exact hh.symm
  have hSplit : coordB b m (b * N) t H ν =
      coordF2 b m (b * N) t H ν r + (ν * r) • T := by
    unfold coordF2
    exact (sub_add_cancel _ ((ν * r) • T)).symm
  change _ = ((b : ℝ)^2 * ν * r) • T' + Jᵀ * coordF2 b m (b * N) t H ν r * J -
    (6 * (ν^4 * gm^2)) • stepS b m N ν t + _
  rw [hB0, hSplit, Matrix.mul_add, Matrix.add_mul, hMass, add_comm
    (Jᵀ * coordF2 b m (b * N) t H ν r * J)]

end Phi44.Proofs
