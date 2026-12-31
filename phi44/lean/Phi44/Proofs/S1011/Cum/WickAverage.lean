module

public import Phi44.Defs.S8a.Growth
public import Phi44.Defs.S1011.Chains
public import Phi44.Proofs.S1011.Cum.GaussianTilt
import Phi44.Proofs.S1011.Cum.GeneratorJet
import Phi44.Proofs.S1011.Cum.GeneratorIntegral
import Phi44.Proofs.S1011.Cum.ShiftJet
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Four derivatives of the Cameron–Martin identity

The Gaussian Wick pairing in Lemma 11.7, paper lines 3726–3728.
-/

public section

open MeasureTheory
open scoped Matrix ContDiff BigOperators

namespace Phi44.Proofs.Cum

private noncomputable def pair {X : Type*} [Fintype X] (A : Matrix X X ℝ) :
    (X → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] ℝ :=
  ∑ i, (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.proj i)
    ((ContinuousLinearMap.proj i).comp A.mulVecLin.toContinuousLinearMap)

private theorem pair_apply {X : Type*} [Fintype X] (A : Matrix X X ℝ) (x y : X → ℝ) :
    pair A x y = x ⬝ᵥ (A *ᵥ y) := by
  simp only [pair, _root_.sum_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
  rfl

private theorem pair_single {X : Type*} [Fintype X] [DecidableEq X]
    (A : Matrix X X ℝ) (i j : X) :
    pair A (Pi.single i 1) (Pi.single j 1) = A i j := by
  simp [pair_apply, single_dotProduct, Matrix.col]

private theorem pair_symm {X : Type*} [Fintype X] (A : Matrix X X ℝ) (hA : Aᵀ = A)
    (x y : X → ℝ) : pair A x y = pair A y x := by
  rw [pair_apply, pair_apply]
  conv_lhs => rw [← hA]
  exact Matrix.dotProduct_transpose_mulVec A x y

/-- The fourth derivative of the Wick generating function along four unit
fields is the indexed Wick product at the four sites. -/
theorem generator_derivative_wickProduct {X : Type*} [Fintype X] [DecidableEq X]
    (C : Matrix X X ℝ) (hC : Cᵀ = C) (x : X → ℝ) (y : Fin 4 → X) :
    iteratedFDeriv ℝ 4 (fun f => Real.exp (f ⬝ᵥ x - 1 / 2 * (f ⬝ᵥ (C *ᵥ f)))) 0
      (fun i => Pi.single (y i) 1) = wickProduct C 4 y x := by
  let l := pair (1 : Matrix X X ℝ) x
  have hl (f : X → ℝ) : l f = f ⬝ᵥ x := by
    simp only [l, pair_apply, Matrix.one_mulVec, dotProduct_comm]
  simp_rw [← hl, ← pair_apply]
  rw [wick_generator_fourth_derivative l (pair C) (pair_symm C hC)]
  simp only [hl, single_dotProduct, one_mul, pair_single]
  simp [wickProduct, Fin.sum_univ_succ, Fin.tail, Fin.removeNth, Fin.succAbove]
  ring

/-- The fourth Wick pairing with an energy is the integrated fourth
derivative in the four covariance directions. -/
theorem integral_refLaw_wickProduct_mul (hquad : GibbsLaw.quadratic.Stmt)
    (b : ℕ) [NeZero b] (m N : ℕ) [NeZero N] (ν t : ℝ)
    (hC : (refCov b m N ν t).PosDef) (H : TorusField N → ℝ)
    (hH : HasExpGrowthDerivsThrough 4 H) (y : Fin 4 → TorusSite N) :
    (∫ x, wickProduct (refCov b m N ν t) 4 y x * H x ∂refLaw b m N ν t) =
      ∫ x, iteratedFDeriv ℝ 4 H x (fun i => refCov b m N ν t *ᵥ Pi.single (y i) 1)
        ∂refLaw b m N ν t := by
  let C := refCov b m N ν t
  let μ := refLaw b m N ν t
  let L : TorusField N →L[ℝ] TorusField N := C.mulVecLin.toContinuousLinearMap
  let l := pair (1 : Matrix (TorusSite N) (TorusSite N) ℝ)
  let Q : TorusField N → ℝ := fun f => -(1 / 2 : ℝ) * pair C f f
  let e (i : Fin 4) : TorusField N := Pi.single (y i) 1
  have hsym : Cᵀ = C := hC.isHermitian.isSymm.eq
  have hQ : ContDiff ℝ ∞ Q :=
    contDiff_const.mul ((pair C).contDiff.clm_apply contDiff_id)
  have he (f x : TorusField N) : l x f + Q f = f ⬝ᵥ x - 1 / 2 * (f ⬝ᵥ (C *ᵥ f)) := by
    simp only [l, Q, pair_apply, Matrix.one_mulVec, dotProduct_comm x, neg_mul, sub_eq_add_neg]
  have htilt : (fun f => ∫ x, Real.exp (l x f + Q f) * H x ∂μ) =
      fun f => ∫ x, H (x + L f) ∂μ := by
    funext f
    simp_rw [he]
    exact integral_refLaw_exp_linear hquad b m N ν t hC f H
  obtain ⟨K, a, hK⟩ := hH.2 0 (Nat.zero_le _)
  have hbound (x : TorusField N) : |H x| ≤ K * Real.exp (a * ‖x‖) := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hK x
  have hexp := integrable_exp_norm_refLaw b m N ν t
  obtain ⟨hint, hi⟩ :=
    iteratedFDeriv_integral_generator μ hexp Q l hQ H hH.1.continuous.measurable K a hbound 4 0
  rw [htilt, iteratedFDeriv_integral_translate μ hexp H L 4 hH.1 hH.2 0] at hi
  have hi₀ (x : TorusField N) :
      iteratedFDeriv ℝ 4 (fun f => Real.exp (l x f + Q f)) 0 e =
        wickProduct C 4 y x := by
    simp_rw [he]
    exact generator_derivative_wickProduct C hsym x y
  obtain ⟨K₄, a₄, h₄⟩ := hH.2 4 le_rfl
  have hright : Integrable (fun x => (iteratedFDeriv ℝ 4 H (x + L 0)).compContinuousLinearMap
      (fun _ => L)) μ := by
    simp only [map_zero, add_zero]
    refine ((hexp a₄).const_mul (K₄ * ‖L‖ ^ 4)).mono' ?_ (.of_forall fun x => ?_)
    · exact ((ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ) (fun _ : Fin 4 => L)).continuous.comp
        (hH.1.continuous_iteratedFDeriv le_rfl)).aestronglyMeasurable
    · calc
        _ ≤ ‖iteratedFDeriv ℝ 4 H x‖ * ‖L‖ ^ 4 := by
          simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
            (iteratedFDeriv ℝ 4 H x).norm_compContinuousLinearMap_le (fun _ => L)
        _ ≤ _ := by
          rw [mul_right_comm]
          exact mul_le_mul_of_nonneg_right (h₄ x) (by positivity)
  have heq := congrArg (fun M : (TorusField N) [×4]→L[ℝ] ℝ => M e) hi
  rw [ContinuousMultilinearMap.integral_apply hright, ContinuousMultilinearMap.integral_apply hint] at heq
  have hL (f : TorusField N) : L f = C *ᵥ f := rfl
  change (∫ x, wickProduct C 4 y x * H x ∂μ) =
    ∫ x, iteratedFDeriv ℝ 4 H x (fun i => C *ᵥ e i) ∂μ
  simpa only [Matrix.mulVec_zero, add_zero, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    _root_.smul_apply, smul_eq_mul, hi₀, mul_comm (H _), hL] using heq.symm

end Phi44.Proofs.Cum
