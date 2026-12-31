module

public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Phi44.Proofs.S7b.Ord24.TranslatedCubic
import Phi44.Proofs.S7b.Ord5.Algebra
import Phi44.Proofs.S7b.Adm.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Nonnegativity of the cubic–cubic Gaussian tensor

For paper lines 1487–1491, the fourth directional derivative of the
covariance under translation isolates the variance of the linear
coefficient in the fine field. This gives the sign on the diagonal
of the outgoing tensor.
-/

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Matrix ContDiff NNReal ENNReal

namespace Phi44.Proofs.Ord24

variable {b N : ℕ} [NeZero b] [NeZero N]

private theorem mixedCubicGrowth
    {X : Type} [Fintype X] (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => X → ℝ) ℝ)
    (v : X → ℝ) (I : Finset (Fin 3)) :
    HasExpGrowth (fun z => T (I.piecewise (fun _ => v) (fun _ => z))) := by
  let f := fun (z : X → ℝ) => I.piecewise (fun _ => v) (fun _ => z)
  have hc : Continuous f := by
    refine continuous_pi fun i => ?_
    by_cases hi : i ∈ I
    · simpa only [f, Finset.piecewise, ite_eq_left hi] using (continuous_const : Continuous fun _ : X → ℝ => v)
    · have hEq : (fun z => f z i) = id := by
        funext z
        simp only [f, Finset.piecewise, ite_eq_right hi, id_eq]
      rw [hEq]
      exact continuous_id
  refine ⟨T.cont.comp hc, ‖T‖ * (1 + ‖v‖) ^ 3, 3, fun z => ?_⟩
  have hh (i : Fin 3) : ‖f z i‖ ≤ (1 + ‖v‖) * Real.exp ‖z‖ := by
    have hv : 1 ≤ 1 + ‖v‖ := le_add_of_nonneg_right (norm_nonneg _)
    have hz : 1 ≤ Real.exp ‖z‖ := Real.one_le_exp (norm_nonneg _)
    by_cases hi : i ∈ I
    · simp only [f, Finset.piecewise, ite_eq_left hi]
      exact (le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_right (zero_le_one.trans hv) hz)
    · simp only [f, Finset.piecewise, ite_eq_right hi]
      exact ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp ‖z‖)).trans
        (le_mul_of_one_le_left (Real.exp_nonneg _) hv)
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ‖T‖ * ∏ i, ‖f z i‖ := T.le_opNorm _
    _ ≤ ‖T‖ * ∏ _ : Fin 3, ((1 + ‖v‖) * Real.exp ‖z‖) :=
      mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hh i)) (norm_nonneg _)
    _ = _ := by
      simp only [prod_const, card_univ, Fintype.card_fin, mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_assoc]

/-- The diagonal of the joint cumulant tensor with two cubic factors
and four observations is nonnegative for a Gaussian translation law. -/
public theorem gaussianCubicSign
    (hcoarse : JointCumulant.DerivCoarse.Stmt) (hexp : GibbsLaw.ExpMoments.Stmt)
    {V : TorusField (b * N) → ℝ} (hV : HasBoundedHigherDerivs V) {c : ℝ} (hc : 0 < c)
    (hGE : ∀ z', HessianGE c (conditionalPotential b V z'))
    (L : TorusField N →L[ℝ] TorusField (b * N))
    (hLaw : ∀ z', conditionalLaw b V z' = (conditionalLaw b V 0).map (fun z => L z' + z))
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => TorusField (b * N)) ℝ) (h : TorusField N) :
    let F := fun z => T (fun _ => z) / 6
    0 ≤ ∑ ys : Fin 4 → TorusSite N,
      jointCumulant (conditionalLaw b V 0)
        (Fin.append (fun _ : Fin 2 => F) (fun i z => (blockAvg b N *ᵥ z) (ys i))) * ∏ i, h (ys i) := by
  let F := fun z => T (fun _ => z) / 6
  let G := fun z' => jointCumulant (conditionalLaw b V z') (fun _ : Fin 2 => F)
  have hTF := mixedCubicGrowth T 0 ∅
  have hF : HasExpGrowth F := by
    obtain ⟨hcont, C, a, hC⟩ := hTF
    refine ⟨?_, C / 6, a, ?_⟩
    · exact (T.cont.comp (continuous_pi fun _ => continuous_id)).div_const _
    · intro z
      unfold F
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by simpa only [Finset.piecewise_empty] using hC z) (by norm_num)
  obtain ⟨hdens, hG, hentry⟩ := hcoarse b N V c hc hV hGE 2 (by decide)
    (fun _ => F) (fun _ => hF)
  have hm (p : TorusField N) : ∀ a : ℝ, Integrable (fun z => Real.exp (a * ‖z‖)) (conditionalLaw b V p) := by
    have hsm : ContDiff ℝ 2 (conditionalPotential b V p) := by
      unfold conditionalPotential
      refine (hV.contDiff.of_le (by simp)).add (contDiff_const.mul (ContDiff.sum fun y _ => ?_))
      have hB : ContDiff ℝ 2 (fun z : TorusField (b * N) => (blockAvg b N *ᵥ z) y) :=
        ((ContinuousLinearMap.proj y).comp (blockAvg b N).mulVecLin.toContinuousLinearMap).contDiff
      exact (hB.sub contDiff_const).pow 2
    exact (hexp (TorusSite (b * N)) _ c hc hsm (hGE p)).2.2
  have htwo : ((2 : ℝ≥0) : ℝ≥0∞) = 2 := by norm_num
  have hGV (p : TorusField N) : G p = variance F (conditionalLaw b V p) := by
    let _ : IsProbabilityMeasure (conditionalLaw b V p) := (hdens p).isProbabilityMeasure
    have hf : MemLp F 2 (conditionalLaw b V p) :=
      by rw [← htwo]; exact ordFive_memLp (hm p) hF (2 : ℝ≥0)
    unfold G
    rw [jointCumulant_fin_two, ← covariance_self hf.aemeasurable, covariance_eq_sub hf hf]
    rfl
  let J : ℝ →L[ℝ] TorusField N := (ContinuousLinearMap.id ℝ ℝ).smulRight h
  have hJ (t : ℝ) : J t = t • h := rfl
  have hdir : iteratedDeriv 4 (G ∘ J) 0 = iteratedFDeriv ℝ 4 G 0 (fun _ => h) := by
    rw [iteratedDeriv_eq_iteratedFDeriv, J.iteratedFDeriv_comp_right hG (0 : ℝ) (i := 4) (by simp),
      map_zero, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    simp only [hJ, one_smul]
    rfl
  have hcomp (t : ℝ) : (G ∘ J) t = variance F ((conditionalLaw b V 0).map (fun z => t • L h + z)) := by
    rw [Function.comp_apply, hGV, hLaw, hJ, map_smul]
  have hnon : 0 ≤ iteratedDeriv 4 (G ∘ J) 0 := by
    let _ : IsProbabilityMeasure (conditionalLaw b V 0) := (hdens 0).isProbabilityMeasure
    rw [funext hcomp]
    apply translatedCubicVariance _ T (L h)
    intro I
    rw [← htwo]
    exact ordFive_memLp (hm 0) (mixedCubicGrowth T (L h) I) (2 : ℝ≥0)
  rw [hdir, adm_tensor_expand] at hnon
  change 0 ≤ ∑ ys : Fin 4 → TorusSite N,
    jointCumulant (conditionalLaw b V 0)
      (Fin.append (fun _ : Fin 2 => F) (fun i z => (blockAvg b N *ᵥ z) (ys i))) * ∏ i, h (ys i)
  simp_rw [← fun ys => (hentry 4 0 ys).2]
  simpa only [G, mul_comm (∏ i : Fin 4, _)] using hnon

end Phi44.Proofs.Ord24
