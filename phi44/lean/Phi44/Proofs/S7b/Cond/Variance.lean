module

public import Phi44.Statements.Foundations.Fnd.Cumulants
public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.S7b.HsBl.Scalar
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The coordinate variance and exponential bound of Proposition 7.9(ii), paper line 1273. -/

open MeasureTheory ProbabilityTheory
open scoped ContDiff Matrix

namespace Phi44.Proofs

variable {X : Type} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
/-- A point evaluation is bounded by the squared fourth norm. -/
public theorem cond_eval_sq_le (f : X → ℝ) (x : X) :
    f x ^ 2 ≤ √(∑ y, f y ^ 4) := by
  have h := Finset.single_le_sum (f := fun y => f y ^ 4)
    (fun y _ => by positivity) (Finset.mem_univ x)
  simpa only [show f x ^ 4 = (f x ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
    using Real.sqrt_le_sqrt h

private theorem cond_hessian_invertible {W : (X → ℝ) → ℝ} {a : ℝ} (ha : 0 < a)
    (hH : HessianGE a W) (z : X → ℝ) :
    IsUnit (Matrix.of fun i j => sitePartial i (sitePartial j W) z) := by
  let A : Matrix X X ℝ := Matrix.of fun i j => sitePartial i (sitePartial j W) z
  change IsUnit A
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v huv
  have hz : A *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  have h := hH z (u - v)
  have he : (∑ i, ∑ j, (u - v) i * A i j * (u - v) j) = 0 := by
    simp only [mul_assoc, ← Finset.mul_sum]
    change (u - v) ⬝ᵥ (A *ᵥ (u - v)) = 0
    rw [hz, dotProduct_zero]
  rw [show (∑ i, ∑ j, (u - v) i * sitePartial i (sitePartial j W) z * (u - v) j) = _ from he] at h
  funext i
  have hi := (Finset.single_le_sum (f := fun j => (u - v) j ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)).trans (nonpos_of_mul_nonpos_right h ha)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _)))

/-- The diagonal bound follows directly by applying the screened Sobolev bound
to the Hessian inverse column. -/
public theorem cond_coordinate_variance (hBL : BrascampLieb.Stmt)
    {W : (X → ℝ) → ℝ} {a K : ℝ} (ha : 0 < a) (hK : 0 < K)
    (hW : ContDiff ℝ 2 W) (hH : HessianGE a W)
    (hS : ∀ z f : X → ℝ,
      √(∑ y, f y ^ 4) ≤ K * ∑ i, f i * ∑ j, sitePartial i (sitePartial j W) z * f j)
    (x : X) (m : ℝ) :
    MemLp (fun z : X → ℝ => z x - m) 2 (gibbsLaw W) ∧
      variance (fun z : X → ℝ => z x - m) (gibbsLaw W) ≤ K := by
  let L : (X → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj x
  let F (z : X → ℝ) := z x - m
  have hF (z : X → ℝ) : HasFDerivAt F L z := L.hasFDerivAt.sub_const m
  have hg (z : X → ℝ) (i : X) : sitePartial i F z = (Pi.single x 1 : X → ℝ) i := by
    rw [sitePartial, (hF z).fderiv]
    change (Pi.single i (1 : ℝ) : X → ℝ) x = _
    simp only [Pi.single_apply, eq_comm]
  have hE : HasExpGradient F := by
    refine ⟨fun z => (hF z).differentiableAt, ‖L‖, 0, fun z => ?_⟩
    rw [(hF z).fderiv, zero_mul, Real.exp_zero, mul_one]
  let A (z : X → ℝ) : Matrix X X ℝ := Matrix.of fun i j => sitePartial i (sitePartial j W) z
  let v (z : X → ℝ) := (A z)⁻¹ *ᵥ Pi.single x 1
  have hv (z : X → ℝ) : A z *ᵥ v z = Pi.single x 1 := by
    change A z *ᵥ ((A z)⁻¹ *ᵥ Pi.single x 1) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp
      (cond_hessian_invertible ha hH z)), Matrix.one_mulVec]
  have he (z : X → ℝ) (i : X) :
      ∑ j, sitePartial i (sitePartial j W) z * v z j = sitePartial i F z := by
    rw [hg]
    exact congrFun (hv z) i
  obtain ⟨hD, hBL⟩ := hBL X W a ha hW hH
  let := hD.isProbabilityMeasure
  obtain ⟨hLp, hInt, hvar⟩ := hBL F hE v he
  have hs (z : X → ℝ) : (∑ i, sitePartial i F z * v z i) = v z x := by
    simp only [hg, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have hb (z : X → ℝ) : v z x ≤ K := by
    have h := (cond_eval_sq_le (v z) x).trans (hS z (v z))
    simp_rw [he, mul_comm (v z _), hs] at h
    by_cases hz : 0 < v z x
    · exact le_of_mul_le_mul_right (by simpa only [pow_two] using h) hz
    · exact (le_of_not_gt hz).trans hK.le
  refine ⟨hLp, hvar.trans ?_⟩
  simpa [Measure.real] using
    (integral_mono hInt (integrable_const K) fun z => (hs z).trans_le (hb z))

private theorem cond_tilt_hessian {W : (X → ℝ) → ℝ} (hW : ContDiff ℝ 2 W)
    (x : X) (m s : ℝ) :
    ∀ z i j, sitePartial i (sitePartial j (fun w => W w - s * (w x - m))) z =
      sitePartial i (sitePartial j W) z := by
  let L : (X → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj x
  have hQ (w : X → ℝ) : HasFDerivAt (fun w : X → ℝ => s * (w x - m)) (s • L) w :=
    (L.hasFDerivAt.sub_const m).const_mul s
  intro z i j
  have he : sitePartial j (fun w => W w - s * (w x - m)) =
      fun w => sitePartial j W w - (s • L) (Pi.single j 1) := by
    funext w
    exact congrFun (congrArg DFunLike.coe
      (((hW.differentiable (by norm_num) w).hasFDerivAt.sub (hQ w)).fderiv)) (Pi.single j 1)
  rw [he]
  have hd := (HsBl.partial_contDiff hW (m := 1) (by norm_num) j).differentiable (by norm_num) z
  exact congrArg (fun D : (X → ℝ) →L[ℝ] ℝ => D (Pi.single i 1)) (hd.hasFDerivAt.sub_const _).fderiv

/-- A linear tilt preserves the full screened form. The tilted-variance bound
therefore gives the exponential estimate for the centered coordinate. -/
public theorem cond_coordinate_exp (hBL : BrascampLieb.Stmt)
    (hSG : SubGaussian.ofTiltedVariance.Stmt) {W : (X → ℝ) → ℝ} {a K : ℝ}
    (ha : 0 < a) (hK : 0 < K) (hW : ContDiff ℝ 2 W) (hH : HessianGE a W)
    (hD : HasGibbsDensity W) (hExp : ∀ r : ℝ, Integrable (fun z => Real.exp (r * ‖z‖)) (gibbsLaw W))
    (hS : ∀ z f : X → ℝ,
      √(∑ y, f y ^ 4) ≤ K * ∑ i, f i * ∑ j, sitePartial i (sitePartial j W) z * f j)
    (x : X) :
    ∀ s : ℝ, Integrable (fun z => Real.exp (s * (z x - ∫ w, w x ∂gibbsLaw W))) (gibbsLaw W) ∧
      ∫ z, Real.exp (s * (z x - ∫ w, w x ∂gibbsLaw W)) ∂gibbsLaw W ≤
        Real.exp (K * s ^ 2 / 2) := by
  let := hD.isProbabilityMeasure
  let m := ∫ w, w x ∂gibbsLaw W
  let F (z : X → ℝ) := z x - m
  have hF : Continuous F := (continuous_apply x).sub continuous_const
  have hm : Integrable (fun w : X → ℝ => w x) (gibbsLaw W) := by
    have h := (cond_coordinate_variance hBL ha hK hW hH hS x 0).1
    simp only [sub_zero] at h
    exact h.integrable (by norm_num)
  have hc : ∫ z, F z ∂gibbsLaw W = 0 := by
    rw [show F = fun z => z x - m from rfl, integral_sub hm (integrable_const m)]
    simp [m]
  have hi (s : ℝ) : Integrable (fun z => Real.exp (s * F z)) (gibbsLaw W) := by
    apply ((hExp |s|).const_mul (Real.exp (-(s * m)))).mono'
    · exact (Real.continuous_exp.comp (hF.const_mul s)).aestronglyMeasurable
    · refine ae_of_all _ fun z => ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.exp_le_exp]
      have h : s * z x ≤ |s| * ‖z‖ := (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (Real.norm_eq_abs (z x) ▸ norm_le_pi_norm z x) (abs_nonneg s))
      dsimp [F]
      linarith only [h, show s * (z x - m) = s * z x - s * m by ring]
  have hV (s : ℝ) : variance F ((gibbsLaw W).tilted fun z => s * F z) ≤ K := by
    let Wt := fun z => W z - s * F z
    have hWt : ContDiff ℝ 2 Wt := by
      have h : ContDiff ℝ 2 F := (contDiff_apply ℝ ℝ x).sub contDiff_const
      exact hW.sub (h.const_smul s)
    have hE := cond_tilt_hessian hW x m s
    have hHt : HessianGE a Wt := by
      intro z f
      simp only [Wt, F, hE, hH z f]
    have hSt : ∀ z f : X → ℝ, √(∑ y, f y ^ 4) ≤
        K * ∑ i, f i * ∑ j, sitePartial i (sitePartial j Wt) z * f j := by
      intro z f
      simpa only [Wt, F, hE] using hS z f
    rw [gibbsLaw, tilted_tilted hD.1,
      show (fun z => -W z) + (fun z => s * F z) = (fun z => -Wt z) from
        funext fun _ => by dsimp [Wt]; ring]
    exact (cond_coordinate_variance hBL ha hK hWt hHt hSt x m).2
  exact fun s => ⟨hi s, hSG _ _ F K hF.measurable hi hc hV s⟩

end Phi44.Proofs
