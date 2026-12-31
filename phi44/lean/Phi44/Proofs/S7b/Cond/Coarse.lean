module

public import Phi44.Statements.Foundations.S7b.CumulantCalculus
public import Phi44.Proofs.S7b.Cond.Norm
import Mathlib.Analysis.Calculus.MeanValue

/-! The derivative of the conditional mean and its integral along the coarse
line segment, paper lines 1275–1276. -/

open Finset MeasureTheory ProbabilityTheory
open scoped Matrix ContDiff

namespace Phi44.Proofs

/-- Derivatives along a line in coordinates. -/
public theorem cond_line_hasDeriv {X : Type*} [Fintype X] [DecidableEq X] (f : (X → ℝ) → ℝ)
    (hf : Differentiable ℝ f) (z d : X → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (z + s • d)) (∑ i, d i * sitePartial i f (z + t • d)) t := by
  have ht : HasDerivAt (fun s : ℝ => z + s • d) d t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add z
  have he : (∑ i, d i • (Pi.single i (1 : ℝ) : X → ℝ)) = d := (pi_eq_sum_univ' d).symm
  have h := (hf (z + t • d)).hasFDerivAt.comp_hasDerivAt t ht
  have hh : fderiv ℝ f (z + t • d) d = ∑ i, d i * sitePartial i f (z + t • d) := by
    calc
      _ = fderiv ℝ f (z + t • d) (∑ i, d i • (Pi.single i (1 : ℝ) : X → ℝ)) :=
        congrArg (fderiv ℝ f (z + t • d)) he.symm
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, sitePartial]
  rw [← hh]
  exact h

/-- Linear tests have an at-most-exponential gradient. -/
public theorem cond_clm_expGradient {X : Type*} [Fintype X] (L : (X → ℝ) →L[ℝ] ℝ) :
    HasExpGradient L := by
  refine ⟨L.differentiable, ‖L‖, 0, fun z => ?_⟩
  rw [L.hasFDerivAt.fderiv, zero_mul, Real.exp_zero, mul_one]

private theorem cond_clm_expGrowth {X : Type*} [Fintype X] (L : (X → ℝ) →L[ℝ] ℝ) :
    HasExpGrowth L := by
  refine ⟨L.continuous, ‖L‖, 1, fun z => ?_⟩
  rw [one_mul, ← Real.norm_eq_abs]
  exact (L.le_opNorm z).trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (norm_nonneg _))

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- The derivative of a linear block observation is its row coefficient. -/
public theorem cond_block_partial (y : TorusSite n) (i : TorusSite (b * n)) (z : TorusField (b * n)) :
    sitePartial i (fun w => (blockAvg b n *ᵥ w) y) z = blockAvg b n y i := by
  let L : TorusField (b * n) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj y).comp (blockAvg b n).mulVecLin.toContinuousLinearMap
  have he : fderiv ℝ (fun w => (blockAvg b n *ᵥ w) y) z = L := L.hasFDerivAt.fderiv
  rw [sitePartial, he]
  change ((blockAvg b n) *ᵥ Pi.single i 1) y = _
  rw [Matrix.mulVec_single]
  simp only [MulOpposite.op_one, one_smul, Matrix.col_apply]

omit [NeZero b] [NeZero n] in
/-- The derivative of the fine coordinate is the corresponding unit vector. -/
public theorem cond_coord_partial (x i : TorusSite (b * n)) (z : TorusField (b * n)) :
    sitePartial i (fun w : TorusField (b * n) => w x) z = (Pi.single x 1 : TorusField (b * n)) i := by
  let L : TorusField (b * n) →L[ℝ] ℝ := ContinuousLinearMap.proj x
  have he : fderiv ℝ (fun w : TorusField (b * n) => w x) z = L := L.hasFDerivAt.fderiv
  rw [sitePartial, he]
  change (Pi.single i (1 : ℝ) : TorusField (b * n)) x = _
  simp only [Pi.single_apply, eq_comm]

private theorem cond_mean_deriv (hDeriv : JointCumulant.DerivCoarse.Stmt)
    {V : TorusField (b * n) → ℝ} {a : ℝ} (ha : 0 < a) (hV : HasBoundedHigherDerivs V)
    (hH : ∀ p : TorusField n, HessianGE a (conditionalPotential b V p))
    (hLp : ∀ (p : TorusField n) (x : TorusSite (b * n)) (y : TorusSite n),
      MemLp (fun z : TorusField (b * n) => z x) 2 (conditionalLaw b V p) ∧
        MemLp (fun z => (blockAvg b n *ᵥ z) y) 2 (conditionalLaw b V p))
    (x : TorusSite (b * n)) :
    ContDiff ℝ ∞ (fun p : TorusField n => ∫ z, z x ∂conditionalLaw b V p) ∧
      ∀ p y, sitePartial y (fun q : TorusField n => ∫ z, z x ∂conditionalLaw b V q) p =
        covariance (fun z => (blockAvg b n *ᵥ z) y) (fun z => z x) (conditionalLaw b V p) := by
  let F : Fin 1 → TorusField (b * n) → ℝ := fun _ z => z x
  obtain ⟨hD, hs, hd⟩ := hDeriv b n V a ha hV hH 1 (by decide) F
    (fun _ => cond_clm_expGrowth (ContinuousLinearMap.proj x))
  simp only [jointCumulant_fin_one, F] at hs
  refine ⟨hs, fun p y => ?_⟩
  have h := (hd 1 p (fun _ => y)).2
  have hEntry : derivEntry 1 (fun q => jointCumulant (conditionalLaw b V q) F) p (fun _ => y) =
      sitePartial y (fun q : TorusField n => ∫ z, z x ∂conditionalLaw b V q) p := by
    simp only [derivEntry, iteratedFDeriv_one_apply, jointCumulant_fin_one, sitePartial, F]
  let G : Fin 1 → TorusField (b * n) → ℝ := fun _ z => (blockAvg b n *ᵥ z) y
  have h0 : Fin.append F G 0 = F 0 := rfl
  have h1 : Fin.append F G 1 = G 0 := rfl
  change _ = jointCumulant (conditionalLaw b V p) (Fin.append F G) at h
  rw [hEntry, jointCumulant_fin_two, h0, h1] at h
  let : IsProbabilityMeasure (conditionalLaw b V p) := (hD p).isProbabilityMeasure
  rw [covariance_comm, covariance_eq_sub (hLp p x y).1 (hLp p x y).2]
  exact h

/-- Integrating the coordinate-wise covariance estimate along the line from
the zero coarse field gives the drift term in Proposition 7.9(iii). -/
public theorem cond_mean_drift (hDeriv : JointCumulant.DerivCoarse.Stmt)
    {V : TorusField (b * n) → ℝ} {a C c₀ ζ : ℝ} (ha : 0 < a) (hV : HasBoundedHigherDerivs V)
    (hH : ∀ p : TorusField n, HessianGE a (conditionalPotential b V p))
    (hLp : ∀ (p : TorusField n) (x : TorusSite (b * n)) (y : TorusSite n),
      MemLp (fun z : TorusField (b * n) => z x) 2 (conditionalLaw b V p) ∧
        MemLp (fun z => (blockAvg b n *ᵥ z) y) 2 (conditionalLaw b V p))
    (hCov : ∀ p x y, |covariance (fun z => (blockAvg b n *ᵥ z) y) (fun z => z x) (conditionalLaw b V p)| ≤
      C * (b : ℝ) ^ (-ζ) * Real.exp (-c₀ * torusDist x (scaleSite b y) / b))
    (p : TorusField n) (x : TorusSite (b * n)) :
    |(∫ z, z x ∂conditionalLaw b V p) - ∫ z, z x ∂conditionalLaw b V 0| ≤
      C * (b : ℝ) ^ (-ζ) * ∑ y, Real.exp (-c₀ * torusDist x (scaleSite b y) / b) * |p y| := by
  let f (q : TorusField n) := ∫ z, z x ∂conditionalLaw b V q
  obtain ⟨hfs, hfd⟩ := cond_mean_deriv hDeriv ha hV hH hLp x
  have hline := cond_line_hasDeriv f (hfs.differentiable (by simp)) 0 p
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hline t).hasDerivWithinAt)
    (C := C * (b : ℝ) ^ (-ζ) * ∑ y, Real.exp (-c₀ * torusDist x (scaleSite b y) / b) * |p y|)
    (fun t _ => ?_)
  · simpa only [zero_add, one_smul, zero_smul, Real.norm_eq_abs, f] using h
  · rw [Real.norm_eq_abs, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    rw [abs_mul, hfd, mul_comm |p y|]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hCov (0 + t • p) x y) (abs_nonneg (p y))

end Phi44.Proofs
