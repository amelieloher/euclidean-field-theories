module

public import Phi44.Proofs.S1314.Generator.BoxFlow
import all Phi44.Proofs.S1314.Generator.BoxFlow
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-! The box potential, its integrable Gibbs weight, and its drift. -/

noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped Gradient Matrix ContDiff InnerProductSpace Topology NNReal

namespace Phi44.Proofs.Generator

/-- The box Hamiltonian with zero exterior spins. -/
public def boxPotential (S : Finset Site) (m g : ℝ) : BoxE S → ℝ :=
  potential S m g

/-- A lower Hessian bound for the box potential, with sign reversed. -/
public def boxCurvatureBound (S : Finset Site) (m : ℝ) : ℝ :=
  curvatureBound S m

/-- Smoothness of the box Hamiltonian. -/
public theorem boxPotential_smooth (S : Finset Site) (m g : ℝ) :
    ContDiff ℝ 2 (boxPotential S m g) :=
  potential_smooth S m g

/-- The Hessian of the box Hamiltonian is bounded below. -/
public theorem boxPotential_hessian_bound (S : Finset Site) (m g : ℝ) (hg : 0 ≤ g)
    (u v : BoxE S) :
    -(boxCurvatureBound S m) * ‖v‖ ^ 2 ≤
      ⟪v, TorusRev.Infra.HelfferSjostrand.hess (boxPotential S m g) u v⟫_ℝ :=
  potential_hess S m g hg u v

/-- The box gradient is the negative zero-exterior drift in each spin. -/
public theorem boxPotential_gradient_coordinate (S : Finset Site) (m g : ℝ)
    (u : BoxE S) (x : S) :
    (∇ (boxPotential S m g) u) x = -langevinDrift m g (extend S u) x := by
  change (∇ (potential S m g) u) x = _
  rw [force_grad]
  exact force_eq S m g u x

/-- The existing zero-exterior flow is the gradient diffusion for the box potential. -/
public theorem box_path_eq_gradient_diffusion (S : Finset Site) (m g : ℝ) (hg : 0 ≤ g)
    (u : BoxE S) (w : C(ℝ≥0, BoxE S)) (t : ℝ≥0) :
    boxPath S m g hg u w t = extend S (TorusRev.Infra.gradientDiffusionPath
      (boxPotential S m g) (boxPotential_smooth S m g) (boxCurvatureBound S m)
      (boxPotential_hessian_bound S m g hg) u w t) := by
  simp only [boxPath, Real.toNNReal_coe]
  rfl

/-- The box Gibbs weight is integrable for positive quartic coupling. -/
public theorem boxPotential_weight_integrable (S : Finset Site) (m g : ℝ) (hg : 0 < g) :
    Integrable (fun x => Real.exp (-boxPotential S m g x)) := by
  let K := (‖adj S‖ - (8 + m)) / 2 + 1
  let C := K ^ 2 / g
  let b (z : ℝ) := Real.exp (C - z ^ 2)
  have hb : Integrable b := by
    simpa only [b, sub_eq_add_neg, Real.exp_add, neg_mul, one_mul] using
      (integrable_exp_neg_mul_sq (b := 1) zero_lt_one).const_mul (Real.exp C)
  have hprod : Integrable (fun x : S → ℝ => ∏ i, b (x i)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun _ => b) (fun _ => hb)
  have hprod' : Integrable (fun x : BoxE S => ∏ i, b (x i)) :=
    (PiLp.volume_preserving_ofLp _).integrable_comp hprod.aestronglyMeasurable |>.2 hprod
  refine hprod'.mono' ((Real.continuous_exp.comp (boxPotential_smooth S m g).continuous.neg).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_sum, Real.exp_le_exp]
  have ha : ⟪x, adj S x⟫_ℝ ≤ ‖adj S‖ * ‖x‖ ^ 2 :=
    (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
      ((adj S).le_opNorm x) (norm_nonneg _)).trans_eq (by ring))
  have h₁ : -boxPotential S m g x ≤ ∑ i : S, ((K - 1) * x i ^ 2 - g / 4 * x i ^ 4) := by
    unfold boxPotential potential
    rw [EuclideanSpace.real_norm_sq_eq] at ha
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    dsimp only [K]
    nlinarith only [ha]
  refine h₁.trans (Finset.sum_le_sum fun i _ => ?_)
  change (K - 1) * x i ^ 2 - g / 4 * x i ^ 4 ≤ C - x i ^ 2
  have h : 0 ≤ g / 4 * (x i ^ 2 - 2 * K / g) ^ 2 := by positivity
  have he : g / 4 * (x i ^ 2 - 2 * K / g) ^ 2 =
      g / 4 * x i ^ 4 - K * x i ^ 2 + C := by
    unfold C
    field_simp
    ring
  linarith only [h, he]

end Phi44.Proofs.Generator
