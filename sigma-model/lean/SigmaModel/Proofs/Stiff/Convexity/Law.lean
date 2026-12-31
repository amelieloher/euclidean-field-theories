module

public import SigmaModel.Proofs.Stiff.Convexity.Bounds
public import SigmaModel.Proofs.Euclid.Gibbs.Normalize
public import SigmaModel.Proofs.Euclid.Radius.Exponential

/-!
# Convexity and concentration of one potential

p.cpt.convex, P2:L2538–2550. A potential whose Hessian is the precision form, a small
block-exponential part and a positive diagonal part is strongly convex, and its law is
concentrated about an approximate minimiser.
-/

public section

namespace SigmaModel.ConditionalConvexity

open Finset MeasureTheory SigmaModel.Compact SigmaModel.Stiff
open scoped ENNReal

variable {g : Grid} {d : ℕ}

/-- The convexity facts from the splitting of the Hessian. -/
theorem Setup.potential_facts (S : Setup g d) (hg : g.Legal)
    (hA : (g.A S.D.φ S.D.incoming.K).transpose = g.A S.D.φ S.D.incoming.K)
    {r ε κ c a B cl : ℝ} (hr : 0 < r) (hε : 0 ≤ ε) (hκ : 0 ≤ κ) (hc0 : 0 < c)
    (hc : c ≤ r/8) (hca : c ≤ a) (hcl : c ≤ cl/4) (hB : 0 ≤ B)
    (hco : ∀ f, cl / (g.L : ℝ)^2 * ∑ x, f x^2 ≤ quadratic (g.A S.D.φ S.D.incoming.K) f)
    (hmom : ∀ x, ∑ y, |g.A S.D.φ S.D.incoming.K x y| * (siteDist x y : ℝ)^2 *
      Real.exp (a * siteDist x y / g.L) ≤ B)
    (hsmall : ε * momentConst g.L r ≤ 1)
    (hrow : ε * (((g.L : ℝ)+1)^2 * DriftHighPrediction.latticeExpSum r) ≤
      cl / (g.L : ℝ)^2 / 2)
    (F : EuclidCoords g.X d → ℝ) (hF : Bg.HasPolynomialJets F)
    (R P : EuclidCoords g.X d →
      EuclidCoords g.X d →L[ℝ] EuclidCoords g.X d →L[ℝ] ℝ)
    (hD : ∀ z h k, fderiv ℝ (fderiv ℝ F) z h k = S.aform h k + R z h k + P z h k)
    (hR : ∀ z x y (v w : Amb d), |R z (insL x v) (insL y w)| ≤
      ε * Real.exp (-r * siteDist (g.index x) (g.index y)) * ‖v‖ * ‖w‖)
    (hP : ∀ z x y (v w : Amb d), |P z (insL x v) (insL y w)| ≤
      (if x = y then κ else 0) * ‖v‖ * ‖w‖)
    (hP0 : ∀ z h, 0 ≤ P z h h) :
    EuclidPotential F (c / (g.L : ℝ)^2) ∧ ConditionalRange c (B+1) F ∧
      (letI := CompactMinimumTools.siteMetric g.fine
       EuclidRange F (envelope (g.A S.D.φ S.D.incoming.K) r ε κ) (c / g.L) (B+1)) := by
  refine envelope_facts hg _ hA hr hε hκ hc0 hc hca hcl hB hmom hsmall hrow F hF
    (fun z x y v w => ?_) (fun z h => ?_)
  · rw [hD]
    refine (abs_add_three _ _ _).trans ?_
    refine (add_le_add (add_le_add (S.aform_block x y v w) (hR z x y v w))
      (hP z x y v w)).trans_eq ?_
    unfold envelope
    ring
  · rw [hD]
    have h1 := S.aform_coercive hco h
    set H : g.X → g.X → ℝ := fun x y =>
      ε * Real.exp (-r * siteDist (g.index x) (g.index y)) with hH
    have h2 := abs_quad_le (R z) H (fun x y v w => hR z x y v w)
      (fun x y => mul_nonneg hε (Real.exp_pos _).le)
      (fun x y => by
        rw [hH]
        dsimp only
        rw [Bg.PathGeometry.dist_comm (g.index x)])
      (R := ε * (((g.L : ℝ)+1)^2 * DriftHighPrediction.latticeExpSum r))
      (fun x => by
        rw [hH]
        dsimp only
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (row_exp hg hr x) hε) h
    have h3 := (abs_le.mp h2).1
    have h4 := hP0 z h
    linarith

/-- The Gibbs facts and the local Gaussian tail. The residual gradient at the reference is
allowed to be `D₀` with `D₀² ≤ 1/b`. -/
theorem law_facts {ι : Type} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι]
    {γ a M b : ℝ} (W : EuclidCoords ι d → ℝ) (B : ι → ι → ℝ) (hb : 0 < b)
    (hW : EuclidPotential W γ) (hR : EuclidRange W B a M) (z0 : EuclidCoords ι d)
    {D₀ S CL : ℝ} (hD : 0 ≤ D₀) (hDb : D₀^2 ≤ 1/b) (hS : 1 ≤ S)
    (hg : ∀ x, ‖euclidSite (euclidGrad W z0) x‖ ≤ D₀)
    (hm : ∀ y : ι, ∑ x : ι, Real.exp (-euclidRate γ a M * dist x y) ≤ S) (hCL : 2 ≤ CL) :
    Integrable (fun z => Real.exp (-b * W z)) ∧ 0 < euclidPartition b W ∧
      IsProbabilityMeasure (euclidLaw b W) ∧
      ∀ x u, 0 ≤ u → euclidLaw b W {z | u < ‖euclidSite (z - z0) x‖} ≤
        ENNReal.ofReal (CL *
          Real.exp (-(1 / (2 * (4/γ * (S/γ + (d : ℝ) * S + 2)))) * b * u^2)) := by
  obtain ⟨h1, h2, h3, _⟩ := EuclidNormalize.proof d γ b W hb hW
  refine ⟨h1, h2, h3, fun x u hu => ?_⟩
  have hγ : 0 < γ := hW.1
  have hS0 : 0 < S := by linarith
  have htail := (EuclidRadiusExponential.proof d γ a M b W B hb hW hR x z0 D₀ S hD hS hg
    (hm x)).2.2 u hu
  refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
  set C := 4/γ * (S * D₀^2 / γ + ((d : ℝ) * S + 2) / b) with hC
  set K := 4/γ * (S/γ + (d : ℝ) * S + 2) with hK
  have hK0 : 0 < K := by positivity
  have hC0 : 0 < C := by
    have : 0 ≤ S * D₀^2 / γ := by positivity
    have : 0 < ((d : ℝ) * S + 2) / b := by positivity
    rw [hC]
    exact mul_pos (by positivity) (by linarith)
  have hCK : C ≤ K / b := by
    have h4 : S * D₀^2 / γ ≤ S/γ / b := by
      have : S * D₀^2 ≤ S * (1/b) := mul_le_mul_of_nonneg_left hDb hS0.le
      refine (div_le_div_of_nonneg_right this hγ.le).trans_eq ?_
      ring
    rw [hC, hK, mul_div_assoc (4/γ)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (add_le_add h4 le_rfl).trans_eq ?_
    ring
  refine mul_le_mul hCL (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by linarith)
  have h5 : u^2 * b / (2 * K) ≤ u^2 / (2 * C) := by
    have h6 : 2 * C ≤ 2 * K / b := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hCK (by norm_num)
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left (sq_nonneg u)
      (by positivity) h6)
    rw [div_div_eq_mul_div]
  have e : -(1 / (2 * K)) * b * u^2 = -(u^2 * b / (2 * K)) := by ring
  rw [e, neg_div]
  exact neg_le_neg h5

end SigmaModel.ConditionalConvexity
