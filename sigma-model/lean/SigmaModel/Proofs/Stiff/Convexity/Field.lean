module

public import SigmaModel.Proofs.Stiff.Convexity.Law
public import SigmaModel.Proofs.Stiff.Convexity.Minimiser
public import SigmaModel.Proofs.Euclid.Gibbs.Minimum

/-!
# The regular potential at one field

p.cpt.inverse, P2:L2521–2551: strong convexity of the regular potential, its minimiser with
the cubic bound, and the facts about a law once the potential is convex.
-/

public section

namespace SigmaModel.ConditionalConvexity

open Finset MeasureTheory Set SigmaModel.Compact SigmaModel.Stiff
open scoped ENNReal

variable {g : Grid} {d : ℕ}

/-- The hypotheses which both potentials use. -/
structure Small (S : Setup g d) (cP B a rate r CT cstar : ℝ) : Prop where
  legal : g.Legal
  precision : S.D.Precision cP B a
  jets : S.JetBounds CT rate
  cP_pos : 0 < cP
  B_pos : 0 < B
  r_pos : 0 < r
  r_le : r ≤ rate
  CT_pos : 0 < CT
  cstar_pos : 0 < cstar
  cstar_r : cstar ≤ r/8
  cstar_a : cstar ≤ a
  cstar_cP : cstar ≤ cP/4
  mom : CT * S.D.tests.τ^2 * momentConst g.L r ≤ 1/2
  row : CT * S.D.tests.τ^2 * (((g.L : ℝ)+1)^2 * DriftHighPrediction.latticeExpSum r) ≤
    cP / (g.L : ℝ)^2 / 4

variable {S : Setup g d} {cP B a rate r CT cstar : ℝ}

theorem Small.L_pos (h : Small S cP B a rate r CT cstar) : (0 : ℝ) < g.L := by
  have := h.legal.2.1
  exact_mod_cast (by omega : 0 < g.L)

theorem Small.gamma_pos (h : Small S cP B a rate r CT cstar) :
    0 < cstar / (g.L : ℝ)^2 := div_pos h.cstar_pos (pow_pos h.L_pos 2)

/-- The block-exponential weight decreases when the rate grows. -/
theorem exp_rate_mono {r s : ℝ} (hs : r ≤ s) (x y : g.X) :
    Real.exp (-s * siteDist (g.index x) (g.index y)) ≤
      Real.exp (-r * siteDist (g.index x) (g.index y)) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hs) (Nat.cast_nonneg _))

theorem Small.rest_block (h : Small S cP B a rate r CT cstar) (z : EuclidCoords g.X d)
    (x y : g.X) (v w : Amb d) :
    |fderiv ℝ (fderiv ℝ S.rest) z (insL x v) (insL y w)| ≤
      CT * S.D.tests.τ^2 * Real.exp (-r * siteDist (g.index x) (g.index y)) * ‖v‖ * ‖w‖ := by
  have hεT : 0 ≤ CT * S.D.tests.τ^2 := mul_nonneg h.CT_pos.le (sq_nonneg _)
  refine (S.rest_hess_bound h.CT_pos.le (h.r_pos.le.trans h.r_le) h.jets z x y v w).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_rate_mono h.r_le x y) hεT) (norm_nonneg v)) (norm_nonneg w)

/-- The regular potential is convex with the Hessian envelope. -/
theorem Small.regular (h : Small S cP B a rate r CT cstar) :
    EuclidPotential (S.D.W S.V S.E) (cstar / (g.L : ℝ)^2) ∧
      ConditionalRange cstar (B+1) (S.D.W S.V S.E) ∧
      (letI := CompactMinimumTools.siteMetric g.fine
       EuclidRange (S.D.W S.V S.E)
        (envelope (g.A S.D.φ S.D.incoming.K) r (CT * S.D.tests.τ^2) 0) (cstar / g.L) (B+1)) := by
  obtain ⟨hAs, hco, hmomA, _, _, _⟩ := h.precision
  have hεT : 0 ≤ CT * S.D.tests.τ^2 := mul_nonneg h.CT_pos.le (sq_nonneg _)
  have hrow : CT * S.D.tests.τ^2 *
      (((g.L : ℝ)+1)^2 * DriftHighPrediction.latticeExpSum r) ≤ cP / (g.L : ℝ)^2 / 2 := by
    have h0 : (0 : ℝ) ≤ cP / (g.L : ℝ)^2 := div_nonneg h.cP_pos.le (sq_nonneg _)
    exact h.row.trans (by linarith)
  refine S.potential_facts h.legal hAs (r := r) (ε := CT * S.D.tests.τ^2) (κ := 0)
    h.r_pos hεT le_rfl h.cstar_pos h.cstar_r h.cstar_a h.cstar_cP h.B_pos.le hco hmomA
    (h.mom.trans (by norm_num)) hrow (S.D.W S.V S.E) S.W_jets
    (fun z => fderiv ℝ (fderiv ℝ S.rest) z) (fun _ => 0) (fun z u w => ?_)
    h.rest_block (fun z x y v w => ?_) (fun z u => ?_)
  · rw [S.fderiv2_W hAs, _root_.zero_apply, _root_.zero_apply, add_zero, add_comm]
  · simp
  · simp

/-- The minimiser of the regular potential is unique and cubically small. -/
theorem Small.minimiser (h : Small S cP B a rate r CT cstar) {S1 : ℝ}
    (hsum : letI := CompactMinimumTools.siteMetric g.fine
      ∀ y : g.X, ∑ x : g.X, Real.exp (-euclidRate (cstar / (g.L : ℝ)^2)
        (cstar / g.L) (B+1) * dist x y) ≤ S1) :
    ∃ zstar : EuclidCoords g.X d, (∀ z, S.D.W S.V S.E zstar ≤ S.D.W S.V S.E z) ∧
      (∀ z, S.D.W S.V S.E z ≤ S.D.W S.V S.E zstar → z = zstar) ∧
      (∀ x, ‖siteL x zstar‖ ≤ 2 / (cstar / (g.L : ℝ)^2) * S1 * CT * S.D.tests.τ^3) ∧
      fderiv ℝ (S.D.W S.V S.E) zstar = 0 := by
  let := CompactMinimumTools.siteMetric g.fine
  set τ := S.D.tests.τ with hτdef
  have hτ : 0 < τ := S.tau_pos
  set γ := cstar / (g.L : ℝ)^2 with hγdef
  have hγ : 0 < γ := h.gamma_pos
  have hAs := h.precision.1
  obtain ⟨hWpot, _, hWer⟩ := h.regular
  obtain ⟨zstar, hmin, huniq, _, hdisp⟩ :=
    EuclidMinimum.proof d γ (cstar / g.L) (B+1) (S.D.W S.V S.E) _ hWpot hWer
  refine ⟨zstar, hmin, huniq, fun x => ?_,
    IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall hmin)⟩
  have h1 := hdisp 0 x
  rw [sub_zero] at h1
  change ‖euclidSite zstar x‖ ≤ _
  have hg0 : ∀ y, ‖euclidSite (euclidGrad (S.D.W S.V S.E) 0) y‖ ≤ CT * τ^3 := by
    intro y
    refine norm_grad_le _ _ _ (mul_nonneg h.CT_pos.le (pow_nonneg hτ.le 3))
      fun u => (le_abs_self _).trans ?_
    rw [S.fderiv_W hAs, map_zero, add_zero]
    exact S.rest_grad_bound h.CT_pos.le (h.r_pos.le.trans h.r_le) h.jets 0 y u
  have hsx : ∑ y, Real.exp (-euclidRate γ (cstar / g.L) (B+1) * dist x y) ≤ S1 := by
    refine le_of_eq_of_le (sum_congr rfl fun y _ => ?_) (hsum x)
    rw [dist_comm]
  refine h1.trans ?_
  have h2 : ∀ y, euclidKernel γ (cstar / g.L) (B+1) x y *
      ‖euclidSite (euclidGrad (S.D.W S.V S.E) 0) y‖ ≤
      2 / γ * Real.exp (-euclidRate γ (cstar / g.L) (B+1) * dist x y) * (CT * τ^3) := by
    intro y
    exact mul_le_mul_of_nonneg_left (hg0 y)
      (mul_nonneg (div_nonneg two_pos.le hγ.le) (Real.exp_pos _).le)
  refine (sum_le_sum fun y _ => h2 y).trans ?_
  rw [← sum_mul, ← mul_sum]
  have h3 : 2 / γ * (∑ y, Real.exp (-euclidRate γ (cstar / g.L) (B+1) * dist x y)) *
      (CT * τ^3) ≤ 2 / γ * S1 * (CT * τ^3) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsx (div_nonneg two_pos.le hγ.le))
      (mul_nonneg h.CT_pos.le (pow_nonneg hτ.le 3))
  exact h3.trans_eq (by ring)

/-- Everything the statement asks of one potential, from convexity and a small gradient. -/
theorem Small.finish (h : Small S cP B a rate r CT cstar) {S1 CL b D₀ : ℝ} (hb : 0 < b)
    (hS1 : 1 ≤ S1) (hCL : 2 ≤ CL)
    (hsum : letI := CompactMinimumTools.siteMetric g.fine
      ∀ y : g.X, ∑ x : g.X, Real.exp (-euclidRate (cstar / (g.L : ℝ)^2)
        (cstar / g.L) (B+1) * dist x y) ≤ S1)
    (F : EuclidCoords g.X d → ℝ) (Bm : g.X → g.X → ℝ) (zstar : EuclidCoords g.X d)
    (h1 : EuclidPotential F (cstar / (g.L : ℝ)^2)) (h2 : ConditionalRange cstar (B+1) F)
    (h3 : letI := CompactMinimumTools.siteMetric g.fine
      EuclidRange F Bm (cstar / g.L) (B+1))
    (h4 : 0 ≤ D₀) (h5 : D₀^2 ≤ 1/b)
    (h6 : ∀ x, ‖euclidSite (euclidGrad F zstar) x‖ ≤ D₀) :
    EuclidPotential F (cstar / (g.L : ℝ)^2) ∧ ConditionalRange cstar (B+1) F ∧
      Integrable (fun z => Real.exp (-b * F z)) ∧ 0 < euclidPartition b F ∧
      IsProbabilityMeasure (euclidLaw b F) ∧
      ∀ x u, 0 ≤ u → euclidLaw b F {z | u < ‖euclidSite (z-zstar) x‖} ≤
        ENNReal.ofReal (CL * Real.exp (-(1 / (2 * (4/(cstar / (g.L : ℝ)^2) *
          (S1/(cstar / (g.L : ℝ)^2) + (d : ℝ) * S1 + 2)))) * b * u^2)) := by
  let := CompactMinimumTools.siteMetric g.fine
  have _ := h.gamma_pos
  exact ⟨h1, h2, law_facts F Bm hb h1 h3 zstar h4 h5 hS1 h6 hsum hCL⟩

end SigmaModel.ConditionalConvexity
