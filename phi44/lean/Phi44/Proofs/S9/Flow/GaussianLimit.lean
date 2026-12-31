module

public import Phi44.Defs.P1.LatticeOps
public import Phi44.Defs.S7.ReferenceLaw
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S7.ReferenceAlias
public import Phi44.Proofs.S9.Flow.PeriodicScore
import Phi44.Proofs.S9.Flow.GaussianMoments
import Phi44.Proofs.S9.Flow.GaussianWeighted
import Phi44.Proofs.S9.Flow.CovarianceEntries
import Phi44.Proofs.S9.Flow.WeightedTight
import Phi44.Proofs.S7.RefZ4Limit.Geometry
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.FunProp

/-!
# Weighted reference laws at simultaneously varying stiffness and mass

The covariance entry limit and the variance bound of Proposition 7.1
give weighted weak convergence and uniform eighth moments at fixed
level (paper lines 2934 and 2952).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Phi44.Proofs

/-- The exponentially weighted lattice coordinates are summable. -/
public theorem criticalFlow_exponentialWeight_summable {a : ℝ} (ha : 0 < a) :
    Summable (fun i => |Real.exp (-a * siteNorm i)|) := by
  simpa only [abs_of_pos (Real.exp_pos _), sub_zero] using refZ4_exp_summable ha 0

private theorem refLaw_probability {b m N : ℕ} [NeZero b] [NeZero N] (ν t : ℝ) :
    IsProbabilityMeasure (refLaw b m N ν t) := by
  unfold refLaw
  infer_instance

variable [MeasurableSpace (lp (fun _ : Site => ℝ) 1)] [BorelSpace (lp (fun _ : Site => ℝ) 1)]

omit [BorelSpace (lp (fun _ : Site => ℝ) 1)] in
private theorem norm_moment {μ : Measure (lp (fun _ : Site => ℝ) 1)} (p : ℕ) (hp : p ≠ 0) {M : ℝ}
    (hM : eLpNorm (id : (lp (fun _ : Site => ℝ) 1) → (lp (fun _ : Site => ℝ) 1)) p μ ≤ ENNReal.ofReal M) :
    Integrable (fun x : (lp (fun _ : Site => ℝ) 1) => ‖x‖ ^ p) μ ∧ (∫ x : (lp (fun _ : Site => ℝ) 1), ‖x‖ ^ p ∂μ) ≤ (max M 0) ^ p := by
  have hh : MemLp (id : (lp (fun _ : Site => ℝ) 1) → (lp (fun _ : Site => ℝ) 1)) p μ := hM.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hh.integrable_norm_pow hp, ?_⟩
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hM
  rw [toReal_eLpNorm, ENNReal.toReal_ofReal', lpNorm_eq_integral_norm_rpow_toReal
    (by exact_mod_cast hp) (by simp) hh.aestronglyMeasurable] at h
  simp only [ENNReal.toReal_natCast, id_eq, Real.rpow_natCast] at h
  have h' := Real.rpow_le_rpow (Real.rpow_nonneg (integral_nonneg (fun _ => by positivity)) _) h
    (Nat.cast_nonneg p)
  rw [← Real.rpow_mul (integral_nonneg (fun _ => by positivity)),
    inv_mul_cancel₀ (by exact_mod_cast hp), Real.rpow_one, Real.rpow_natCast] at h'
  exact h'

/-- The actual periodized reference laws have a weighted weak limit
along every converging sequence of trial stiffnesses, with an eighth
moment bound uniform over volume. -/
public theorem criticalFlow_referenceLaw_limit {b : ℕ} [NeZero b]
    (hb : 3 ≤ b) (ho : Odd b) (hRef : GaussianReference.Stmt) (hAlias : GaussianReference.alias.Stmt)
    (m : ℕ) {N : ℕ → ℕ} [∀ n, NeZero (N n)] (hN : Tendsto N atTop atTop) (hEven : ∀ n, Even (N n))
    {ν t : ℕ → ℝ} {ν₀ : ℝ} (hν : ∀ n, ν n ∈ Icc (1 / 2 : ℝ) 2)
    (ht : ∀ n, t n ∈ Ioc (0 : ℝ) 1) (hνlim : Tendsto ν atTop (𝓝 ν₀))
    (htlim : Tendsto t atTop (𝓝 0)) (hMass : ∀ n, 1 ≤ t n * (N n : ℝ) ^ 2)
    (hZero : Tendsto (fun n => ((N n : ℝ) ^ 4 * t n)⁻¹) atTop (𝓝 0))
    {a : ℝ} (ha : 0 < a) :
    let w (z : Site) := Real.exp (-a * siteNorm z)
    ∃ (μ : ℕ → ProbabilityMeasure (lp (fun _ : Site => ℝ) 1)) (ξ : ProbabilityMeasure (lp (fun _ : Site => ℝ) 1)) (B : ℝ),
      Tendsto μ atTop (𝓝 ξ) ∧
      (∀ n, (μ n : Measure (lp (fun _ : Site => ℝ) 1)) = (refLaw b m (N n) (ν n) (t n)).map
        (criticalFlow_periodicField w (criticalFlow_exponentialWeight_summable ha))) ∧
      ∀ n, Integrable (fun x : (lp (fun _ : Site => ℝ) 1) => ‖x‖ ^ 8) (μ n) ∧
        (∫ x : (lp (fun _ : Site => ℝ) 1), ‖x‖ ^ 8 ∂(μ n : Measure (lp (fun _ : Site => ℝ) 1))) ≤ B := by
  intro w
  obtain ⟨_, _, C, hC, hR⟩ := hRef
  have hR' (n : ℕ) := (hR b hb ho).1 (N n) (hEven n) m (ν n) (hν n) (t n) (ht n)
  have hc n := (hR' n).1.posSemidef
  have hVar (n : ℕ) (j : TorusSite (N n)) : refCov b m (N n) (ν n) (t n) j j ≤ C := by
    have hh := (hR' n).2.2.2.2.2.2.2.1 (hMass n) j j
    have hd : 1 ≤ (1 + torusDist j j) ^ 2 := by
      have hh : 0 ≤ torusDist j j := Real.sqrt_nonneg _
      nlinarith
    exact (le_abs_self _).trans (hh.trans (div_le_self hC.le hd))
  let μ (n : ℕ) : ProbabilityMeasure (lp (fun _ : Site => ℝ) 1) :=
    ⟨(refLaw b m (N n) (ν n) (t n)).map (criticalFlow_periodicField w (criticalFlow_exponentialWeight_summable ha)), by
      let := refLaw_probability (b := b) (m := m) (N := N n) (ν n) (t n)
      infer_instance⟩
  obtain ⟨T, hT₀, hT⟩ := criticalFlow_referenceCoordinateMoments m hc hVar (criticalFlow_exponentialWeight_summable ha)
    (p := 1) (by simp)
  have hLp (n : ℕ) (i : Site) : MemLp (fun x : (lp (fun _ : Site => ℝ) 1) => x i) 1 (μ n) :=
    (hT n i).trans_lt ENNReal.ofReal_lt_top
  have hInt (n : ℕ) (i : Site) : Integrable (fun x : (lp (fun _ : Site => ℝ) 1) => |x i|) (μ n) := ((hLp n i).integrable le_rfl).abs
  have hMean (n : ℕ) (i : Site) : (∫ x : (lp (fun _ : Site => ℝ) 1), |x i| ∂(μ n : Measure (lp (fun _ : Site => ℝ) 1))) ≤ w i * T := by
    have hbound := hT n i
    change eLpNorm (fun x : (lp (fun _ : Site => ℝ) 1) => x i) 1 (μ n) ≤ ENNReal.ofReal (|w i| * T) at hbound
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    have hwi : 0 ≤ w i := (Real.exp_pos _).le
    rw [toReal_eLpNorm, lpNorm_one_eq_integral_norm (hLp n i).aestronglyMeasurable,
      ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) hT₀), abs_of_nonneg hwi] at hh
    simpa only [Real.norm_eq_abs] using hh
  let v (i : Site) := Real.exp (-(a / 2) * siteNorm i)
  have hv : Summable v := by
    simpa only [sub_zero] using refZ4_exp_summable (show 0 < a / 2 by positivity) 0
  have hTight : IsTightMeasureSet (range fun n => (μ n : Measure (lp (fun _ : Site => ℝ) 1))) := by
    apply criticalFlow_weightedTight μ hv (fun _ => Real.exp_pos _) _ (fun i => mul_nonneg
      (Real.exp_pos (-a * siteNorm i)).le hT₀) hInt hMean
    convert hv.mul_right T using 1
    funext i
    dsimp only [v, w]
    rw [mul_comm _ T, mul_div_assoc, ← Real.exp_sub, mul_comm T]
    congr 2
    ring
  obtain ⟨ξ, hξ⟩ := criticalFlow_gaussianWeighted_limit m hc (criticalFlow_exponentialWeight_summable ha) μ (fun _ => rfl) hTight
    (criticalFlow_covarianceEntries_limit hb ho m hAlias hN hEven hν ht hνlim htlim hZero)
  obtain ⟨M, hM⟩ := criticalFlow_referenceWeightedMoments m hc hVar (criticalFlow_exponentialWeight_summable ha)
    (p := 8) (by norm_num) (by norm_num)
  exact ⟨μ, ξ, (max M 0) ^ 8, hξ, fun _ => rfl, fun n =>
    norm_moment 8 (by decide) (hM n)⟩

end Phi44.Proofs
