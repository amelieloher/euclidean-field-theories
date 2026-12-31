module

public import SigmaModel.Proofs.Drift.FiniteDeterminant.NormalizerPhase
public import SigmaModel.Proofs.Drift.FiniteDeterminant.GraphIntegral
public import SigmaModel.Statements.Drift.FiniteParts2

/-!
# One-spin normalizer for DriftFiniteDeterminant

L2195–2199 and L2243: the dimension of the tangent space gives the
coefficient of log t. The cap integral yields the two regular coefficients.
-/

public section

open MeasureTheory Filter Asymptotics
open scoped Topology

namespace SigmaModel.DriftFiniteDet

open DriftTorus

private theorem tangent_dim {n : ℕ} (e : Sph n) :
    Module.finrank ℝ (Bg.SpinTangent e) = n - 1 := by
  have he : (e : Amb n) ≠ 0 := by
    intro h
    have hn : ‖(e : Amb n)‖ = 1 := by simp
    simp [h] at hn
  have ht := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (e : Amb n))
  rw [finrank_span_singleton he, finrank_euclideanSpace_fin] at ht
  change 1 + Module.finrank ℝ (Bg.SpinTangent e) = n at ht
  omega

private theorem localGraph_scaled {n : ℕ} (e : Sph n) {t : ℝ} (ht : 0 < t)
    (u : Bg.SpinTangent e) :
    localGraph e t (√t • u) =
      spinCutoff t u * Real.exp (scaledExponent spinPhase t u) := by
  have hN : ‖√t • u‖ ^ 2 = t * ‖u‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ht.le]
  unfold localGraph spinCutoff
  rw [hN]
  split_ifs with hr
  · rw [one_mul, spinPhase_value u t (hr.trans (by norm_num)), Real.exp_sub]
    let x := t * ‖u‖ ^ 2
    let r := Real.sqrt (1-x)
    have hx : 0 < 1-x := by linarith [show x ≤ 1/16 from hr]
    have hp : 0 < r := Real.sqrt_pos_of_pos hx
    have hrs : r ^ 2 = 1-x := Real.sq_sqrt hx.le
    have he : (1-r) / t = ‖u‖^2 / (1+r) := by
      apply (div_eq_div_iff ht.ne' (by positivity : 1+r ≠ 0)).mpr
      nlinarith only [hrs]
    have hlog : Real.exp (Real.log (1-x) / 2) = r := by
      rw [← Real.log_sqrt hx.le]
      exact Real.exp_log hp
    change r⁻¹ * Real.exp (-(1-r)/t) =
      Real.exp (-‖u‖^2/(1+r)) / Real.exp (Real.log (1-x)/2)
    have he' : -(1-r)/t = -‖u‖^2/(1+r) := by simp only [neg_div, he]
    rw [hlog, he']
    exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
  · simp

private theorem cap_scaled {n : ℕ} (hn : 0 < n) (e : Sph n) {t : ℝ} (ht : 0 < t) :
    capMass e t = t ^ ((↑(n-1) : ℝ)/2) *
      (graphMass (n := n) * ∫ u : Bg.SpinTangent e,
        spinCutoff t u * Real.exp (scaledExponent spinPhase t u)) := by
  rw [cap_graph e hn]
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (Bg.SpinTangent e))
    (localGraph e t) (√t) (hR := Real.sqrt_nonneg _)
  rw [tangent_dim, smul_eq_mul] at h
  have hscale : √t ^ (n-1) = t ^ ((↑(n-1) : ℝ)/2) := by
    rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
    congr 1
    ring
  rw [hscale] at h
  have hpow := Real.rpow_pos_of_pos ht ((↑(n-1) : ℝ)/2)
  have he := congrArg (fun z : ℝ => t ^ ((↑(n-1) : ℝ)/2) * z) h
  rw [← mul_assoc, mul_inv_cancel₀ hpow.ne', one_mul] at he
  rw [← he, mul_left_comm]
  congr 2
  exact integral_congr_ae (Eventually.of_forall (localGraph_scaled e ht))

private theorem spin_log_expansion {n : ℕ} (hn : 0 < n) (e : Sph n) :
    ∃ c a b, DriftExpansion (fun t => Real.log (spinMass e t)) ((↑(n-1) : ℝ)/2) c a b := by
  let f (t : ℝ) := ∫ u : Bg.SpinTangent e, spinCutoff t u *
    Real.exp (scaledExponent spinPhase t u)
  obtain ⟨z,a,b,hz,h⟩ := spin_integral_expansion (volume : Measure (Bg.SpinTangent e))
  have hω := graphMass_pos (n := n) hn
  have h' : (fun t => graphMass (n := n) * f t -
      (graphMass (n := n)*z + t*(graphMass (n := n)*a) +
        t^2*(graphMass (n := n)*b))) =O[𝓝[>] 0] (fun t => t^3) := by
    refine (h.const_mul_left (graphMass (n := n))).congr_left fun t => ?_
    dsimp only [f]
    ring
  have hδ : 0 < 1 - Real.sqrt (15/16 : ℝ) := by
    have hq := Real.sq_sqrt (by norm_num : 0 ≤ (15/16 : ℝ))
    nlinarith [Real.sqrt_nonneg (15/16 : ℝ)]
  apply log_of_scaled_integral (mul_pos hω hz) hδ h' (K := 1)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [one_mul, ← cap_scaled hn e (show 0 < t from ht)]
  exact cap_tail e hn t ht

private theorem pole_norm (d : ℕ) : ‖driftChart (0 : Amb d)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [driftChart, Fin.sum_univ_succ]

theorem normalizer_expansion (d : ℕ) :
    ∃ c z₁ z₂, DriftExpansion (fun t => Real.log (driftFiniteNormalizer d t))
      ((d : ℝ) / 2) c z₁ z₂ := by
  let e : Sph (d+1) := ⟨driftChart (0 : Amb d), by
    rw [Metric.mem_sphere, dist_zero_right, pole_norm]⟩
  obtain ⟨c,a,b,h⟩ := spin_log_expansion (Nat.succ_pos d) e
  refine ⟨c,a,b,?_⟩
  have he (t : ℝ) : driftFiniteNormalizer d t = spinMass e t := by
    unfold driftFiniteNormalizer spinMass
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    change Real.exp (-t⁻¹ * ‖(q : Amb (d+1)) - (e : Amb (d+1))‖ ^ 2 / 2) =
      Real.exp (-(1 - inner ℝ (e : Amb (d+1)) (q : Amb (d+1))) / t)
    congr 1
    rw [norm_sub_sq_real, show ‖(q : Amb (d+1))‖ = 1 by simp,
      show ‖(e : Amb (d+1))‖ = 1 by simp, real_inner_comm]
    ring
  simp only [he]
  simpa only [Nat.succ_sub_one] using h

end SigmaModel.DriftFiniteDet
