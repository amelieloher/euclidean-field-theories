module

public import Phi44.Statements.S7b.CumulantBounds
import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Moments for Step 3 of Proposition 7.11

The single-factor application of (e.split) supplies exponential moments
at every finite exponent. This supplies the hypotheses of multilinearity
before any integral is estimated or expanded.
-/

open Filter Finset MeasureTheory
open scoped ENNReal NNReal

namespace Phi44.Proofs

variable {M : ℕ} [NeZero M]

/-- Exponentials of a single coordinate are local functions. -/
public theorem cumulant_exponential_local_moments (a : ℝ) (u : TorusSite M) :
    IsLocalFunction 1 (max 1 |a|) u (1 + |a|) (fun φ => Real.exp (a * φ u)) := by
  classical
  let L : TorusField M →L[ℝ] ℝ := a • ContinuousLinearMap.proj u
  have hd (φ : TorusField M) :
      HasFDerivAt (fun ψ => Real.exp (a * ψ u)) (Real.exp (a * φ u) • L) φ := by
    have h := (L.hasFDerivAt (x := φ)).exp
    simpa only [L, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul] using h
  refine ⟨fun φ => (hd φ).differentiableAt, fun φ => ?_⟩
  have hs : (∑ v, Real.exp (1 * torusDist v u) *
      |fderiv ℝ (fun ψ => Real.exp (a * ψ u)) φ (Pi.single v 1)|) =
      Real.exp (a * φ u) * |a| := by
    rw [sum_eq_single u]
    · rw [(hd φ).fderiv]
      simp only [L, smul_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul,
        mul_one, coercive_dist_self, Real.exp_zero, one_mul, abs_mul,
        abs_of_nonneg (Real.exp_nonneg _)]
    · intro v _ hv
      rw [(hd φ).fderiv]
      simp only [L, smul_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_of_ne hv.symm,
        smul_eq_mul, mul_zero, abs_zero]
    · simp only [mem_univ, not_true_eq_false, IsEmpty.forall_iff]
  have hP : Real.exp (a * φ u) ≤ localGrowth 1 (max 1 |a|) u φ := by
    have h := single_le_sum (f := fun z => Real.exp (-1 * torusDist u z + (max 1 |a| + 1) * |φ z|))
      (fun z _ => Real.exp_nonneg _) (mem_univ u)
    simp only [coercive_dist_self, mul_zero, zero_add] at h
    refine (Real.exp_le_exp.mpr ?_).trans h
    calc
      _ ≤ |a * φ u| := le_abs_self _
      _ = |a| * |φ u| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [le_max_right (1 : ℝ) |a|]) (abs_nonneg _)
  rw [hs, abs_of_nonneg (Real.exp_nonneg _), show
    Real.exp (a * φ u) + Real.exp (a * φ u) * |a| =
      (1 + |a|) * Real.exp (a * φ u) by ring]
  exact mul_le_mul_of_nonneg_left hP (by positivity)

/-- The single-factor case of the split estimate gives all site exponential moments. -/
public theorem cumulant_exponential_integrable {μ : Measure (TorusField M)}
    (h : ∀ a (u : TorusSite M),
      HasJointMoments μ (fun _ : Fin 1 => fun φ => Real.exp (a * φ u)))
    (a : ℝ) (u : TorusSite M) : Integrable (fun φ => Real.exp (a * |φ u|)) μ := by
  have hp (a : ℝ) : Integrable (fun φ => Real.exp (a * φ u)) μ := by
    have ht := h a u {0}
    simpa only [prod_singleton] using ht
  apply ((hp a).add (hp (-a))).mono' ((show Continuous (fun φ : TorusField M => Real.exp (a * |φ u|)) by fun_prop).aestronglyMeasurable)
  refine Eventually.of_forall fun φ => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  change _ ≤ Real.exp (a * φ u) + Real.exp (-a * φ u)
  rcases le_total 0 (φ u) with hφ | hφ
  · rw [abs_of_nonneg hφ]
    exact le_add_of_nonneg_right (Real.exp_nonneg _)
  · rw [abs_of_nonpos hφ, mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_nonneg _)

/-- All positive finite moments of a local function follow from the site exponential moments. -/
public theorem cumulant_local_memLp {μ : Measure (TorusField M)}
    (h : ∀ a (u : TorusSite M), Integrable (fun φ => Real.exp (a * |φ u|)) μ)
    {q N s : ℝ} {u : TorusSite M} {f : TorusField M → ℝ}
    (hf : IsLocalFunction q N u s f) (p : ℝ≥0) : MemLp f p μ := by
  have hsite (v : TorusSite M) : MemLp (fun φ => Real.exp ((N + 1) * |φ v|)) p μ := by
    have ha : AEStronglyMeasurable (fun φ : TorusField M => Real.exp ((N + 1) * |φ v|)) μ :=
      (show Continuous (fun φ : TorusField M => Real.exp ((N + 1) * |φ v|)) by fun_prop).aestronglyMeasurable
    by_cases hp : p = 0
    · simpa only [hp, ENNReal.coe_zero, memLp_zero_iff_aestronglyMeasurable] using ha
    have h0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp
    apply (memLp_norm_rpow_iff (p := (p : ℝ≥0∞)) ha h0 ENNReal.coe_ne_top).mp
    rw [ENNReal.div_self h0 ENNReal.coe_ne_top, memLp_one_iff_integrable]
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), ENNReal.coe_toReal, ← Real.exp_mul]
    convert h ((N + 1) * p) v using 2
    ring_nf
  have hb : MemLp (fun φ => s * localGrowth q N u φ) p μ := by
    have hs (v : TorusSite M) :
        MemLp (fun φ => Real.exp (-q * torusDist u v) *
          Real.exp ((N + 1) * |φ v|)) p μ := (hsite v).const_mul _
    have hsum := memLp_finsetSum (s := (univ : Finset (TorusSite M))) (fun v _ => hs v)
    have hh := hsum.const_mul s
    simpa only [localGrowth, Real.exp_add] using hh
  refine hb.mono' hf.1.continuous.aestronglyMeasurable (Eventually.of_forall fun φ => ?_)
  rw [Real.norm_eq_abs]
  exact (le_add_of_nonneg_right (sum_nonneg fun _ _ =>
    mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))).trans (hf.2 φ)

end Phi44.Proofs
