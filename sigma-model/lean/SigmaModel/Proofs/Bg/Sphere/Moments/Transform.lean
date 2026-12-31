module

public import SigmaModel.Proofs.Bg.Sphere.Moments.LinearPowers
public import SigmaModel.Proofs.Bg.Sphere.Moments.Signs
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # SphereAxisMoments and SphereFreeTransform (L6401–L6406, L6493–L6497) -/

public section

open Finset MeasureTheory

namespace SigmaModel.Bg

open SphereMomentProof

noncomputable section

theorem SphereAxisMoments.proof : SphereAxisMoments.Stmt := by
  intro n i k
  have hn : 0 < n := Nat.zero_le i.val |>.trans_lt i.isLt
  let z : Fin n → ℂ := Pi.single i 1
  have h := sphere_even_power hn z k
  have hs (q : Sph n) : (∑ j, z j * ((q : Amb n) j : ℂ)) = ((q : Amb n) i : ℂ) := by
    simp [z, Pi.single_apply, ite_mul]
  have hsq : (∑ j, (z j) ^ 2) = 1 := by
    simp [z, Pi.single_apply, ite_pow]
  simp_rw [hs, hsq, one_pow, mul_one, ← Complex.ofReal_pow, integral_complex_ofReal,
    ← Complex.ofReal_div] at h
  exact Complex.ofReal_injective h

private theorem oddFactor_factorial (k : ℕ) :
    ((2 : ℝ) ^ k * (k.factorial : ℝ)) * oddFactor k = ((2 * k).factorial : ℝ) := by
  induction k with
  | zero => simp [oddFactor]
  | succ k ih =>
    have ho : oddFactor (k + 1) = oddFactor k * (2 * (k : ℝ) + 1) := prod_range_succ _ _
    rw [ho, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k), Nat.factorial_succ k, pow_succ]
    push_cast
    rw [← ih]
    ring

private def source {n : ℕ} (z : Fin n → ℂ) (q : Sph n) : ℂ :=
  ∑ i, z i * ((q : Amb n) i : ℂ)

private def expTerm {n : ℕ} (z : Fin n → ℂ) (m : ℕ) (q : Sph n) : ℂ :=
  source z q ^ m / (m.factorial : ℂ)

private theorem continuous_source {n : ℕ} (z : Fin n → ℂ) : Continuous (source z) := by
  unfold source
  fun_prop

private theorem expTerm_bound {n : ℕ} (z : Fin n → ℂ) (m : ℕ) (q : Sph n) :
    ‖expTerm z m q‖ ≤ (∑ i, ‖z i‖) ^ m / (m.factorial : ℝ) := by
  have hq (i : Fin n) : ‖(q : Amb n) i‖ ≤ 1 :=
    (PiLp.norm_apply_le q.1 i).trans (by simp)
  have hs : ‖source z q‖ ≤ ∑ i, ‖z i‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [Complex.norm_mul, Complex.norm_real]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hq i) (norm_nonneg (z i))
  rw [expTerm, norm_div, norm_pow, Complex.norm_natCast]
  gcongr

private theorem integral_odd_expTerm {n : ℕ} (z : Fin n → ℂ) (k : ℕ) :
    (∫ q, expTerm z (2 * k + 1) q ∂sphUnif n) = 0 := by
  refine integral_eq_zero_of_rotation (LinearIsometryEquiv.neg ℝ) _ ?_
  intro q
  have hs : source z (rotSpin (LinearIsometryEquiv.neg ℝ) q) = -source z q := by
    change (∑ i, z i * ((-(q : Amb n) i : ℝ) : ℂ)) = _
    simp [source, Finset.sum_neg_distrib]
  have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
  rw [expTerm, hs, hodd.neg_pow, neg_div, expTerm]

private theorem integral_even_expTerm {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (k : ℕ) :
    (∫ q, expTerm z (2 * k) q ∂sphUnif n) =
      (∑ i, z i ^ 2) ^ k / ((2 : ℂ) ^ k * (k.factorial : ℂ) * (sphereMomentDenom n k : ℂ)) := by
  have hfac : ((2 : ℂ) ^ k * (k.factorial : ℂ)) * (oddFactor k : ℂ) =
      ((2 * k).factorial : ℂ) := by exact_mod_cast oddFactor_factorial k
  have ha : (oddFactor k : ℂ) ≠ 0 := by
    intro ha
    rw [ha, mul_zero] at hfac
    exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))) hfac.symm
  unfold expTerm
  rw [integral_div]
  unfold source
  rw [sphere_even_power hn, ← hfac, div_div]
  rw [show (sphereMomentDenom n k : ℂ) * (((2 : ℂ) ^ k * (k.factorial : ℂ)) * oddFactor k) =
    (oddFactor k : ℂ) * ((2 : ℂ) ^ k * (k.factorial : ℂ) * sphereMomentDenom n k) by ring]
  exact mul_div_mul_left _ _ ha

theorem SphereFreeTransform.proof : SphereFreeTransform.Stmt := by
  intro n hn z f c
  have : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  have : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hf : Continuous f := Complex.continuous_exp.comp (continuous_source z)
  have hi (m : ℕ) : Integrable (expTerm z m) (sphUnif n) :=
    (((continuous_source z).pow m).div_const _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hs : Summable (fun m => ∫ q, ‖expTerm z m q‖ ∂sphUnif n) := by
    refine (Real.summable_pow_div_factorial (∑ i, ‖z i‖)).of_nonneg_of_le
      (fun m => integral_nonneg fun _ => norm_nonneg _) (fun m => ?_)
    simpa using integral_mono (hi m).norm (integrable_const _) (expTerm_bound z m)
  have h := hasSum_integral_of_summable_integral_norm hi hs
  have hsum (q : Sph n) : (∑' m, expTerm z m q) = f q := by
    exact ((NormedSpace.expSeries_div_hasSum_exp (source z q)).tsum_eq).trans
      (congrFun Complex.exp_eq_exp_ℂ (source z q)).symm
  simp_rw [hsum] at h
  have he : (fun k => ∫ q, expTerm z (2 * k) q ∂sphUnif n) = c :=
    funext (integral_even_expTerm hn z)
  have hsEven : Summable (fun k => ∫ q, expTerm z (2 * k) q ∂sphUnif n) :=
    h.summable.comp_injective (i := fun k : ℕ => 2 * k) (by intro a b hab; dsimp at hab; omega)
  have hsOdd : Summable (fun k => ∫ q, expTerm z (2 * k + 1) q ∂sphUnif n) :=
    h.summable.comp_injective (i := fun k : ℕ => 2 * k + 1)
      (by intro a b hab; dsimp at hab; omega)
  have ht := tsum_even_add_odd (f := fun m => ∫ q, expTerm z m q ∂sphUnif n) hsEven hsOdd
  rw [he] at hsEven ht
  simp_rw [integral_odd_expTerm, tsum_zero, add_zero, h.tsum_eq] at ht
  exact ⟨hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f), hsEven, ht.symm⟩

end

end SigmaModel.Bg
