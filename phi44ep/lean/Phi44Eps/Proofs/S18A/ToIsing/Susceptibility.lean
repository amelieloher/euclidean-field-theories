module

public import Phi44Eps.Defs.S15.Good
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.HeatBath.Law
import Phi44Eps.Proofs.Foundations.MeanSource.Derivative
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.S15.Correlation.Kernel
import Phi44Eps.Proofs.S5.FieldCovariance.Covariance
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S9.Tangent.Response
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The coupling and the susceptibility of a good torus, for the Ising model

Paper `paper/phi44eps.tex`, line 9437 ("`b ≤ χ_{s₀} ≤ 2/θ`") for the proof of Lemma A.3. The bound `χ_{s₀} ≤ 2/θ` of the paper uses the critical theory. Here both numbers are bounded by the conditions of
Definition 15.2 alone.
* `b = E[φ(0)²]` is a term of the sum in (iii) at `ℓ = 1`, so `b ≤ C` (`ising_coupling_le`).
* The mean `m(t)` of `φ(0)` with the constant source `t` is between `±√b`. So `m'(t) = ∑ₓ cov_t(φ(x),φ(0)) ≤ 2√b` for some `t ∈ (0,1)`, and (ii) compares this sum with `χ_{s₀}` (`ising_chi_le`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.ToIsing

open HeatBath

/-- The bound for `χ_s`. -/
@[expose] noncomputable def chiBound (K : GoodTorusConstants) (s : ℝ) : ℝ := 2 * √K.C + K.Ck 0 * |s| ^ 2 * (1 + |s| ^ 3) ^ 8

theorem chiBound_nonneg (K : GoodTorusConstants) (s : ℝ) : 0 ≤ chiBound K s := by
  have := K.Ck_pos 0
  unfold chiBound
  positivity

variable {K : GoodTorusConstants} {Rstar ε lam R : ℝ} {N : ℕ} [NeZero N]

/-- The two-point function without cutoff is nonnegative. -/
private theorem twoPoint_torusLaw_nonneg (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hlam : lam < 0) (x : TorusSite N) : 0 ≤ twoPoint (torusLaw N ε ⊤ lam 0 0) x := by
  have hg : IsFerroParam ⊤ (-lam) := ⟨ENNReal.zero_lt_top, fun _ => neg_pos.2 hlam⟩
  have h := (arbitraryFieldCovariance (TorusSite N) ⊤ (-lam) (torusMatrix N ε lam 0) 0 hg (Correlation.isFerromagnetic_torusMatrix hε lam)).2.2 0 x
  exact h.1.trans h.2

/-- `b ≤ C`, from the infrared bound at the distance one. -/
theorem ising_coupling_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hlam : lam < 0) (h : IsGoodUpTo K Rstar ε ⊤ lam N R) : -lam ≤ K.C := by
  have hb : 0 < -lam := neg_pos.2 hlam
  have h1 : twoPoint (torusLaw N ε ⊤ lam 0 0) 0 = -lam := by
    rw [twoPoint, torusLaw, integral_law]
    have e (σ : TorusSite N → Bool) : spinField (-lam) σ 0 * spinField (-lam) σ 0 = -lam := by
      rw [← abs_mul_abs_self, spinField_apply, abs_spinValue, Real.mul_self_sqrt hb.le]
    simp only [e, ← Finset.sum_mul, sum_gibbs, one_mul]
  have h2 := h.infrared 1 le_rfl
  rw [Real.one_rpow, mul_one] at h2
  refine h1.symm.le.trans (le_trans ?_ h2)
  exact Finset.single_le_sum (f := fun x => twoPoint (torusLaw N ε ⊤ lam 0 0) x) (fun x _ => twoPoint_torusLaw_nonneg hε hlam x)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [FiniteSet.torusNorm_zero]; exact zero_le_one⟩)

/-- The sum of the covariances is at most `2√b` at some constant source in `[0,1]`. -/
private theorem exists_source (J : Matrix (TorusSite N) (TorusSite N) ℝ) (hJ : J.IsSymm) {b : ℝ} (hb : 0 < b) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∑ y, fieldCov (ferroLaw ⊤ b J (t • 1)) 0 y ≤ 2 * √b := by
  obtain ⟨hG, hG'⟩ := meanSourceDerivative (TorusSite N) ⊤ b J ⟨ENNReal.zero_lt_top, fun _ => hb⟩ hJ (fun φ => φ 0) (continuous_apply 0)
    ⟨1, 1, fun φ => by rw [pow_one, one_mul]; exact (norm_le_pi_norm φ 0).trans (le_add_of_nonneg_left zero_le_one)⟩
  set G : (TorusSite N → ℝ) → ℝ := fun h => ∫ φ, φ 0 ∂ferroLaw ⊤ b J h with hGdef
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => G (t • 1)) (∑ y, fieldCov (ferroLaw ⊤ b J (t • 1)) 0 y) t := by
    have h1 : HasDerivAt (fun t : ℝ => t • (1 : TorusSite N → ℝ)) (1 : TorusSite N → ℝ) t := by simpa using (hasDerivAt_id t).smul_const (1 : TorusSite N → ℝ)
    have h2 := ((hG.differentiable one_ne_zero (t • 1)).hasFDerivAt).comp_hasDerivAt t h1
    refine h2.congr_deriv ?_
    have h3 : fderiv ℝ G (t • 1) 1 = ∑ y, fderiv ℝ G (t • 1) (Pi.single y 1) := by
      rw [← map_sum]
      exact congrArg _ (Finset.univ_sum_single (1 : TorusSite N → ℝ)).symm
    rw [h3]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [fieldCov, covariance_comm]
    exact (hG' (t • 1)).2 y
  have hbd (h : TorusSite N → ℝ) : |G h| ≤ √b := by
    rw [hGdef]
    simp only [integral_law]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    have e (σ : TorusSite N → Bool) : |gibbs b J h σ * spinField b σ 0| = gibbs b J h σ * √b := by
      rw [abs_mul, abs_of_pos (gibbs_pos b J h σ), spinField_apply, abs_spinValue]
    simp only [e, ← Finset.sum_mul, sum_gibbs, one_mul]
  obtain ⟨t, ht, e⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => G (t • 1)) (fun t => ∑ y, fieldCov (ferroLaw ⊤ b J (t • 1)) 0 y) zero_lt_one
    (fun t _ => (hd t).continuousAt.continuousWithinAt) fun t _ => hd t
  refine ⟨t, ht, ?_⟩
  rw [e, sub_zero, div_one]
  have h1 := abs_le.1 (hbd ((1 : ℝ) • 1))
  have h0 := abs_le.1 (hbd ((0 : ℝ) • 1))
  linarith [h1.2, h0.1]

/-- **The susceptibility at a length of a good torus** is at most a number that depends on the length and on the constants of Definition 15.2. -/
theorem ising_chi_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hlam : lam < 0) (h : IsGoodUpTo K Rstar ε ⊤ lam N R) {s : ℝ} (hs1 : 1 ≤ s) (hs : s ∈ Set.Icc Rstar R)
    (hg : runningCoupling ε ⊤ (criticalMass ε ⊤) s ≤ 1) : ∑ x, twoPoint (torusCutLaw N ε ⊤ lam s 0) x ≤ chiBound K s := by
  have hs0 : 0 < s := one_pos.trans_le hs1
  have hb : 0 < -lam := neg_pos.2 hlam
  have hp : IsFerroParam ⊤ (-lam) := ⟨ENNReal.zero_lt_top, fun _ => hb⟩
  obtain ⟨t, ht, h1⟩ := exists_source (torusMatrix N ε lam (torusCutKernel N ε s)) (ObsEnergy.isFerromagnetic_torusMatrix_cut hε lam hs0).1 hb
  have h2 := h.source_first s hs (t • 1) 0 0
  simp only [pow_zero, one_mul] at h2
  have hα : alphaExp ε ∈ Set.Icc (1 : ℝ) 2 := by
    unfold alphaExp
    constructor <;> linarith [hε.1, hε.2]
  have ha0 : 0 ≤ torusSourceAmplitude N ε s 0 (t • 1) := amplitudeFrom_nonneg hs0 fun _ => norm_nonneg _
  have ha : torusSourceAmplitude N ε s 0 (t • 1) ≤ s ^ 3 := by
    refine ciSup_le fun z => ?_
    have h3 : s ^ ((3 + alphaExp ε) / 2) ≤ s ^ 3 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hs1 (by push_cast; linarith [hα.2])
    have h4 : |(t • (1 : TorusField N)) z| ≤ 1 := by
      simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, abs_of_pos ht.1]
      exact ht.2.le
    have h5 : 1 ≤ 1 + torusNorm (z - 0) / s := le_add_of_nonneg_right (div_nonneg (FiniteSet.torusNorm_nonneg _) hs0.le)
    refine (div_le_self (mul_nonneg (by positivity) (abs_nonneg _)) h5).trans ?_
    exact (mul_le_of_le_one_right (by positivity) h4).trans h3
  have h6 : K.Ck 0 * runningCoupling ε ⊤ (criticalMass ε ⊤) s * s ^ alphaExp ε * (1 + torusSourceAmplitude N ε s 0 (t • 1)) ^ 8 ≤ K.Ck 0 * |s| ^ 2 * (1 + |s| ^ 3) ^ 8 := by
    have hC := (K.Ck_pos 0).le
    rw [abs_of_pos hs0]
    have h7 : s ^ alphaExp ε ≤ s ^ 2 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hs1 (by exact_mod_cast hα.2)
    have h8 : K.Ck 0 * runningCoupling ε ⊤ (criticalMass ε ⊤) s * s ^ alphaExp ε ≤ K.Ck 0 * s ^ 2 := by
      have h9 := mul_le_mul_of_nonneg_left hg hC
      rw [mul_one] at h9
      exact (mul_le_mul_of_nonneg_right h9 (by positivity)).trans (mul_le_mul_of_nonneg_left h7 hC)
    exact mul_le_mul h8 (pow_le_pow_left₀ (by positivity) (by linarith) 8) (by positivity) (by positivity)
  have h10 : ∑ x, twoPoint (torusCutLaw N ε ⊤ lam s 0) x - ∑ y, fieldCov (torusCutLaw N ε ⊤ lam s (t • 1)) 0 y ≤
      ∑ y, |fieldCov (torusCutLaw N ε ⊤ lam s 0) 0 y - fieldCov (torusCutLaw N ε ⊤ lam s (t • 1)) 0 y| := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun y _ => le_trans (le_of_eq ?_) (le_abs_self _)
    rw [SourceTangent.fieldCov_zero_eq_pairMoment hp, twoPoint_eq_pairMoment]
  have h11 : √(-lam) ≤ √K.C := Real.sqrt_le_sqrt (ising_coupling_le hε hlam h)
  have h12 : ∑ y, fieldCov (torusCutLaw N ε ⊤ lam s (t • 1)) 0 y ≤ 2 * √(-lam) := h1
  rw [chiBound]
  linarith

end Phi44Eps.Proofs.ToIsing
