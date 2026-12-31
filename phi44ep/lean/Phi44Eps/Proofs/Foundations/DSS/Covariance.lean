module

public import Phi44Eps.Statements.Foundations.FndA.DingSongSun
import Phi44Eps.Proofs.Foundations.DSS.Means
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The inequality of Ding, Song and Sun for the covariances

Lemma 5.5(ii) of `paper/phi44eps.tex` (line 918) for signs. The field `h = s 1_y` is put into the theorem for the means. The derivative at `s = 0` of the mean at `x` is
the covariance, and the difference of the two sides is nonnegative for `s ≥ 0` and vanishes at `s = 0`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

open DSS Signs

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The weighted sum of the product of two signs. -/
private noncomputable def signP (J : Matrix X X ℝ) (g : X → ℝ) (x y : X) : ℝ := ∑ s, signWeight 1 J g s * (signField 1 s x * signField 1 s y)

private noncomputable def signCov (J : Matrix X X ℝ) (g : X → ℝ) (x y : X) : ℝ := signP J g x y / signZ J g - signMean J g x * signMean J g y

private theorem pairMoment_ferroLaw_top (J : Matrix X X ℝ) (g : X → ℝ) (x y : X) :
    pairMoment (ferroLaw ⊤ 1 J g) x y = signP J g x y / signZ J g := ferroExpect_top 1 J g fun φ => φ x * φ y

private theorem fieldCov_ferroLaw_top (J : Matrix X X ℝ) (g : X → ℝ) (x y : X) : fieldCov (ferroLaw ⊤ 1 J g) x y = signCov J g x y := by
  have := isProbabilityMeasure_ferroLaw_top 1 J g
  have h2 (z : X) : MemLp (fun φ : X → ℝ => φ z) 2 (ferroLaw ⊤ 1 J g) :=
    (memLp_two_iff_integrable_sq (measurable_pi_apply z).aestronglyMeasurable).mpr (integrable_ferroLaw_top 1 J g _)
  rw [fieldCov, covariance_eq_sub (h2 x) (h2 y), signCov, ← pairMoment_ferroLaw_top, ← fieldMean_ferroLaw_top, ← fieldMean_ferroLaw_top]
  rfl

private theorem signWeight_single (J : Matrix X X ℝ) (g : X → ℝ) (y : X) (t : ℝ) (s : X → ℤˣ) :
    signWeight 1 J (g + t • Pi.single y 1) s = signWeight 1 J g s * Real.exp (t * signField 1 s y) := by
  rw [signWeight_add]
  simp [Pi.single_apply]

/-- The derivative of the mean at `x` in the field at `y` is the covariance. -/
private theorem hasDerivAt_signMean (J : Matrix X X ℝ) (g : X → ℝ) (x y : X) :
    HasDerivAt (fun t : ℝ => signMean J (g + t • Pi.single y 1) x) (signCov J g x y) 0 := by
  have he (s : X → ℤˣ) : HasDerivAt (fun t : ℝ => signWeight 1 J (g + t • Pi.single y 1) s) (signWeight 1 J g s * signField 1 s y) 0 := by
    simp only [signWeight_single]
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (signField 1 s y)).exp).const_mul (signWeight 1 J g s)
  have hZ : HasDerivAt (fun t : ℝ => signZ J (g + t • Pi.single y 1)) (signN J g y) 0 := HasDerivAt.fun_sum fun s _ => he s
  have hN : HasDerivAt (fun t : ℝ => signN J (g + t • Pi.single y 1) x) (signP J g x y) 0 := by
    have h : HasDerivAt (fun t : ℝ => signN J (g + t • Pi.single y 1) x) (∑ s, signWeight 1 J g s * signField 1 s y * signField 1 s x) 0 :=
      HasDerivAt.fun_sum fun s _ => (he s).mul_const _
    convert h using 1
    exact Finset.sum_congr rfl fun s _ => by ring
  have hpos := signZ_pos J g
  have h := hN.fun_div hZ (signZ_pos J _).ne'
  simp only [zero_smul, add_zero] at h
  have hc : signCov J g x y = (signP J g x y * signZ J g - signN J g x * signN J g y) / signZ J g ^ 2 := by
    rw [signCov, signMean, signMean]
    field_simp
  rw [hc]
  exact h

/-- A function that is nonnegative on `[0,∞)` and vanishes at `0` has a nonnegative derivative there. -/
private theorem deriv_nonneg_of_nonneg {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) (h₀ : f 0 = 0) (h : ∀ t, 0 < t → 0 ≤ f t) : 0 ≤ f' := by
  have ht := hf.tendsto_slope.mono_left (nhdsWithin_mono (0 : ℝ) fun t (ht : t ∈ Set.Ioi (0 : ℝ)) => ne_of_gt ht)
  refine ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun t ht => ?_)
  rw [slope_def_field, h₀, sub_zero, sub_zero]
  exact div_nonneg (h t ht) (le_of_lt ht)

private theorem signCov_le {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) (g : X → ℝ) (x y : X) : signCov J g x y ≤ signCov J 0 x y := by
  have hneg : HasDerivAt (fun t : ℝ => signMean J (g + (-t) • Pi.single y 1) x) (-signCov J g x y) 0 := by
    have h : HasDerivAt (fun t : ℝ => signMean J (g + t • Pi.single y 1) x) (signCov J g x y) (-0) := by
      rw [neg_zero]; exact hasDerivAt_signMean J g x y
    have h' := h.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    rw [neg_one_smul] at h'
    exact h'
  have hd := ((hasDerivAt_signMean J 0 x y).const_mul 2).fun_sub ((hasDerivAt_signMean J g x y).fun_sub hneg)
  have := deriv_nonneg_of_nonneg hd (by simp [signMean_zero]) fun t ht => by
    have key := signMean_sub_le hJ g (h := t • Pi.single y 1) (fun z => by
      rw [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> simp [ht.le]) x
    rw [zero_add, neg_smul, ← sub_eq_add_neg]
    linarith only [key]
  linarith only [this]

private theorem signCov_nonneg {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) (g : X → ℝ) (x y : X) : 0 ≤ signCov J g x y := by
  have hZ := signZ_pos J g
  rw [signCov, signMean, signMean, div_mul_div_comm, sub_nonneg, div_le_div_iff₀ (mul_pos hZ hZ) hZ]
  have := mul_le_mul_of_nonneg_right (sign_sum_mul_le hJ g x y) hZ.le
  unfold signP
  linarith only [this]

/-- **The corollary of Ding, Song and Sun** for signs (Lemma 5.5(ii), line 918): no covariance is negative or larger than in the field zero. -/
public theorem dingSongSunCovariance : Phi44Eps.DingSongSun.partCovariance.Stmt := by
  classical
  intro X _ J g hJ x y
  rw [fieldCov_ferroLaw_top, pairMoment_ferroLaw_top]
  refine ⟨signCov_nonneg hJ g x y, (signCov_le hJ g x y).trans_eq ?_⟩
  rw [signCov, signMean_zero, zero_mul, sub_zero]

end Phi44Eps.Proofs
