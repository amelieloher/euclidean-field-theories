module

public import SigmaModel.Proofs.Euclid.Covariance.Closed.EuclidPoincare
public import SigmaModel.Proofs.Euclid.Gibbs.Normalize
import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Jets

/-!
# Coordinate moments of an even strongly convex potential
General lemmas used for `ScaledLaw` (P2:L2714–2716). If `W` is `γ`-convex and even, the
coordinates of the law with density `exp (-W)` have moments bounded in terms of `γ` and the
exponent only, uniformly in the dimension. The odd moments vanish and the even ones obey the
recursion given by the Poincaré inequality. No range condition on the Hessian is needed.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.ScaledLaw

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

theorem coordPow_jets {W : EuclidCoords ι d → ℝ} {γ : ℝ} (hW : EuclidPotential W γ)
    (i : EuclidCoord ι d) (k : ℕ) :
    Bg.HasPolynomialJets (fun y : EuclidCoords ι d => y i ^ k) := by
  have hA := Bg.HasPolynomialJetsAlgebra.proof (ι := EuclidCoord ι d) W W hW.2.1 hW.2.1
  induction k with
  | zero =>
    have h := hA.2.2.1 1
    simpa only [pow_zero] using h
  | succ k ih =>
    have h := (Bg.HasPolynomialJetsAlgebra.proof (ι := EuclidCoord ι d) _ _ ih
      (hA.2.2.2.1 i)).2.1
    have he : (fun y : EuclidCoords ι d => y i ^ (k+1)) =
        (fun y : EuclidCoords ι d => y i ^ k) * (fun y : EuclidCoords ι d => y i) :=
      funext fun y => pow_succ (y i) k
    rw [he]
    exact h

private theorem grad_coordPow (i c : EuclidCoord ι d) (k : ℕ) (y : EuclidCoords ι d) :
    euclidGrad (fun z : EuclidCoords ι d => z i ^ k) y c =
      if c = i then (k : ℝ) * y i ^ (k-1) else 0 := by
  have h : HasFDerivAt (fun z : EuclidCoords ι d => z i ^ k)
      ((k * y i ^ (k-1) : ℝ) • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : EuclidCoord ι d => ℝ) i) y :=
    (hasDerivAt_pow k (y i)).comp_hasFDerivAt y (hasFDerivAt_apply i y)
  change fderiv ℝ (fun z : EuclidCoords ι d => z i ^ k) y (Pi.single c 1) = _
  rw [h.fderiv]
  by_cases hc : c = i
  · subst hc
    simp
  · simp [hc, Ne.symm hc]

omit [DecidableEq ι] in
/-- A function which changes sign under `y ↦ -y` has mean zero in the law of an even
potential. No integrability is needed. -/
theorem integral_odd_eq_zero {W f : EuclidCoords ι d → ℝ} {b : ℝ}
    (hW : ∀ y, W (-y) = W y) (hf : ∀ y, f (-y) = -f y) (hm : Continuous W) :
    ∫ y, f y ∂(euclidLaw b W) = 0 := by
  have hρ : Measurable (fun z => ENNReal.ofReal (Real.exp (-b * W z))) :=
    (Real.continuous_exp.comp (continuous_const.mul hm)).measurable.ennreal_ofReal
  unfold euclidLaw
  rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul hρ
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have h : ∫ z, (ENNReal.ofReal (Real.exp (-b * W z))).toReal • f z = 0 := by
    have h1 := integral_neg_eq_self
      (fun z => (ENNReal.ofReal (Real.exp (-b * W z))).toReal • f z) volume
    simp only [hW, hf, smul_neg, integral_neg] at h1
    exact self_eq_neg.mp h1.symm
  rw [h, smul_zero]

/-- The even moments of a coordinate, bounded in terms of the convexity constant only. -/
theorem even_moment_bound (γ : ℝ) (hγ : 0 < γ) (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ)
      (W : EuclidCoords ι d → ℝ), EuclidPotential W γ → (∀ y, W (-y) = W y) →
      ∀ i : EuclidCoord ι d, ∫ y, y i ^ (2*k) ∂(euclidLaw 1 W) ≤ A := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, zero_le_one, fun d W hW _ i => ?_⟩
    have := (EuclidNormalize.proof d γ 1 W one_pos hW).2.2.1
    simp
  obtain ⟨A₁, hA₁, h₁⟩ := ih (k/2) (Nat.div_lt_self hk one_lt_two)
  obtain ⟨A₂, hA₂, h₂⟩ := ih (k-1) (by omega)
  refine ⟨A₁^2 + γ⁻¹ * ((k:ℝ)^2 * A₂), by positivity, ?_⟩
  intro ι _ _ d W hW heven i
  have hP := EuclidPoincare.proof d γ 1 W (fun y => y i ^ k) one_pos hW (coordPow_jets hW i k)
  simp only [euclidCov, one_mul] at hP
  have h2 : (∫ y, y i ^ k * y i ^ k ∂(euclidLaw 1 W)) = ∫ y, y i ^ (2*k) ∂(euclidLaw 1 W) := by
    simp only [two_mul, pow_add]
  have hg : (∫ y, ∑ c, euclidGrad (fun z : EuclidCoords ι d => z i ^ k) y c ^ 2
      ∂(euclidLaw 1 W)) = (k:ℝ)^2 * ∫ y, y i ^ (2*(k-1)) ∂(euclidLaw 1 W) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [grad_coordPow, ite_pow, zero_pow two_ne_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, mul_pow, ← pow_mul, mul_comm (k-1) 2]
  have hmean : (∫ y, y i ^ k ∂(euclidLaw 1 W)) * (∫ y, y i ^ k ∂(euclidLaw 1 W)) ≤ A₁^2 := by
    rcases Nat.even_or_odd k with he | ho
    · have hk2 : 2 * (k/2) = k := Nat.two_mul_div_two_of_even he
      have hle := h₁ d W hW heven i
      rw [hk2] at hle
      have h0 : 0 ≤ ∫ y, y i ^ k ∂(euclidLaw 1 W) := integral_nonneg fun y => he.pow_nonneg _
      rw [sq]
      exact mul_le_mul hle hle h0 hA₁
    · rw [integral_odd_eq_zero heven (fun y => ?_) hW.2.1.1.continuous, mul_zero]
      · positivity
      · rw [Pi.neg_apply, ho.neg_pow]
  rw [h2, hg] at hP
  have h3 := mul_le_mul_of_nonneg_left (h₂ d W hW heven i) (sq_nonneg (k:ℝ))
  have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hγ.le)
  linarith

/-- Moments of every order of the coordinates of an even `γ`-convex potential, with a bound
which depends on `γ` and the exponent only. -/
theorem coordinate_lp_bound (γ : ℝ) (hγ : 0 < γ) (p : ℝ≥0) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ)
      (W : EuclidCoords ι d → ℝ), EuclidPotential W γ → (∀ y, W (-y) = W y) →
      ∀ i : EuclidCoord ι d, MemLp (fun y => y i) (p : ℝ≥0∞) (euclidLaw 1 W) ∧
        euclidLp (euclidLaw 1 W) p (fun y => y i) ≤ Λ := by
  obtain ⟨k, hk, hpk⟩ : ∃ k : ℕ, 0 < k ∧ p ≤ ((2*k : ℕ) : ℝ≥0) := by
    refine ⟨⌈p⌉₊ + 1, Nat.succ_pos _, (Nat.le_ceil p).trans ?_⟩
    exact_mod_cast (by omega : ⌈p⌉₊ ≤ 2 * (⌈p⌉₊ + 1))
  obtain ⟨A, hA, h⟩ := even_moment_bound γ hγ k
  refine ⟨A + 1, by linarith, ?_⟩
  intro ι _ _ d W hW heven i
  have hN := EuclidNormalize.proof d γ 1 W one_pos hW
  have hprob := hN.2.2.1
  have hjet : Bg.HasPolynomialJets (fun y : EuclidCoords ι d => y i) := by
    simpa only [pow_one] using coordPow_jets hW i 1
  have hmem (q : ℝ≥0) := hN.2.2.2 _ hjet q
  refine ⟨hmem p, ?_⟩
  set q : ℝ≥0 := ((2*k : ℕ) : ℝ≥0) with hq
  have hq0 : (q : ℝ≥0∞) ≠ 0 := by
    rw [hq]
    exact_mod_cast (by omega : 2*k ≠ 0)
  have hmono : eLpNorm (fun y : EuclidCoords ι d => y i) p (euclidLaw 1 W) ≤
      eLpNorm (fun y : EuclidCoords ι d => y i) q (euclidLaw 1 W) :=
    eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast hpk)
  have hint : (∫ y, ‖y i‖ ^ (q : ℝ≥0∞).toReal ∂(euclidLaw 1 W)) =
      ∫ y, y i ^ (2*k) ∂(euclidLaw 1 W) := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have hr : (q : ℝ≥0∞).toReal = ((2*k : ℕ) : ℝ) := by simp [hq]
    simp only [hr, Real.rpow_natCast, Real.norm_eq_abs, pow_mul, sq_abs]
  have h0 : 0 ≤ ∫ y, y i ^ (2*k) ∂(euclidLaw 1 W) :=
    integral_nonneg fun y => (even_two_mul k).pow_nonneg _
  have hinv : (q : ℝ≥0∞).toReal⁻¹ ≤ 1 := by
    have h1 : (1:ℝ) ≤ (q : ℝ≥0∞).toReal := by
      simp only [hq, ENNReal.coe_toReal, NNReal.coe_natCast]
      exact_mod_cast (by omega : 1 ≤ 2*k)
    exact inv_le_one_of_one_le₀ h1
  have hbound : (∫ y, y i ^ (2*k) ∂(euclidLaw 1 W)) ^ (q : ℝ≥0∞).toReal⁻¹ ≤ A + 1 := by
    refine (Real.rpow_le_rpow h0 ((h d W hW heven i).trans (by linarith : A ≤ A + 1))
      (by positivity)).trans ?_
    calc (A+1) ^ (q : ℝ≥0∞).toReal⁻¹ ≤ (A+1) ^ (1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hinv
      _ = A+1 := Real.rpow_one _
  unfold euclidLp
  refine ENNReal.toReal_le_of_le_ofReal (by linarith) (hmono.trans ?_)
  rw [(hmem q).eLpNorm_eq_integral_rpow_norm hq0 ENNReal.coe_ne_top, hint]
  exact ENNReal.ofReal_le_ofReal hbound

end SigmaModel.ScaledLaw
