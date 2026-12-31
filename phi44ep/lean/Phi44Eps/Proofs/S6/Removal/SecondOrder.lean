module

public import Phi44Eps.Proofs.S6.Removal.SignMean
import Phi44Eps.Proofs.S5.FieldCovariance.Covariance
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The cumulant in (e.bubble.rr) is not positive (paper, lines 1393–1396)

Paper: "The cumulant is the second derivative at `t = 0` of the covariance of `σ(v)` and `σ(w)` in the field `t(1-a)`. By (ii) of Lemma 5.5 this covariance is largest at
`t = 0`, whatever the signs of `1-a` are." With `X = ∑ f(v)σ(v)` the result is `cov(X², σ(x)σ(y)) ≤ 2 E[Xσ(x)] E[Xσ(y)]` (`covariance_sq_le`). Instead of differentiating
twice, the inequality of Lemma 5.5(ii) is divided by `t²`, and `t → 0`.
-/

public section

open Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace Phi44Eps.Proofs.SetRemoval

open Signs

variable {V : Type} [Fintype V] [DecidableEq V] {J : Matrix V V ℝ}

/-- `⟨f,σ⟩`. -/
@[expose] noncomputable def signSum (f : V → ℝ) (s : V → ℤˣ) : ℝ := ∑ v, f v * signField 1 s v

omit [DecidableEq V] in
private theorem signWeight_field (J : Matrix V V ℝ) (f : V → ℝ) (t : ℝ) (s : V → ℤˣ) :
    signWeight 1 J (t • f) s = signWeight 1 J 0 s * Real.exp (t * signSum f s) := by
  rw [signWeight, signWeight, ← Real.exp_add, ferroExponent, ferroExponent, signSum, mul_sum]
  simp [mul_assoc]

private theorem ferroExpect_field (J : Matrix V V ℝ) (f : V → ℝ) (t : ℝ) (F : (V → ℝ) → ℝ) :
    ferroExpect ⊤ 1 J (t • f) F =
      signMean J (fun s => F (signField 1 s) * Real.exp (t * signSum f s)) / signMean J fun s => Real.exp (t * signSum f s) := by
  have hZ := (sum_signWeight_pos 1 J 0).ne'
  rw [ferroExpect_top, signMean, signMean, div_div_div_cancel_right₀ hZ]
  simp only [signWeight_field]
  congr 1
  exact sum_congr rfl fun s _ => by ring

omit [DecidableEq V] in
private theorem fieldCov_field (J : Matrix V V ℝ) (h : V → ℝ) (x y : V) : fieldCov (ferroLaw ⊤ 1 J h) x y =
    ferroExpect ⊤ 1 J h (fun φ => φ x * φ y) - ferroExpect ⊤ 1 J h (fun φ => φ x) * ferroExpect ⊤ 1 J h fun φ => φ y := by
  have := isProbabilityMeasure_ferroLaw_top 1 J h
  have hm (z : V) : MemLp (fun φ : V → ℝ => φ z) 2 (ferroLaw ⊤ 1 J h) :=
    (memLp_two_iff_integrable_sq (measurable_pi_apply z).aestronglyMeasurable).2 (integrable_ferroLaw_top 1 J h _)
  rw [fieldCov, covariance_eq_sub (hm x) (hm y)]
  rfl

omit [DecidableEq V] in
private theorem signWeight_neg (J : Matrix V V ℝ) (s : V → ℤˣ) : signWeight 1 J 0 (-s) = signWeight 1 J 0 s := by
  simp [signWeight, ferroExponent, signField]

private theorem signMean_neg (J : Matrix V V ℝ) (F : (V → ℤˣ) → ℝ) : signMean J (fun s => F (-s)) = signMean J F := by
  rw [signMean, signMean]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun s => ?_
  rw [Equiv.neg_apply, signWeight_neg]

private theorem signMean_symm {F F' : (V → ℤˣ) → ℝ} (h : ∀ s, F s + F (-s) = 2 * F' s) : signMean J F = signMean J F' := by
  have h1 : signMean J (fun s => F s + F (-s)) = 2 * signMean J F' := by simp only [h, signMean_const_mul]
  rw [signMean_add, signMean_neg] at h1
  linarith

omit [DecidableEq V] in
private theorem signSum_neg (f : V → ℝ) (s : V → ℤˣ) : signSum f (-s) = -signSum f s := by
  simp [signSum, signField]

omit [Fintype V] [DecidableEq V] in
private theorem signField_neg (s : V → ℤˣ) (v : V) : signField 1 (-s) v = -signField 1 s v := by
  simp [signField]

/-- Lemma 5.5(ii) in the field `t f`, with hyperbolic functions. -/
private theorem dominated (hJ : IsFerromagnetic J) (f : V → ℝ) (x y : V) (t : ℝ) :
    signMean J (fun s => Real.cosh (t * signSum f s)) * (signMean J (fun s => signField 1 s x * signField 1 s y * (Real.cosh (t * signSum f s) - 1)) -
        signTwoPoint J x y * signMean J fun s => Real.cosh (t * signSum f s) - 1) ≤
      signMean J (fun s => signField 1 s x * Real.sinh (t * signSum f s)) * signMean J fun s => signField 1 s y * Real.sinh (t * signSum f s) := by
  have h := ((arbitraryFieldCovariance V ⊤ 1 J (t • f) ⟨ENNReal.zero_lt_top, fun _ => one_pos⟩ hJ).2.2 x y).2
  rw [fieldCov_field, ferroExpect_field, ferroExpect_field, ferroExpect_field] at h
  have e₀ : signMean J (fun s => Real.exp (t * signSum f s)) = signMean J fun s => Real.cosh (t * signSum f s) := signMean_symm fun s => by
    rw [signSum_neg, mul_neg, Real.cosh_eq]
    ring
  have e₁ (z : V) : signMean J (fun s => signField 1 s z * Real.exp (t * signSum f s)) = signMean J fun s => signField 1 s z * Real.sinh (t * signSum f s) :=
    signMean_symm fun s => by
      rw [signSum_neg, mul_neg, Real.sinh_eq, signField_neg]
      ring
  have e₂ : signMean J (fun s => signField 1 s x * signField 1 s y * Real.exp (t * signSum f s)) =
      signMean J fun s => signField 1 s x * signField 1 s y * Real.cosh (t * signSum f s) := signMean_symm fun s => by
    rw [signSum_neg, mul_neg, Real.cosh_eq, signField_neg, signField_neg]
    ring
  rw [e₀, e₁, e₁, e₂] at h
  have hZ : 0 < signMean J fun s => Real.cosh (t * signSum f s) := by
    refine lt_of_lt_of_le one_pos ?_
    have h1 := signMean_nonneg J fun s => sub_nonneg.2 (Real.one_le_cosh (t * signSum f s))
    rw [signMean_sub, signMean_one] at h1
    linarith
  change _ ≤ signTwoPoint J x y at h
  have e₃ : signMean J (fun s => signField 1 s x * signField 1 s y * (Real.cosh (t * signSum f s) - 1)) =
      signMean J (fun s => signField 1 s x * signField 1 s y * Real.cosh (t * signSum f s)) - signTwoPoint J x y := by
    rw [signTwoPoint_eq_mean, ← signMean_sub]
    exact congrArg _ (funext fun s => by ring)
  rw [e₃, signMean_sub, signMean_one]
  set Z := signMean J fun s => Real.cosh (t * signSum f s)
  set A := signMean J fun s => signField 1 s x * signField 1 s y * Real.cosh (t * signSum f s)
  set B := signMean J fun s => signField 1 s x * Real.sinh (t * signSum f s)
  set C := signMean J fun s => signField 1 s y * Real.sinh (t * signSum f s)
  have h2 : A / Z - B / Z * (C / Z) = (A * Z - B * C) / Z ^ 2 := by field_simp
  rw [h2, div_le_iff₀ (by positivity)] at h
  linarith

private theorem tendsto_signMean {F : ℝ → (V → ℤˣ) → ℝ} {F₀ : (V → ℤˣ) → ℝ} {l : Filter ℝ} (h : ∀ s, Tendsto (fun t => F t s) l (𝓝 (F₀ s))) :
    Tendsto (fun t => signMean J (F t)) l (𝓝 (signMean J F₀)) :=
  (tendsto_finsetSum _ fun s _ => (h s).const_mul _).div_const _

private theorem tendsto_sinh (z : ℝ) : Tendsto (fun t : ℝ => t⁻¹ * Real.sinh (t * z)) (𝓝[≠] 0) (𝓝 z) := by
  have h : HasDerivAt (fun t : ℝ => Real.sinh (t * z)) z 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const z).sinh
  have := h.tendsto_slope_zero
  simpa using this

private theorem tendsto_cosh (z : ℝ) : Tendsto (fun t : ℝ => (t ^ 2)⁻¹ * (Real.cosh (t * z) - 1)) (𝓝[≠] 0) (𝓝 (z ^ 2 / 2)) := by
  have h := ((tendsto_sinh (z / 2)).pow 2).const_mul 2
  have e : 2 * (z / 2) ^ 2 = z ^ 2 / 2 := by ring
  rw [e] at h
  refine h.congr fun t => ?_
  have h1 := Real.cosh_two_mul (t * (z / 2))
  have h2 := Real.cosh_sq (t * (z / 2))
  have h3 : 2 * (t * (z / 2)) = t * z := by ring
  rw [h3, h2] at h1
  rw [h1, mul_pow, inv_pow]
  ring

/-- `cov(X², σ(x)σ(y)) ≤ 2 E[Xσ(x)] E[Xσ(y)]` for `X = ⟨f,σ⟩` with coefficients of any sign. -/
theorem covariance_sq_le (hJ : IsFerromagnetic J) (f : V → ℝ) (x y : V) :
    signMean J (fun s => signSum f s ^ 2 * (signField 1 s x * signField 1 s y)) - signMean J (fun s => signSum f s ^ 2) * signTwoPoint J x y ≤
      2 * (signMean J (fun s => signSum f s * signField 1 s x) * signMean J fun s => signSum f s * signField 1 s y) := by
  have hZ : Tendsto (fun t => signMean J fun s => Real.cosh (t * signSum f s)) (𝓝[≠] 0) (𝓝 1) := by
    rw [← signMean_one J]
    refine tendsto_signMean fun s => ?_
    have hc : Continuous fun t : ℝ => Real.cosh (t * signSum f s) := by fun_prop
    have := hc.tendsto 0
    rw [zero_mul, Real.cosh_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hA : Tendsto (fun t : ℝ => (t ^ 2)⁻¹ * signMean J fun s => signField 1 s x * signField 1 s y * (Real.cosh (t * signSum f s) - 1)) (𝓝[≠] 0)
      (𝓝 (signMean J fun s => signField 1 s x * signField 1 s y * (signSum f s ^ 2 / 2))) := by
    simp only [← signMean_const_mul]
    refine tendsto_signMean fun s => ?_
    exact ((tendsto_cosh (signSum f s)).const_mul (signField 1 s x * signField 1 s y)).congr fun t => mul_left_comm _ _ _
  have hE : Tendsto (fun t : ℝ => (t ^ 2)⁻¹ * signMean J fun s => Real.cosh (t * signSum f s) - 1) (𝓝[≠] 0) (𝓝 (signMean J fun s => signSum f s ^ 2 / 2)) := by
    simp only [← signMean_const_mul]
    exact tendsto_signMean fun s => tendsto_cosh (signSum f s)
  have hB (z : V) : Tendsto (fun t : ℝ => t⁻¹ * signMean J fun s => signField 1 s z * Real.sinh (t * signSum f s)) (𝓝[≠] 0)
      (𝓝 (signMean J fun s => signField 1 s z * signSum f s)) := by
    simp only [← signMean_const_mul]
    refine tendsto_signMean fun s => ?_
    exact ((tendsto_sinh (signSum f s)).const_mul (signField 1 s z)).congr fun t => mul_left_comm _ _ _
  have key := le_of_tendsto_of_tendsto' (hZ.mul (hA.sub (hE.const_mul (signTwoPoint J x y)))) ((hB x).mul (hB y)) fun t => by
    have h := mul_le_mul_of_nonneg_left (dominated hJ f x y t) (inv_nonneg.2 (sq_nonneg t))
    have e : (t ^ 2)⁻¹ = t⁻¹ * t⁻¹ := by rw [sq, mul_inv]
    refine (le_of_eq ?_).trans (h.trans (le_of_eq ?_))
    · ring
    · rw [e]
      ring
  have e₁ : signMean J (fun s => signField 1 s x * signField 1 s y * (signSum f s ^ 2 / 2)) =
      1 / 2 * signMean J fun s => signSum f s ^ 2 * (signField 1 s x * signField 1 s y) := by
    rw [← signMean_const_mul]
    exact congrArg _ (funext fun s => by ring)
  have e₂ : signMean J (fun s => signSum f s ^ 2 / 2) = 1 / 2 * signMean J fun s => signSum f s ^ 2 := by
    rw [← signMean_const_mul]
    exact congrArg _ (funext fun s => by ring)
  simp only [e₁, e₂, mul_comm (signField 1 _ _) (signSum f _)] at key
  linarith

end Phi44Eps.Proofs.SetRemoval
