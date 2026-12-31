module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Complex.Exponential

/-!
# `RegularJetEstimate`: the Laplace expansion to second order

P2:L2731–2735. For an integral over a probability measure of `exp (-X s)` with a sharp cut,
where `X s = s² E₂ + s⁴ E₄ + O(s⁵)` inside the cut and the cut is at distance of order `1/s`,
the expansion is `1 - s² ∫E₂ - s⁴ ∫(E₄ - E₂²/2) + o(s⁴)`. The measure needs a Gaussian
moment only.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace SigmaModel.RegularJetEstimate

/-- The remainder of the exponential series after the quadratic term, on the whole line. -/
theorem abs_exp_sub_quadratic_le (x : ℝ) :
    |Real.exp x - 1 - x - x^2/2| ≤ 2 * |x|^3 * Real.exp |x| := by
  have h0 : (1 : ℝ) ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
  rcases le_or_gt |x| 1 with h | h
  · have h1 := Real.exp_bound h (n := 3) (by norm_num)
    have h2 : ∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℝ) = 1 + x + x^2/2 := by
      simp [Finset.sum_range_succ]
    rw [h2] at h1
    rw [show Real.exp x - 1 - x - x^2/2 = Real.exp x - (1 + x + x^2/2) by ring]
    refine h1.trans ?_
    have h3 : (0 : ℝ) ≤ |x|^3 := pow_nonneg (abs_nonneg x) _
    have h4 : ((Nat.succ 3 : ℕ) : ℝ) / (((3 : ℕ).factorial : ℝ) * (3 : ℕ)) ≤ 2 := by
      norm_num [Nat.factorial]
    calc |x|^3 * (((Nat.succ 3 : ℕ) : ℝ) / (((3 : ℕ).factorial : ℝ) * (3 : ℕ)))
        ≤ |x|^3 * 2 := mul_le_mul_of_nonneg_left h4 h3
      _ = 2 * |x|^3 * 1 := by ring
      _ ≤ 2 * |x|^3 * Real.exp |x| := mul_le_mul_of_nonneg_left h0 (by positivity)
  · have h1 : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.mpr (le_abs_self x)
    have h2 : 1 + |x| + |x|^2/2 ≤ Real.exp |x| := Real.quadratic_le_exp_of_nonneg (abs_nonneg x)
    have h3 : |Real.exp x - 1 - x - x^2/2| ≤ Real.exp x + (1 + |x| + |x|^2/2) := by
      have h4 := Real.exp_nonneg x
      have h5 := le_abs_self x
      have h6 := neg_abs_le x
      have h7 : x^2 = |x|^2 := (sq_abs x).symm
      have h8 : (0 : ℝ) ≤ |x|^2 := sq_nonneg _
      rw [abs_le]
      constructor <;> linarith
    have h9 : (1 : ℝ) ≤ |x|^3 := one_le_pow₀ h.le
    refine h3.trans ?_
    calc Real.exp x + (1 + |x| + |x|^2/2) ≤ 2 * 1 * Real.exp |x| := by linarith
      _ ≤ 2 * |x|^3 * Real.exp |x| :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- Polynomials times a small Gaussian are integrable if a larger Gaussian is. -/
theorem integrable_poly_exp (μ : Measure E) [SecondCountableTopology E] {ε : ℝ} (hε : 0 < ε)
    (hint : Integrable (fun y => Real.exp (2*ε*‖y‖^2)) μ) (n : ℕ) :
    Integrable (fun y => (1+‖y‖)^n * Real.exp (ε*‖y‖^2)) μ := by
  refine (hint.const_mul (Real.exp (n + (n:ℝ)^2/(4*ε)))).mono'
    (by fun_prop : Continuous fun y : E => (1+‖y‖)^n * Real.exp (ε*‖y‖^2)).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  have h0 : (0 : ℝ) ≤ 1+‖y‖ := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg h0 _) (Real.exp_nonneg _))]
  have h1 : (1+‖y‖)^n ≤ Real.exp (n * ‖y‖) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ h0 (by rw [add_comm]; exact Real.add_one_le_exp _) n
  refine (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h2 : (n:ℝ) * ‖y‖ ≤ ε*‖y‖^2 + (n:ℝ)^2/(4*ε) := by
    have h3 : 0 ≤ ε * (‖y‖ - n/(2*ε))^2 := mul_nonneg hε.le (sq_nonneg _)
    have h4 : ε * (‖y‖ - n/(2*ε))^2 = ε*‖y‖^2 - n*‖y‖ + (n:ℝ)^2/(4*ε) := by
      field_simp
      ring
    linarith
  have h5 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- The remainder of the expansion inside the cut. -/
theorem abs_cut_remainder_le {X e2 e4 K s t ε ρ n : ℝ} (hK : 0 ≤ K) (hs : 0 < s) (hs1 : s ≤ 1)
    (ht : 1 ≤ t) (hρ1 : ρ ≤ 1) (hst : s * t ≤ ρ) (hsmall : 6*K*ρ^2 ≤ ε)
    (htn : t^2 ≤ 2*(1+n^2)) (h2 : |e2| ≤ K*t^4) (h4 : |e4| ≤ K*t^6)
    (hr : |X - s^2*e2 - s^4*e4| ≤ K*s^5*t^7) :
    |(Real.exp (-X) - 1 + s^2*e2 + s^4*(e4 - e2^2/2))/s^4| ≤
      s * ((54*K^3*Real.exp ε + K + 4*K^2) * (t^21 * Real.exp (ε*n^2))) := by
  set r := X - s^2*e2 - s^4*e4 with hrdef
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hst0 : 0 ≤ s * t := mul_nonneg hs.le ht0
  have hε : 0 ≤ ε := le_trans (mul_nonneg (mul_nonneg (by norm_num) hK) (sq_nonneg _)) hsmall
  have hs2 : s^4 ≤ s^2 := pow_le_pow_of_le_one hs.le hs1 (by norm_num)
  have hs5 : s^5 ≤ s^2 := pow_le_pow_of_le_one hs.le hs1 (by norm_num)
  have ht47 : t^4 ≤ t^7 := pow_le_pow_right₀ ht (by norm_num)
  have ht67 : t^6 ≤ t^7 := pow_le_pow_right₀ ht (by norm_num)
  have a2 : |s^2*e2| ≤ K * s^2 * t^4 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hs.le _)]
    exact (mul_le_mul_of_nonneg_left h2 (pow_nonneg hs.le _)).trans_eq (by ring)
  have a4 : |s^4*e4| ≤ K * s^4 * t^6 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hs.le _)]
    exact (mul_le_mul_of_nonneg_left h4 (pow_nonneg hs.le _)).trans_eq (by ring)
  have hX : X = s^2*e2 + s^4*e4 + r := by rw [hrdef]; ring
  have hXa : |X| ≤ K*s^2*t^4 + K*s^4*t^6 + K*s^5*t^7 := by
    rw [hX]
    exact (abs_add_three _ _ _).trans (add_le_add (add_le_add a2 a4) hr)
  have hX3 : |X| ≤ 3*K*s^2*t^7 := by
    have b1 : K*s^2*t^4 ≤ K*s^2*t^7 :=
      mul_le_mul_of_nonneg_left ht47 (mul_nonneg hK (pow_nonneg hs.le _))
    have b2 : K*s^4*t^6 ≤ K*s^2*t^7 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs2 hK) ht67 (pow_nonneg ht0 _)
        (mul_nonneg hK (pow_nonneg hs.le _))
    have b3 : K*s^5*t^7 ≤ K*s^2*t^7 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs5 hK) (pow_nonneg ht0 _)
    linarith
  have hXε : |X| ≤ ε + ε*n^2 := by
    have hρ0 : 0 ≤ ρ := hst0.trans hst
    have c (k : ℕ) (hk : 2 ≤ k) : (s*t)^k ≤ ρ^2 :=
      (pow_le_pow_left₀ hst0 hst k).trans (pow_le_pow_of_le_one hρ0 hρ1 hk)
    have e1 : K*s^2*t^4 = K * (s*t)^2 * t^2 := by ring
    have e2' : K*s^4*t^6 = K * (s*t)^4 * t^2 := by ring
    have e3 : K*s^5*t^7 = K * (s*t)^5 * t^2 := by ring
    have d (k : ℕ) (hk : 2 ≤ k) : K * (s*t)^k * t^2 ≤ K * ρ^2 * t^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (c k hk) hK) (sq_nonneg _)
    have f : |X| ≤ 3*(K*ρ^2)*t^2 := by
      refine hXa.trans ?_
      rw [e1, e2', e3]
      have := add_le_add (add_le_add (d 2 le_rfl) (d 4 (by norm_num))) (d 5 (by norm_num))
      linarith
    have g : 3*(K*ρ^2)*t^2 ≤ 3*(K*ρ^2)*(2*(1+n^2)) :=
      mul_le_mul_of_nonneg_left htn (by positivity)
    have h : (6*K*ρ^2)*(1+n^2) ≤ ε*(1+n^2) :=
      mul_le_mul_of_nonneg_right hsmall (by positivity)
    nlinarith
  have hE : |Real.exp (-X) - 1 + X - X^2/2| ≤
      54*K^3*Real.exp ε * (s^6 * t^21 * Real.exp (ε*n^2)) := by
    have h := abs_exp_sub_quadratic_le (-X)
    rw [abs_neg, neg_sq, sub_neg_eq_add] at h
    refine h.trans ?_
    have h5 : |X|^3 ≤ (3*K*s^2*t^7)^3 := pow_le_pow_left₀ (abs_nonneg _) hX3 3
    have h6 : Real.exp |X| ≤ Real.exp ε * Real.exp (ε*n^2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr hXε
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h5 zero_le_two) h6 (Real.exp_nonneg _)
      (by positivity)).trans_eq ?_
    ring
  have hQ : |X^2 - s^4*e2^2| ≤ 8*K^2*(s^6*t^14) := by
    have h1 : X^2 - s^4*e2^2 = (s^4*e4 + r) * (X + s^2*e2) := by rw [hX]; ring
    have h2' : |s^4*e4 + r| ≤ 2*K*s^4*t^7 := by
      refine (abs_add_le _ _).trans ((add_le_add a4 hr).trans ?_)
      have b1 : K*s^4*t^6 ≤ K*s^4*t^7 :=
        mul_le_mul_of_nonneg_left ht67 (mul_nonneg hK (pow_nonneg hs.le _))
      have b2 : K*s^5*t^7 ≤ K*s^4*t^7 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.le hs1 (by norm_num)) hK)
        (pow_nonneg ht0 _)
      linarith
    have h3 : |X + s^2*e2| ≤ 4*K*s^2*t^7 := by
      refine (abs_add_le _ _).trans ((add_le_add hX3 a2).trans ?_)
      have b1 : K*s^2*t^4 ≤ K*s^2*t^7 :=
        mul_le_mul_of_nonneg_left ht47 (mul_nonneg hK (pow_nonneg hs.le _))
      linarith
    rw [h1, abs_mul]
    refine (mul_le_mul h2' h3 (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  have hsum : |Real.exp (-X) - 1 + s^2*e2 + s^4*(e4 - e2^2/2)| ≤
      54*K^3*Real.exp ε * (s^6 * t^21 * Real.exp (ε*n^2)) + K*s^5*t^7 + 4*K^2*(s^6*t^14) := by
    have h1 : Real.exp (-X) - 1 + s^2*e2 + s^4*(e4 - e2^2/2) =
        (Real.exp (-X) - 1 + X - X^2/2) + (-r) + (X^2 - s^4*e2^2)/2 := by
      rw [hrdef]; ring
    rw [h1]
    refine (abs_add_three _ _ _).trans (add_le_add (add_le_add hE (by rwa [abs_neg])) ?_)
    rw [abs_div, abs_two]
    linarith
  have hs4 : 0 < s^4 := pow_pos hs 4
  rw [abs_div, abs_of_pos hs4, div_le_iff₀ hs4]
  refine hsum.trans ?_
  have hex : (1 : ℝ) ≤ Real.exp (ε*n^2) := Real.one_le_exp (mul_nonneg hε (sq_nonneg _))
  have hs65 : s^6 ≤ s^5 := pow_le_pow_of_le_one hs.le hs1 (by norm_num)
  have m1 : 54*K^3*Real.exp ε * (s^6 * t^21 * Real.exp (ε*n^2)) ≤
      54*K^3*Real.exp ε * (s^5 * t^21 * Real.exp (ε*n^2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hs65 (pow_nonneg ht0 _)) (Real.exp_nonneg _)) (by positivity)
  have m2 : K*s^5*t^7 ≤ K * (s^5 * t^21 * Real.exp (ε*n^2)) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_
      (le_mul_of_one_le_right (mul_nonneg (pow_nonneg hs.le _) (pow_nonneg ht0 _)) hex)) hK
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by norm_num)) (pow_nonneg hs.le _)
  have m3 : 4*K^2*(s^6*t^14) ≤ 4*K^2 * (s^5 * t^21 * Real.exp (ε*n^2)) := by
    refine mul_le_mul_of_nonneg_left (le_trans ?_
      (le_mul_of_one_le_right (mul_nonneg (pow_nonneg hs.le _) (pow_nonneg ht0 _)) hex))
      (by positivity)
    exact mul_le_mul hs65 (pow_le_pow_right₀ ht (by norm_num)) (pow_nonneg ht0 _)
      (pow_nonneg hs.le _)
  refine (add_le_add (add_le_add m1 m2) m3).trans_eq ?_
  ring

/-- The expansion to second order in `s²`. -/
theorem laplace_expansion [SecondCountableTopology E] (μ : Measure E) [IsProbabilityMeasure μ]
    {ε K ρ ρ₀ : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) (hρ1 : ρ ≤ 1) (hρ₀ : 0 < ρ₀)
    (hsmall : 6*K*ρ^2 ≤ ε) (hint : Integrable (fun y => Real.exp (2*ε*‖y‖^2)) μ)
    (A : ℝ → Set E) (X : ℝ → E → ℝ) (E₂ E₄ : E → ℝ) (h2m : Continuous E₂) (h4m : Continuous E₄)
    (h2 : ∀ y, |E₂ y| ≤ K*(1+‖y‖)^4) (h4 : ∀ y, |E₄ y| ≤ K*(1+‖y‖)^6)
    (hm : ∀ᶠ s in 𝓝[>] (0:ℝ),
      AEStronglyMeasurable ((A s).indicator fun y => Real.exp (-X s y)) μ)
    (hin : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y ∈ A s, s*(1+‖y‖) ≤ ρ)
    (hout : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y ∉ A s, ρ₀ ≤ s*(1+‖y‖))
    (hrem : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y ∈ A s,
      |X s y - s^2*E₂ y - s^4*E₄ y| ≤ K*s^5*(1+‖y‖)^7) :
    Tendsto (fun s => ((∫ y, (A s).indicator (fun y => Real.exp (-X s y)) y ∂μ) - 1 +
      s^2 * (∫ y, E₂ y ∂μ) + s^4 * (∫ y, (E₄ y - E₂ y^2/2) ∂μ)) / s^4) (𝓝[>] 0) (𝓝 0) := by
  set C₁ := (1 + 2*K + K^2)/ρ₀^4 with hC₁
  set C₂ := 54*K^3*Real.exp ε + K + 4*K^2 with hC₂
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hC₂0 : 0 ≤ C₂ := by positivity
  have hpoly := integrable_poly_exp μ hε hint
  have hex (y : E) : (1:ℝ) ≤ Real.exp (ε*‖y‖^2) := Real.one_le_exp (by positivity)
  have hdom (n : ℕ) (f : E → ℝ) (hf : Continuous f) (c : ℝ)
      (h : ∀ y, |f y| ≤ c*(1+‖y‖)^n) (hc : 0 ≤ c) : Integrable f μ := by
    refine ((hpoly n).const_mul c).mono' hf.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs]
    refine (h y).trans (mul_le_mul_of_nonneg_left ?_ hc)
    exact le_mul_of_one_le_right (pow_nonneg (by positivity) _) (hex y)
  have i2 : Integrable E₂ μ := hdom 4 E₂ h2m K h2 hK
  have hsq (y : E) : |E₂ y^2| ≤ K^2*(1+‖y‖)^8 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (h2 y) 2).trans_eq (by ring)
  have i4 : Integrable (fun y => E₄ y - E₂ y^2/2) μ :=
    (hdom 6 E₄ h4m K h4 hK).sub ((hdom 8 _ (h2m.pow 2) _ hsq (sq_nonneg K)).div_const 2)
  set G : ℝ → E → ℝ := fun s y => ((A s).indicator (fun y => Real.exp (-X s y)) y - 1 +
    s^2 * E₂ y + s^4 * (E₄ y - E₂ y^2/2)) / s^4 with hG
  have h01 : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT one_pos
  -- the value of the integrand inside the cut
  have hinner : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y ∈ A s,
      |G s y| ≤ s * (C₂ * ((1+‖y‖)^21 * Real.exp (ε*‖y‖^2))) := by
    filter_upwards [h01, hin, hrem] with s hs h1 h3 y hy
    have ht : 1 ≤ 1+‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
    have htn : (1+‖y‖)^2 ≤ 2*(1+‖y‖^2) := by nlinarith [sq_nonneg (1 - ‖y‖)]
    have h := abs_cut_remainder_le hK hs.1 hs.2.le ht hρ1 (h1 y hy) hsmall htn (h2 y) (h4 y)
      (h3 y hy)
    simpa only [hG, indicator_of_mem hy] using h
  have hbound : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y,
      |G s y| ≤ (C₁ + C₂) * ((1+‖y‖)^21 * Real.exp (ε*‖y‖^2)) := by
    filter_upwards [h01, hinner, hout] with s hs h1 h3 y
    have ht : 1 ≤ 1+‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
    have ht0 : 0 ≤ 1+‖y‖ := zero_le_one.trans ht
    have hW : 0 ≤ (1+‖y‖)^21 * Real.exp (ε*‖y‖^2) :=
      mul_nonneg (pow_nonneg ht0 _) (Real.exp_nonneg _)
    by_cases hy : y ∈ A s
    · refine (h1 y hy).trans ((mul_le_of_le_one_left (mul_nonneg hC₂0 hW) hs.2.le).trans ?_)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁0) hW
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂0) hW)
      have hs4 : 0 < s^4 := pow_pos hs.1 4
      have hnum : |(-1 : ℝ) + s^2 * E₂ y + s^4 * (E₄ y - E₂ y^2/2)| ≤
          (1 + 2*K + K^2) * (1+‖y‖)^8 := by
        have p (k : ℕ) (hk : k ≤ 8) : (1+‖y‖)^k ≤ (1+‖y‖)^8 := pow_le_pow_right₀ ht hk
        have q (k : ℕ) : s^k ≤ 1 := pow_le_one₀ hs.1.le hs.2.le
        have a : |s^2 * E₂ y| ≤ K * (1+‖y‖)^8 := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hs.1.le _)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (q 2)).trans
            ((h2 y).trans (mul_le_mul_of_nonneg_left (p 4 (by norm_num)) hK))
        have b : |E₄ y - E₂ y^2/2| ≤ (K + K^2) * (1+‖y‖)^8 := by
          refine (abs_sub _ _).trans ?_
          rw [abs_div, abs_two, add_mul]
          refine add_le_add ((h4 y).trans (mul_le_mul_of_nonneg_left (p 6 (by norm_num)) hK)) ?_
          have := hsq y
          have := abs_nonneg (E₂ y^2)
          linarith
        have c : |s^4 * (E₄ y - E₂ y^2/2)| ≤ (K + K^2) * (1+‖y‖)^8 := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hs.1.le _)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (q 4)).trans b
        refine (abs_add_three _ _ _).trans ?_
        rw [abs_neg, abs_one]
        have := p 0 (by norm_num)
        rw [pow_zero] at this
        nlinarith
      have hfar : ρ₀^4 ≤ s^4 * (1+‖y‖)^4 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hρ₀.le (h3 y hy) 4
      have hG' : G s y = (-1 + s^2 * E₂ y + s^4 * (E₄ y - E₂ y^2/2)) / s^4 := by
        simp only [hG, indicator_of_notMem hy]
        ring
      rw [hG', abs_div, abs_of_pos hs4, div_le_iff₀ hs4]
      refine hnum.trans ?_
      have h5 : (1 + 2*K + K^2) ≤ C₁ * (s^4 * (1+‖y‖)^4) := by
        rw [hC₁, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hρ₀ 4)]
        exact mul_le_mul_of_nonneg_left hfar (by positivity)
      refine (mul_le_mul_of_nonneg_right h5 (pow_nonneg ht0 8)).trans ?_
      have h6 : (1+‖y‖)^12 ≤ (1+‖y‖)^21 * Real.exp (ε*‖y‖^2) :=
        (pow_le_pow_right₀ ht (by norm_num)).trans
          (le_mul_of_one_le_right (pow_nonneg ht0 _) (hex y))
      calc C₁ * (s^4 * (1+‖y‖)^4) * (1+‖y‖)^8 = C₁ * s^4 * (1+‖y‖)^12 := by ring
        _ ≤ C₁ * s^4 * ((1+‖y‖)^21 * Real.exp (ε*‖y‖^2)) :=
            mul_le_mul_of_nonneg_left h6 (mul_nonneg hC₁0 hs4.le)
        _ = C₁ * ((1+‖y‖)^21 * Real.exp (ε*‖y‖^2)) * s^4 := by ring
  have hGm : ∀ᶠ s in 𝓝[>] (0:ℝ), AEStronglyMeasurable (G s) μ := by
    filter_upwards [hm] with s hs
    have h : AEStronglyMeasurable (fun y => ((A s).indicator (fun y => Real.exp (-X s y)) y - 1 +
        s^2 * E₂ y + s^4 * (E₄ y - E₂ y^2/2)) * (s^4)⁻¹) μ :=
      (((hs.sub aestronglyMeasurable_const).add (i2.aestronglyMeasurable.const_mul _)).add
        (i4.aestronglyMeasurable.const_mul _)).mul_const _
    simpa only [hG, div_eq_mul_inv] using h
  have hlim : Tendsto (fun s => ∫ y, G s y ∂μ) (𝓝[>] 0) (𝓝 (∫ _ : E, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => (C₁ + C₂) * ((1+‖y‖)^21 * Real.exp (ε*‖y‖^2))) hGm ?_
      ((hpoly 21).const_mul _) (ae_of_all _ fun y => ?_)
    · filter_upwards [hbound] with s hs
      exact ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hs y
    · have ht : 0 < 1+‖y‖ := by positivity
      have hmem : ∀ᶠ s in 𝓝[>] (0:ℝ), y ∈ A s := by
        have h1 : ∀ᶠ s in 𝓝[>] (0:ℝ), s < ρ₀/(1+‖y‖) :=
          nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hρ₀ ht))
        filter_upwards [h1, hout] with s hs h3
        by_contra hy
        exact absurd (h3 y hy) (not_le.mpr ((lt_div_iff₀ ht).mp hs))
      refine squeeze_zero_norm' (a := fun s => s * (C₂ * ((1+‖y‖)^21 * Real.exp (ε*‖y‖^2))))
        ?_ ?_
      · filter_upwards [hmem, hinner] with s hs h3
        rw [Real.norm_eq_abs]
        exact h3 y hs
      · have h : Tendsto (fun s : ℝ => s * (C₂ * ((1+‖y‖)^21 * Real.exp (ε*‖y‖^2))))
            (𝓝 0) (𝓝 (0 * (C₂ * ((1+‖y‖)^21 * Real.exp (ε*‖y‖^2))))) :=
          tendsto_id.mul_const _
        rw [zero_mul] at h
        exact h.mono_left nhdsWithin_le_nhds
  rw [integral_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hGm, hbound, h01] with s hs hb h1
  have hs0 : s ≠ 0 := h1.1.ne'
  have iG : Integrable (G s) μ := ((hpoly 21).const_mul (C₁ + C₂)).mono' hs
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hb y)
  have i0 : Integrable ((A s).indicator fun y => Real.exp (-X s y)) μ := by
    refine ((((iG.const_mul (s^4)).add (integrable_const 1)).sub (i2.const_mul (s^2))).sub
      (i4.const_mul (s^4))).congr (ae_of_all _ fun y => ?_)
    simp only [hG, Pi.add_apply, Pi.sub_apply]
    field_simp
    ring
  have j1 : Integrable (fun y => (A s).indicator (fun y => Real.exp (-X s y)) y - 1) μ :=
    i0.sub (integrable_const _)
  have j2 : Integrable (fun y => (A s).indicator (fun y => Real.exp (-X s y)) y - 1 +
      s^2 * E₂ y) μ := j1.add (i2.const_mul _)
  simp only [hG]
  rw [integral_div, integral_add j2 (i4.const_mul _), integral_add j1 (i2.const_mul _),
    integral_sub i0 (integrable_const _), integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul]

/-- Two expansions of proportional quantities have the same coefficients. -/
theorem expansion_unique (I J : ℝ → ℝ) {a b a' b' : ℝ}
    (hI : Tendsto (fun s => (I s - 1 + s^2*a + s^4*b)/s^4) (𝓝[>] 0) (𝓝 0))
    (hJ : Tendsto (fun s => (J s - 1 + s^2*a' + s^4*b')/s^4) (𝓝[>] 0) (𝓝 0))
    (h : ∀ᶠ s in 𝓝[>] (0:ℝ), I s = J s) : a = a' ∧ b = b' := by
  have hpos : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  have h0 : Tendsto (fun s : ℝ => s^2) (𝓝[>] 0) (𝓝 0) := by
    have := (continuous_pow 2).tendsto (0:ℝ)
    rw [zero_pow two_ne_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hd : Tendsto (fun s => (a - a')/s^2 + (b - b')) (𝓝[>] 0) (𝓝 0) := by
    have := hI.sub hJ
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [hpos, h] with s hs he
    rw [he]
    field_simp
    ring
  have ha : a = a' := by
    have h1 := h0.mul hd
    rw [zero_mul] at h1
    have h2 : Tendsto (fun s : ℝ => (a - a') + s^2 * (b - b')) (𝓝[>] 0)
        (𝓝 ((a - a') + 0 * (b - b'))) := tendsto_const_nhds.add (h0.mul_const _)
    rw [zero_mul, add_zero] at h2
    have h3 : Tendsto (fun s : ℝ => (a - a') + s^2 * (b - b')) (𝓝[>] 0) (𝓝 0) := by
      refine h1.congr' ?_
      filter_upwards [hpos] with s hs
      field_simp
    exact sub_eq_zero.mp (tendsto_nhds_unique h2 h3)
  refine ⟨ha, ?_⟩
  rw [ha, sub_self] at hd
  simp only [zero_div, zero_add] at hd
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hd)

end SigmaModel.RegularJetEstimate
