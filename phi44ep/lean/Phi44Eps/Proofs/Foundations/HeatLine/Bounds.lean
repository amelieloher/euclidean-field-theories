module

public import Phi44Eps.Statements.Foundations.FndA.HeatKernel
import Phi44Eps.Proofs.Foundations.HeatLine.Basic
import Phi44Eps.Proofs.Foundations.HeatLine.Gaussian
import Phi44Eps.Proofs.Foundations.HeatLine.Upper
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The heat kernel of `ℤ`: bounds

The target is `lineHeatKernelBounds` (`paper/phi44eps.tex`, (e.ferro.heat), line 970, and line 974). The upper bound is in `HeatLine.Upper`. For the lower bound the
kernel is compared with the Gaussian: `|2π p_t(n) - √(π/t) e^{-n²/(4t)}| ≤ C t^{-3/2}` for `t ≥ 1`, with an absolute constant. This is enough for `t ≥ T_a`; for
`1 ≤ t ≤ T_a` one term of the double series is a lower bound. The bound `t^{|n|}/|n|!` is a comparison of the double series with the series of `e^{2t}`.
-/

public section

open MeasureTheory

namespace Phi44Eps.Proofs

namespace HeatLine

/-! ### The bound for all times -/

private theorem lineHeatKernel_le_of_nonneg {t : ℝ} (ht : 0 ≤ t) (m : ℕ) : lineHeatKernel t m ≤ t ^ m / m.factorial := by
  have hexp : HasSum (fun k : ℕ => t ^ k / (k.factorial : ℝ)) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp t
  have hprod := (hexp.mul hexp (hexp.summable.mul_of_nonneg hexp.summable (fun _ => by positivity) fun _ => by positivity)).mul_left
    (Real.exp (-(2 * t)) * (t ^ m / m.factorial))
  have htot : Real.exp (-(2 * t)) * (t ^ m / m.factorial) * (Real.exp t * Real.exp t) = t ^ m / m.factorial := by
    rw [mul_right_comm, ← Real.exp_add, ← Real.exp_add, show -(2 * t) + (t + t) = 0 by ring, Real.exp_zero, one_mul]
  rw [htot] at hprod
  refine hasSum_le_inj (fun p : {p : ℕ × ℕ // (p.1 : ℤ) - p.2 = m} => (p.1.2, p.1.2)) ?_ (fun _ _ => by positivity) ?_
    (hasSum_lineHeatKernel t m) hprod
  · rintro ⟨⟨k, l⟩, h⟩ ⟨⟨k', l'⟩, h'⟩ he
    simp only [Prod.mk.injEq, and_self] at he
    simp only at h h'
    simp only [Subtype.mk.injEq, Prod.mk.injEq]
    omega
  · rintro ⟨⟨k, l⟩, h⟩
    simp only at h
    obtain rfl : k = l + m := by omega
    simp only [pairWeight]
    have hf : (l.factorial : ℝ) * m.factorial ≤ (l + m).factorial := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add l m)
    calc Real.exp (-(2 * t)) * (t ^ (l + m + l) / ((l + m).factorial * l.factorial))
        ≤ Real.exp (-(2 * t)) * (t ^ (l + m + l) / ((l.factorial * m.factorial) * l.factorial)) := by gcongr
      _ = _ := by rw [pow_add, pow_add]; field_simp

theorem lineHeatKernel_le_pow_div_factorial {t : ℝ} (ht : 0 ≤ t) (n : ℤ) :
    lineHeatKernel t n ≤ t ^ n.natAbs / n.natAbs.factorial := by
  have h := lineHeatKernel_le_of_nonneg ht n.natAbs
  rcases Int.natAbs_eq n with hn | hn
  · rwa [← hn] at h
  · rwa [← lineHeatKernel_neg, ← hn] at h

/-! ### Comparison with the Gaussian -/

private theorem cos_le_quartic (θ : ℝ) : Real.cos θ ≤ 1 - θ ^ 2 / 2 + θ ^ 4 / 2 := by
  rcases le_total |θ| 1 with h | h
  · have h1 := (abs_le.mp (Real.cos_bound h)).2
    have h2 : |θ| ^ 4 = θ ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    rw [h2] at h1
    have h3 : 0 ≤ θ ^ 4 := by positivity
    linarith
  · have h1 : 1 ≤ θ ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ h
    nlinarith [Real.cos_le_one θ]

private theorem symbol_sub_gaussian {t : ℝ} (ht : 1 ≤ t) (θ : ℝ) :
    |(Set.Ioc (-Real.pi) Real.pi).indicator (fun θ => Real.exp (-(2 * t * (1 - Real.cos θ)))) θ - Real.exp (-(t * θ ^ 2))| ≤
      powConst 4 0 / t * Real.exp (-(2 * t / Real.pi ^ 2 * θ ^ 2)) := by
  have ht0 : 0 < t := by linarith
  have hmain : t * θ ^ 4 * Real.exp (-(4 * t / Real.pi ^ 2 * θ ^ 2)) ≤
      powConst 4 0 / t * Real.exp (-(2 * t / Real.pi ^ 2 * θ ^ 2)) := by
    have h := pow_mul_gaussian_le 4 le_rfl ht0.le θ
    have e : (√t * |θ| + 0) ^ 4 = t * (t * θ ^ 4) := by
      rw [add_zero, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, mul_pow, Real.sq_sqrt ht0.le, sq_abs]; ring
    rw [e] at h
    refine le_of_mul_le_mul_left ?_ ht0
    calc _ = t * (t * θ ^ 4) * Real.exp (-(4 * t / Real.pi ^ 2 * θ ^ 2)) := by ring
      _ ≤ _ := h
      _ = _ := by field_simp
  refine le_trans ?_ hmain
  by_cases hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi
  · rw [Set.indicator_of_mem hθ]
    have h1 := symbol_le_gaussian ht0.le (abs_le.mpr ⟨hθ.1.le, hθ.2⟩)
    have hA : 2 * t * (1 - Real.cos θ) ≤ t * θ ^ 2 := by
      have := mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x := θ)) ht0.le
      linarith
    have hB : t * θ ^ 2 - 2 * t * (1 - Real.cos θ) ≤ t * θ ^ 4 := by
      have := mul_le_mul_of_nonneg_left (cos_le_quartic θ) ht0.le
      linarith
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]
    have h2 : Real.exp (-(t * θ ^ 2)) = Real.exp (-(2 * t * (1 - Real.cos θ))) *
        Real.exp (-(t * θ ^ 2 - 2 * t * (1 - Real.cos θ))) := by rw [← Real.exp_add]; congr 1; ring
    have h3 : 1 - Real.exp (-(t * θ ^ 2 - 2 * t * (1 - Real.cos θ))) ≤ t * θ ^ 4 := by
      linarith [Real.add_one_le_exp (-(t * θ ^ 2 - 2 * t * (1 - Real.cos θ)))]
    calc Real.exp (-(2 * t * (1 - Real.cos θ))) - Real.exp (-(t * θ ^ 2))
        = Real.exp (-(2 * t * (1 - Real.cos θ))) * (1 - Real.exp (-(t * θ ^ 2 - 2 * t * (1 - Real.cos θ)))) := by
          rw [h2]; ring
      _ ≤ Real.exp (-(2 * t * (1 - Real.cos θ))) * (t * θ ^ 4) := by gcongr
      _ ≤ Real.exp (-(4 * t / Real.pi ^ 2 * θ ^ 2)) * (t * θ ^ 4) := by gcongr
      _ = _ := by ring
  · rw [Set.indicator_of_notMem hθ, zero_sub, abs_neg, Real.abs_exp]
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have h1 : 1 ≤ θ ^ 2 := by
      rw [← sq_abs]
      refine one_le_pow₀ (le_trans (by linarith : (1 : ℝ) ≤ Real.pi) ?_)
      by_contra hc
      have := abs_lt.mp (not_le.mp hc)
      exact hθ ⟨this.1, this.2.le⟩
    have h2 : 1 ≤ t * θ ^ 4 := by
      have : 1 ≤ θ ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact one_le_pow₀ h1
      nlinarith
    have h3 : Real.exp (-(t * θ ^ 2)) ≤ Real.exp (-(4 * t / Real.pi ^ 2 * θ ^ 2)) := by
      apply Real.exp_le_exp.mpr
      have h4 : 4 / Real.pi ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ t * θ ^ 2)
      have h6 : 4 * t / Real.pi ^ 2 * θ ^ 2 = 4 / Real.pi ^ 2 * (t * θ ^ 2) := by ring
      linarith
    calc Real.exp (-(t * θ ^ 2)) ≤ 1 * Real.exp (-(4 * t / Real.pi ^ 2 * θ ^ 2)) := by rwa [one_mul]
      _ ≤ _ := by gcongr

private theorem integrable_gaussian {t : ℝ} (ht : 0 < t) : Integrable fun θ : ℝ => Real.exp (-(t * θ ^ 2)) := by
  simpa only [neg_mul] using integrable_exp_neg_mul_sq ht

private theorem integral_cos_gaussian {t : ℝ} (ht : 0 < t) (n : ℤ) :
    ∫ θ : ℝ, Real.exp (-(t * θ ^ 2)) * Real.cos (n * θ) = √(Real.pi / t) * Real.exp (-((n : ℝ) ^ 2 / (4 * t))) := by
  have h := fourierIntegral_gaussian (b := (t : ℂ)) (by simpa using ht) (n : ℂ)
  have hR : (Real.pi / (t : ℂ)) ^ (1 / 2 : ℂ) * Complex.exp (-(n : ℂ) ^ 2 / (4 * t)) =
      ((√(Real.pi / t) * Real.exp (-((n : ℝ) ^ 2 / (4 * t))) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_mul, Complex.ofReal_cpow (by positivity), Complex.ofReal_exp]
    push_cast; congr 2; ring
  have hpt (θ : ℝ) : Complex.exp (Complex.I * n * θ) * Complex.exp (-(t : ℂ) * θ ^ 2) =
      ((Real.exp (-(t * θ ^ 2)) : ℝ) : ℂ) * Complex.exp ((n * θ : ℝ) * Complex.I) := by
    rw [Complex.ofReal_exp, mul_comm]; congr 2 <;> push_cast <;> ring
  rw [hR] at h
  simp_rw [hpt] at h
  have hint : Integrable fun θ : ℝ => ((Real.exp (-(t * θ ^ 2)) : ℝ) : ℂ) * Complex.exp ((n * θ : ℝ) * Complex.I) := by
    refine (integrable_gaussian ht).mono' (by fun_prop : Continuous _).aestronglyMeasurable (Filter.Eventually.of_forall fun θ => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  have hre := integral_re hint
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at hre
  rw [hre, h, Complex.ofReal_re]

/-- The comparison with the Gaussian, with an absolute constant. -/
private theorem gaussian_comparison {t : ℝ} (ht : 1 ≤ t) (n : ℤ) :
    √(Real.pi / t) * Real.exp (-((n : ℝ) ^ 2 / (4 * t))) - powConst 4 0 / t * (√(Real.pi ^ 3 / 2) * (√t)⁻¹) ≤
      2 * Real.pi * lineHeatKernel t n := by
  have ht0 : 0 < t := by linarith
  set S : ℝ → ℝ := (Set.Ioc (-Real.pi) Real.pi).indicator (fun θ => Real.exp (-(2 * t * (1 - Real.cos θ)))) with hS
  have hSint : Integrable S := by
    rw [hS, integrable_indicator_iff measurableSet_Ioc]
    exact ((by fun_prop : Continuous _).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hcos (f : ℝ → ℝ) (hf : Integrable f) : Integrable fun θ => f θ * Real.cos (n * θ) :=
    hf.mul_bdd (c := 1) (by fun_prop : Continuous _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hp : 2 * Real.pi * lineHeatKernel t n = ∫ θ : ℝ, S θ * Real.cos (n * θ) := by
    rw [lineHeatKernel, mul_inv_cancel_left₀ (by positivity), intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      ← integral_indicator measurableSet_Ioc]
    congr 1; funext θ
    rw [hS, Set.indicator_mul_left]
  have hdiff : |(∫ θ : ℝ, S θ * Real.cos (n * θ)) - ∫ θ : ℝ, Real.exp (-(t * θ ^ 2)) * Real.cos (n * θ)| ≤
      ∫ θ : ℝ, powConst 4 0 / t * Real.exp (-(2 * t / Real.pi ^ 2 * θ ^ 2)) := by
    rw [← integral_sub (hcos S hSint) (hcos _ (integrable_gaussian ht0)), ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((integrable_gaussian_half ht0).const_mul _) (Filter.Eventually.of_forall fun θ => ?_)
    rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc _ ≤ |S θ - Real.exp (-(t * θ ^ 2))| * 1 := by gcongr; exact Real.abs_cos_le_one _
      _ ≤ _ := by rw [mul_one]; exact symbol_sub_gaussian ht θ
  rw [integral_const_mul, integral_gaussian_half ht0, integral_cos_gaussian ht0, ← hp] at hdiff
  linarith [(abs_le.mp hdiff).1]

/-! ### The lower bound -/

/-- The lower bound for `|n| ≤ a√t`, `t ≥ 1`. -/
theorem exists_le_lineHeatKernel (a : ℝ) (ha : 0 < a) : ∃ c > (0 : ℝ), ∀ t : ℝ, 1 ≤ t → ∀ n : ℤ,
    |(n : ℝ)| ≤ a * √t → c * t ^ (-(1 / 2 : ℝ)) ≤ lineHeatKernel t n := by
  set G : ℝ := √Real.pi * Real.exp (-(a ^ 2 / 4)) with hG
  set K : ℝ := powConst 4 0 * √(Real.pi ^ 3 / 2) with hK
  have hG0 : 0 < G := by have := Real.pi_pos; positivity
  have hK0 : 0 ≤ K := by have := powConst_pos 4 0; positivity
  set T : ℝ := 2 * K / G + 1 with hT
  set N : ℕ := ⌈a * √T⌉₊ with hN
  set c₁ : ℝ := (2 * Real.pi)⁻¹ * (G / 2) with hc₁
  set c₂ : ℝ := Real.exp (-(2 * T)) * (1 / (N.factorial * N.factorial)) with hc₂
  have hc₁0 : 0 < c₁ := by have := Real.pi_pos; positivity
  refine ⟨min c₁ c₂, lt_min hc₁0 (by positivity), fun t ht n hn => ?_⟩
  have ht0 : 0 < t := by linarith
  have hs : 0 < √t := Real.sqrt_pos.mpr ht0
  have hrpow : t ^ (-(1 / 2 : ℝ)) = (√t)⁻¹ := by rw [Real.rpow_neg ht0.le, Real.sqrt_eq_rpow]
  rw [hrpow]
  rcases le_total T t with hTt | hTt
  · -- large times: the Gaussian
    have h := gaussian_comparison ht n
    have h1 : √(Real.pi / t) = √Real.pi * (√t)⁻¹ := by rw [Real.sqrt_div Real.pi_pos.le, div_eq_mul_inv]
    have h2 : Real.exp (-(a ^ 2 / 4)) ≤ Real.exp (-((n : ℝ) ^ 2 / (4 * t))) := by
      apply Real.exp_le_exp.mpr
      have h3 : (n : ℝ) ^ 2 ≤ a ^ 2 * t := by
        have := pow_le_pow_left₀ (abs_nonneg _) hn 2
        rwa [sq_abs, mul_pow, Real.sq_sqrt ht0.le] at this
      have h4 : (n : ℝ) ^ 2 / (4 * t) ≤ a ^ 2 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have h5 : K / t ≤ G / 2 := by
      have h6 : 2 * K / G ≤ t := by linarith
      rw [div_le_iff₀ hG0] at h6
      rw [div_le_iff₀ ht0]; linarith
    have h7 : G * (√t)⁻¹ ≤ √(Real.pi / t) * Real.exp (-((n : ℝ) ^ 2 / (4 * t))) := by
      rw [h1, hG, mul_right_comm]; gcongr
    have h8 : powConst 4 0 / t * (√(Real.pi ^ 3 / 2) * (√t)⁻¹) ≤ G / 2 * (√t)⁻¹ := by
      rw [show powConst 4 0 / t * (√(Real.pi ^ 3 / 2) * (√t)⁻¹) = K / t * (√t)⁻¹ by rw [hK]; ring]
      gcongr
    have h9 : G / 2 * (√t)⁻¹ ≤ 2 * Real.pi * lineHeatKernel t n := by linarith
    calc min c₁ c₂ * (√t)⁻¹ ≤ c₁ * (√t)⁻¹ := by gcongr; exact min_le_left _ _
      _ = (2 * Real.pi)⁻¹ * (G / 2 * (√t)⁻¹) := by rw [hc₁]; ring
      _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * lineHeatKernel t n) := by gcongr
      _ = _ := by rw [inv_mul_cancel_left₀ (by positivity)]
  · -- bounded times: one term of the double series
    have hnN : n.natAbs ≤ N := by
      have h1 : (n.natAbs : ℝ) ≤ N := by
        rw [Nat.cast_natAbs, Int.cast_abs]
        exact (hn.trans (by gcongr)).trans (Nat.le_ceil _)
      exact_mod_cast h1
    have hf1 : (n.toNat.factorial : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_le (by omega)
    have hf2 : ((-n).toNat.factorial : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_le (by omega)
    have hpow : 1 ≤ t ^ (n.toNat + (-n).toNat) := one_le_pow₀ ht
    calc min c₁ c₂ * (√t)⁻¹ ≤ c₂ * 1 := by
          gcongr
          · exact min_le_right _ _
          · exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr ht)
      _ ≤ pairWeight t (n.toNat, (-n).toNat) := by
          rw [mul_one, hc₂, pairWeight]
          gcongr
      _ ≤ _ := pairWeight_le_lineHeatKernel ht0.le n

end HeatLine

/-- **The heat kernel of `ℤ`, bounds** (row K1; e.ferro.heat, line 970, and line 974). -/
theorem lineHeatKernelBounds : Phi44Eps.LineHeatKernel.partBounds.Stmt :=
  ⟨HeatLine.abs_lineDiff_iterate_le, HeatLine.exists_le_lineHeatKernel,
    fun _ ht n => HeatLine.lineHeatKernel_le_pow_div_factorial ht n⟩

end Phi44Eps.Proofs
