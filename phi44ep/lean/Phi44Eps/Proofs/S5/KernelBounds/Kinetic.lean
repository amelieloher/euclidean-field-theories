module

public import Phi44Eps.Statements.S5.KernelStatements
import Phi44Eps.Proofs.Foundations.Fourier.BrillouinTorus
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.Foundations.Green.Subordination
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.Periodisation.RowSums
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral

/-!
# Bounds of the kernels of `A` and `A⁻¹`, uniform in `ε`

The target is `kineticKernelBounds` (`paper/phi44eps.tex`, e.ferro.kernels, line 972). Both kernels are integrals of the heat kernel over the time. For `x ≠ 0` the heat kernel is at
most `C min(t|x|⁻⁵, t^{-3/2})` for all times, and at least `c t^{-3/2}` for `t ≥ |x|²`; the time integrals are in `TimeIntegral.lean`. The factors `c_α` and `Γ(α/2)⁻¹` are
between absolute constants, since `α/2 ∈ [3/4, 4/5]`. At the origin, `A(0) ≤ 12` from the symbol and `A(0) ≥ -A(e₁)` from the row sum zero.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs

namespace KernelBounds

private theorem one_le_siteNorm {x : Site} (hx : x ≠ 0) : 1 ≤ siteNorm x := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  refine le_trans ?_ (abs_coord_le_siteNorm x k)
  exact_mod_cast Int.one_le_abs hk

private theorem pow_five_le (y : ℝ) (hy : 0 ≤ y) : y ^ 5 ≤ 120 * Real.exp y := by
  have h := Real.pow_div_factorial_le_exp y hy 5
  rw [div_le_iff₀ (by positivity)] at h
  norm_num [Nat.factorial] at h
  linarith

/-- The two upper bounds of the heat kernel, for all times. -/
private theorem exists_heat_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ x : Site,
    heatKernel t x ≤ C * t ^ (-(3 / 2) : ℝ) ∧ (x ≠ 0 → heatKernel t x ≤ C * (siteNorm x ^ 5)⁻¹ * t) := by
  obtain ⟨C, hC⟩ := heatKernelBounds.1 0 1 one_pos
  set K : ℝ := 1 + 120 * |C| + 120 * Real.exp (6 * Real.exp 1) with hK
  have hK1 : 1 ≤ K := by rw [hK]; linarith [abs_nonneg C, Real.exp_pos (6 * Real.exp 1)]
  have hKC : 120 * |C| ≤ K := by rw [hK]; linarith [Real.exp_pos (6 * Real.exp 1)]
  have hKe : 120 * Real.exp (6 * Real.exp 1) ≤ K := by rw [hK]; linarith [abs_nonneg C]
  refine ⟨K, by linarith, fun t ht x => ?_⟩
  rcases le_total 1 t with h1 | h1
  · have h := hC t h1 x [] rfl
    simp only [iteratedLatticeDiff, List.foldr_nil, Nat.cast_zero, add_zero, one_mul] at h
    have hh := (le_abs_self _).trans h
    have hp : 0 < t ^ (-(3 / 2) : ℝ) := by positivity
    have hs : 0 < √t := Real.sqrt_pos.mpr ht
    refine ⟨hh.trans ?_, fun hx => hh.trans ?_⟩
    · have he : Real.exp (-(siteNorm x / √t)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (norm_nonneg _) hs.le))
      calc C * t ^ (-(3 / 2) : ℝ) * Real.exp (-(siteNorm x / √t))
          ≤ |C| * t ^ (-(3 / 2) : ℝ) * 1 := by gcongr; exact le_abs_self C
        _ ≤ K * t ^ (-(3 / 2) : ℝ) := by rw [mul_one]; gcongr; linarith [abs_nonneg C]
    · have hr : 0 < siteNorm x := one_pos.trans_le (one_le_siteNorm hx)
      have he : Real.exp (-(siteNorm x / √t)) ≤ 120 * (√t ^ 5 * (siteNorm x ^ 5)⁻¹) := by
        have h5 := pow_five_le (siteNorm x / √t) (by positivity)
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
        rw [div_pow] at h5
        calc (120 * (√t ^ 5 * (siteNorm x ^ 5)⁻¹))⁻¹ = siteNorm x ^ 5 / √t ^ 5 / 120 := by field_simp
          _ ≤ _ := by linarith
      have hpow : t ^ (-(3 / 2) : ℝ) * √t ^ 5 = t := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
        norm_num
      calc C * t ^ (-(3 / 2) : ℝ) * Real.exp (-(siteNorm x / √t))
          ≤ |C| * t ^ (-(3 / 2) : ℝ) * (120 * (√t ^ 5 * (siteNorm x ^ 5)⁻¹)) := by gcongr; exact le_abs_self C
        _ = 120 * |C| * (siteNorm x ^ 5)⁻¹ * (t ^ (-(3 / 2) : ℝ) * √t ^ 5) := by ring
        _ ≤ K * (siteNorm x ^ 5)⁻¹ * t := by rw [hpow]; gcongr
  · refine ⟨(Kernels.heatKernel_le_one ht.le x).trans ?_, fun hx => ?_⟩
    · have : 1 ≤ t ^ (-(3 / 2) : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht h1 (by norm_num)
      nlinarith
    · have hr1 := one_le_siteNorm hx
      have hr : 0 < siteNorm x := one_pos.trans_le hr1
      have hn := siteNorm_le_siteOneNorm x
      refine (heatKernel_le_pow_div_factorial ht.le x).trans ?_
      set n := siteOneNorm x
      have hn0 : n ≠ 0 := by
        intro h0
        rw [h0, Nat.cast_zero] at hn
        linarith
      have htn : t ^ n ≤ t := pow_le_of_le_one ht.le h1 hn0
      have h5 : siteNorm x ^ 5 ≤ 120 * Real.exp 1 ^ n := by
        rw [← Real.exp_nat_mul, mul_one]
        exact (pow_le_pow_left₀ hr.le hn 5).trans (pow_five_le n n.cast_nonneg)
      have h6 : siteNorm x ^ 5 * (6 ^ n / n.factorial) ≤ K := by
        have h := Real.pow_div_factorial_le_exp (6 * Real.exp 1) (by positivity) n
        calc siteNorm x ^ 5 * (6 ^ n / n.factorial) ≤ 120 * Real.exp 1 ^ n * (6 ^ n / n.factorial) := by gcongr
          _ = 120 * ((6 * Real.exp 1) ^ n / n.factorial) := by rw [mul_pow]; ring
          _ ≤ _ := by linarith
      calc (6 * t) ^ n / n.factorial = 6 ^ n / n.factorial * t ^ n := by rw [mul_pow]; ring
        _ ≤ 6 ^ n / n.factorial * t := by gcongr
        _ = siteNorm x ^ 5 * (6 ^ n / n.factorial) * (siteNorm x ^ 5)⁻¹ * t := by field_simp
        _ ≤ _ := by gcongr

/-- The lower bound of the heat kernel for `t ≥ r²`, where `r ≥ 1` and `r ≥ |x|`. -/
private theorem exists_le_heat : ∃ c > (0 : ℝ), ∀ (x : Site) (r : ℝ), 1 ≤ r → siteNorm x ≤ r → ∀ t : ℝ, r ^ 2 ≤ t →
    c * t ^ (-(3 / 2) : ℝ) ≤ heatKernel t x := by
  obtain ⟨c, hc, h⟩ := exists_le_heatKernel 1 one_pos
  refine ⟨c, hc, fun x r hr hx t ht => h t (by nlinarith) x ?_⟩
  rw [one_mul]
  exact hx.trans (Real.le_sqrt_of_sq_le ht)

private theorem lapSymbol_le (p : Space) : lapSymbol p ≤ 12 := by
  unfold lapSymbol
  rw [Fin.sum_univ_three]
  linarith [Real.neg_one_le_cos (p 0), Real.neg_one_le_cos (p 1), Real.neg_one_le_cos (p 2)]

private theorem kineticKernel_zero_le {ε : ℝ} (hβ : 0 < alphaExp ε / 2) (hβ1 : alphaExp ε / 2 ≤ 1) : kineticKernel ε 0 ≤ 12 := by
  have hpi := Real.pi_pos
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := brillouinZone) (C := 12)
    (f := fun p => lapSymbol p ^ (alphaExp ε / 2) * Real.cos (momentumDot p 0))
    Fourier.isCompact_brillouinZone.measure_lt_top fun p _ => by
      have h0 := Fourier.lapSymbol_nonneg p
      have h1 : lapSymbol p ^ (alphaExp ε / 2) ≤ 12 :=
        calc lapSymbol p ^ (alphaExp ε / 2) ≤ 12 ^ (alphaExp ε / 2) := Real.rpow_le_rpow h0 (lapSymbol_le p) hβ.le
          _ ≤ 12 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ1
          _ = 12 := Real.rpow_one _
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg h0 _)]
      exact (mul_le_of_le_one_right (Real.rpow_nonneg h0 _) (Real.abs_cos_le_one _)).trans h1
  rw [Measure.real, Fourier.volume_brillouinZone, ENNReal.toReal_ofReal (by positivity)] at h
  have h' := (le_abs_self _).trans h
  rw [kineticKernel, laplaceKernel, inv_pow, inv_mul_le_iff₀ (by positivity)]
  linarith

end KernelBounds

open KernelBounds

/-- **Bounds of the kernels of `A` and `A⁻¹`** (`Phi44Eps.KineticKernelBounds.Stmt`, e.ferro.kernels, line 972). -/
theorem kineticKernelBounds : Phi44Eps.KineticKernelBounds.Stmt := by
  obtain ⟨C, hC, hup⟩ := exists_heat_le
  obtain ⟨c, hc, hlow⟩ := exists_le_heat
  obtain ⟨m, hm, M, hM, hΓ⟩ := exists_Gamma_bounds
  have hc₀ : 0 < c / 16 / (2 * M) := by positivity
  refine ⟨c / 16 / (2 * M), hc₀, (2 + 7 * C) / m + 12, fun ε hε => ?_⟩
  obtain ⟨hint, hsub, -, -⟩ := kernelRowSums ε hε
  set β := alphaExp ε / 2 with hβ
  have hα : alphaExp ε = 2 * β := by rw [hβ]; ring
  have hβ0 : 3 / 4 ≤ β := by rw [hβ, alphaExp]; linarith [hε.1]
  have hβ1 : β ≤ 4 / 5 := by rw [hβ, alphaExp]; linarith [hε.2]
  obtain ⟨hg1, hg2⟩ := hΓ β ⟨by linarith, by linarith⟩
  obtain ⟨hs1, hs2⟩ := hΓ (1 - β) ⟨by linarith, by linarith⟩
  have hgpos : 0 < Real.Gamma β := hm.trans_le hg1
  have hspos : 0 < Real.Gamma (1 - β) := hm.trans_le hs1
  -- the two prefactors
  have hG1 : 1 / (2 * M) ≤ (Real.Gamma β)⁻¹ := by
    rw [← one_div]; exact one_div_le_one_div_of_le hgpos (by linarith)
  have hG2 : (Real.Gamma β)⁻¹ ≤ 1 / m := by rw [← one_div]; exact one_div_le_one_div_of_le hm hg1
  have hS1 : 1 / (2 * M) ≤ subordConst ε := by
    rw [subordConst, ← hβ, div_le_div_iff₀ (by positivity) hspos]
    nlinarith
  have hS2 : subordConst ε ≤ 1 / m := by
    rw [subordConst, ← hβ]
    exact div_le_div₀ zero_le_one (by linarith) hm hs1
  -- a prefactor times a time integral
  have hcomb {b I p : ℝ} (hb1 : 1 / (2 * M) ≤ b) (hb2 : b ≤ 1 / m) (hp : 0 ≤ p) (hI1 : c / 16 * p ≤ I) (hI2 : I ≤ (2 + 7 * C) * p) :
      c / 16 / (2 * M) * p ≤ b * I ∧ b * I ≤ ((2 + 7 * C) / m + 12) * p := by
    have hb0 : 0 ≤ b := le_trans (by positivity) hb1
    have hI0 : 0 ≤ I := le_trans (by positivity) hI1
    constructor
    · calc c / 16 / (2 * M) * p = 1 / (2 * M) * (c / 16 * p) := by ring
        _ ≤ b * I := by gcongr
    · calc b * I ≤ 1 / m * ((2 + 7 * C) * p) := by gcongr
        _ = (2 + 7 * C) / m * p := by ring
        _ ≤ _ := by gcongr; linarith
  have hgreen := fun x : Site => greenSubordination ε hε.1 (by linarith [hε.2]) x
  simp only [← hβ] at hgreen hsub
  have hoff : ∀ x : Site, x ≠ 0 →
      c / 16 / (2 * M) * siteNorm x ^ (-3 - alphaExp ε) ≤ -kineticKernel ε x ∧
      -kineticKernel ε x ≤ ((2 + 7 * C) / m + 12) * siteNorm x ^ (-3 - alphaExp ε) ∧
      c / 16 / (2 * M) * siteNorm x ^ (alphaExp ε - 3) ≤ greenKernel ε x ∧
      greenKernel ε x ≤ ((2 + 7 * C) / m + 12) * siteNorm x ^ (alphaExp ε - 3) := by
    intro x hx
    have hr1 := one_le_siteNorm hx
    have hr : 0 < siteNorm x := one_pos.trans_le hr1
    have key (γ : ℝ) (h0 : -(9 / 5) ≤ γ) (h1 : γ ≤ -(1 / 5)) (hi : IntegrableOn (fun t => t ^ γ * heatKernel t x) (Ioi 0)) :
        c / 16 * siteNorm x ^ (2 * γ - 1) ≤ ∫ t in Ioi (0 : ℝ), t ^ γ * heatKernel t x ∧
        ∫ t in Ioi (0 : ℝ), t ^ γ * heatKernel t x ≤ (2 + 7 * C) * siteNorm x ^ (2 * γ - 1) := by
      have hp : 0 ≤ siteNorm x ^ (2 * γ - 1) := by positivity
      refine ⟨le_integral_time hr h0 h1 hc.le (fun t ht => Kernels.heatKernel_nonneg ht.le x) (hlow x _ hr1 le_rfl) hi, ?_⟩
      refine (integral_time_le hr h0 h1 hC (fun t ht => (hup t ht x).2 hx) (fun t ht => (hup t ht x).1) hi).trans ?_
      gcongr
      linarith
    obtain ⟨hi, he⟩ := hsub x hx
    simp only [mul_comm (heatKernel _ x)] at hi he
    obtain ⟨hk1, hk2⟩ := key (-1 - β) (by linarith) (by linarith) hi
    obtain ⟨hk3, hk4⟩ := key (β - 1) (by linarith) (by linarith) (hgreen x).1
    rw [he, (hgreen x).2, hα, show -3 - 2 * β = 2 * (-1 - β) - 1 by ring, show 2 * β - 3 = 2 * (β - 1) - 1 by ring]
    obtain ⟨h1, h2⟩ := hcomb hS1 hS2 (by positivity) hk1 hk2
    obtain ⟨h3, h4⟩ := hcomb hG1 hG2 (by positivity) hk3 hk4
    exact ⟨h1, h2, h3, h4⟩
  refine ⟨hoff, ?_, ?_, ?_⟩
  · -- `A(0) ≥ -A(e₁)`, since the row of `A` has the sum zero
    set e : Site := Pi.single 0 1 with he
    have he0 : e ≠ 0 := by simp [he]
    have hn : siteNorm e = 1 := by simp [siteNorm_eq, he, Fin.sum_univ_three]
    have h1 := (hoff e he0).1
    rw [hn, Real.one_rpow, mul_one] at h1
    have h2 := sum_le_hasSum {0, e} (fun x hx => ?_) hint.neg
    · rw [Finset.sum_pair he0.symm] at h2
      linarith
    · simp only [Finset.mem_insert, not_or] at hx
      have hx0 : 0 < siteNorm x := one_pos.trans_le (one_le_siteNorm hx.1)
      exact le_trans (by positivity) (hoff x hx.1).1
  · have : 0 ≤ (2 + 7 * C) / m := by positivity
    linarith [kineticKernel_zero_le (ε := ε) (by linarith) (by linarith)]
  · obtain ⟨hi, he⟩ := hgreen 0
    have h1 := le_integral_time (r := 1) one_pos (by linarith) (by linarith) hc.le
      (fun t ht => Kernels.heatKernel_nonneg ht.le 0) (hlow 0 1 le_rfl (by simp [siteNorm_eq])) hi
    have hz : (∀ t : ℝ, 0 < t → heatKernel t 0 ≤ 1 * t ^ (0 : ℝ)) := fun t ht => by
      rw [Real.rpow_zero, one_mul]; exact Kernels.heatKernel_le_one ht.le 0
    have h2 := integral_head_le one_pos (by linarith) hz hi
    have h3 := integral_tail_le one_pos (by linarith) hC (fun t ht => (hup t ht 0).1) hi
    have h4 : ∫ t in Ioi (0 : ℝ), t ^ (β - 1) * heatKernel t 0 ≤ (2 + 7 * C) * 1 := by
      rw [one_pow] at h3
      rw [Real.one_rpow] at h2 h3
      have h5 : 1 / (β - 1 + 0 + 1) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi zero_le_one))]
      linarith
    rw [Real.one_rpow] at h1
    have h := hcomb hG1 hG2 zero_le_one h1 h4
    rw [mul_one, mul_one, ← he] at h
    exact h

end Phi44Eps.Proofs
