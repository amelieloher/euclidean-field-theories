module

public import Phi44Eps.Statements.S1112.ScalingFacts
import Phi44Eps.Proofs.S10.LocalLimit.Pointwise
import Phi44Eps.Proofs.Foundations.Green.Subordination
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.InteractionWeight.Weight
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Comparing lattice and continuum Green functions

The Laplace integral for the continuum kernel follows by reciprocal substitution
(paper, lines 3864–3867). For the error, split the heat-time integral at the
squared distance and use the local limit theorem and the small-time bounds
(line 3869).
-/

open MeasureTheory Set

namespace Phi44Eps.Proofs

open KernelBounds

private theorem continuum_heat_rpow (x : Space) {t : ℝ} (ht : 0 < t) (γ : ℝ) :
    t ^ γ * spaceHeatKernel (√t) x =
      (4 * Real.pi) ^ (-(3 / 2) : ℝ) *
        (t ^ (γ - 3 / 2) * Real.exp (-(‖x‖ ^ 2 / (4 * t)))) := by
  rw [spaceHeatKernel, Real.sq_sqrt ht.le, Real.mul_rpow (by positivity) ht.le]
  rw [show t ^ γ * ((4 * Real.pi) ^ (-(3 / 2) : ℝ) * t ^ (-(3 / 2) : ℝ) *
      Real.exp (-(‖x‖ ^ 2 / (4 * t)))) = (4 * Real.pi) ^ (-(3 / 2) : ℝ) *
      ((t ^ γ * t ^ (-(3 / 2) : ℝ)) * Real.exp (-(‖x‖ ^ 2 / (4 * t)))) by ring,
    ← Real.rpow_add ht, sub_eq_add_neg]

private theorem riesz_heat_integral (ε : ℝ) (hα : alphaExp ε < 3) {x : Space} (hx : 0 < ‖x‖) :
    IntegrableOn (fun t : ℝ => t ^ (alphaExp ε / 2 - 1) * spaceHeatKernel (√t) x) (Ioi 0) ∧
    rieszKernel ε x = (Real.Gamma (alphaExp ε / 2))⁻¹ *
      ∫ t in Ioi (0 : ℝ), t ^ (alphaExp ε / 2 - 1) * spaceHeatKernel (√t) x := by
  let a := ‖x‖ ^ 2 / 4
  let p := (3 - alphaExp ε) / 2
  let g (s : ℝ) := s ^ (p - 1) * Real.exp (-(a * s))
  have ha : 0 < a := by positivity
  have hp : 0 < p := by dsimp [p]; linarith
  have hg : IntegrableOn g (Ioi 0) := by
    simpa only [g, Real.rpow_one, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := p - 1) (b := a) (by linarith) one_pos ha
  have hpt (t : ℝ) (ht : 0 < t) :
      t ^ (-1 - 1 : ℝ) * g (t ^ (-1 : ℝ)) =
        t ^ (alphaExp ε / 2 - 1 - 3 / 2) * Real.exp (-(‖x‖ ^ 2 / (4 * t))) := by
    dsimp only [g]
    rw [← mul_assoc, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    congr 2
    · dsimp [p]; ring
    · rw [Real.rpow_neg_one]
      dsimp [a]
      ring
  have h_eq (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      (4 * Real.pi) ^ (-(3 / 2) : ℝ) * (t ^ (-1 - 1 : ℝ) * g (t ^ (-1 : ℝ))) =
        t ^ (alphaExp ε / 2 - 1) * spaceHeatKernel (√t) x := by
    rw [hpt t ht, continuum_heat_rpow x ht]
  have hgi := (integrableOn_Ioi_comp_rpow_iff' g (p := -1) (by norm_num)).2 hg
  have hgi' : IntegrableOn
      (fun t : ℝ => (4 * Real.pi) ^ (-(3 / 2) : ℝ) * (t ^ (-1 - 1 : ℝ) * g (t ^ (-1 : ℝ)))) (Ioi 0) :=
    hgi.const_mul _
  refine ⟨hgi'.congr_fun h_eq measurableSet_Ioi, ?_⟩
  have hchange : ∫ t in Ioi (0 : ℝ), t ^ (-1 - 1 : ℝ) * g (t ^ (-1 : ℝ)) =
      (1 / a) ^ p * Real.Gamma p := by
    rw [show (fun t : ℝ => t ^ (-1 - 1 : ℝ) * g (t ^ (-1 : ℝ))) =
      (fun t : ℝ => (|-1| * t ^ (-1 - 1 : ℝ)) • g (t ^ (-1 : ℝ))) by ext t; norm_num [smul_eq_mul],
      integral_comp_rpow_Ioi g (by norm_num : (-1 : ℝ) ≠ 0)]
    exact Real.integral_rpow_mul_exp_neg_mul_Ioi hp ha
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => (h_eq t ht).symm), integral_const_mul, hchange]
  have hbase : 1 / a = 4 * (‖x‖ ^ 2)⁻¹ := by dsimp [a]; ring
  rw [hbase, Real.mul_rpow (x := 4) (y := (‖x‖ ^ 2)⁻¹) (by norm_num) (by positivity), ← inv_pow]
  unfold rieszKernel
  have hpow : ((‖x‖⁻¹) ^ 2) ^ p = ‖x‖ ^ (alphaExp ε - 3) := by
    rw [sq_rpow (by positivity), Real.inv_rpow hx.le, ← Real.rpow_neg hx.le]
    congr 1
    dsimp [p]; ring
  have hc : (4 * Real.pi) ^ (-(3 / 2) : ℝ) * (4 : ℝ) ^ p =
      (2 ^ alphaExp ε * Real.pi ^ (3 / 2 : ℝ))⁻¹ := by
    rw [Real.mul_rpow (by norm_num) Real.pi_pos.le, mul_right_comm, ← Real.rpow_add (by norm_num),
      mul_inv, ← Real.rpow_neg Real.pi_pos.le,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, sq_rpow (by norm_num), ← Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))]
    congr 2
    dsimp [p]; ring
  rw [hpow]
  change Real.Gamma p / _ * _ = _
  rw [show (4 * Real.pi) ^ (-(3 / 2) : ℝ) *
      ((4 : ℝ) ^ p * ‖x‖ ^ (alphaExp ε - 3) * Real.Gamma p) =
      ((4 * Real.pi) ^ (-(3 / 2) : ℝ) * (4 : ℝ) ^ p) *
        ‖x‖ ^ (alphaExp ε - 3) * Real.Gamma p by ring, hc]
  rw [div_eq_mul_inv, mul_inv]
  ring

private theorem small_lattice_heat {x : Site} (hx : x ≠ 0) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    heatKernel t x ≤ (120 * Real.exp (6 * Real.exp 1)) * (siteNorm x ^ 5)⁻¹ := by
  let n := siteOneNorm x
  have hd : 0 < siteNorm x := one_pos.trans_le (DynWeight.one_le_siteNorm hx)
  have hn := siteNorm_le_siteOneNorm x
  have h₅ : siteNorm x ^ 5 ≤ 120 * Real.exp 1 ^ n := by
    rw [← Real.exp_nat_mul, mul_one]
    have h := Real.pow_div_factorial_le_exp (n : ℝ) n.cast_nonneg 5
    norm_num [Nat.factorial] at h
    exact (pow_le_pow_left₀ hd.le hn _).trans (by linarith only [h])
  refine (heatKernelBounds.2.2 t ht.le ht1 x).trans ?_
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc (6 * t) ^ n / n.factorial * siteNorm x ^ 5
      ≤ 6 ^ n / n.factorial * (120 * Real.exp 1 ^ n) := by gcongr; linarith only [ht1]
    _ = 120 * ((6 * Real.exp 1) ^ n / n.factorial) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (by positivity) n) (by norm_num)

private theorem small_continuum_heat {x : Site} (hx : x ≠ 0) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    spaceHeatKernel (√t) (siteToSpace x) ≤
      (384 * (4 * Real.pi) ^ (-(3 / 2) : ℝ)) * (siteNorm x ^ 5)⁻¹ := by
  let d := siteNorm x
  have hd := DynWeight.one_le_siteNorm hx
  have hd0 : 0 < d := one_pos.trans_le hd
  have hh := Real.pow_div_factorial_le_exp (d ^ 2 / (4 * t)) (by positivity) 3
  norm_num [Nat.factorial] at hh
  have hExp : Real.exp (-(d ^ 2 / (4 * t))) ≤ 384 * t ^ 3 / d ^ 6 := by
    rw [Real.exp_neg]
    refine (inv_anti₀ (by positivity) hh).trans_eq ?_
    field_simp
    ring
  have htPow : t ^ (-(3 / 2) : ℝ) * t ^ 3 ≤ 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ht]
    exact Real.rpow_le_one ht.le ht1 (by norm_num)
  rw [spaceHeatKernel, Real.sq_sqrt ht.le, Real.mul_rpow (by positivity) ht.le]
  change ((4 * Real.pi) ^ (-(3 / 2) : ℝ) * t ^ (-(3 / 2) : ℝ)) *
      Real.exp (-(d ^ 2 / (4 * t))) ≤ _
  calc _ ≤ (4 * Real.pi) ^ (-(3 / 2) : ℝ) * t ^ (-(3 / 2) : ℝ) * (384 * t ^ 3 / d ^ 6) := by gcongr
    _ = (384 * (4 * Real.pi) ^ (-(3 / 2) : ℝ)) * (t ^ (-(3 / 2) : ℝ) * t ^ 3) * (d ^ 6)⁻¹ := by ring
    _ ≤ _ := by
      have hpow : (d ^ 6)⁻¹ ≤ (d ^ 5)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ hd (by decide))
      exact mul_le_mul
        (mul_le_of_le_one_right (by positivity) htPow) hpow (by positivity) (by positivity)

private theorem large_heat_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ x : Site, x ≠ 0 →
      |heatKernel t x - spaceHeatKernel (√t) (siteToSpace x)| ≤ C * (siteNorm x ^ 5)⁻¹ ∧
      |heatKernel t x - spaceHeatKernel (√t) (siteToSpace x)| ≤ C * t ^ (-(5 / 2) : ℝ) := by
  obtain ⟨C, hC⟩ := latticeLocalLimit
  refine ⟨|C|, abs_nonneg _, fun t ht x hx => ?_⟩
  have ht0 : 0 < t := by linarith
  have hs := Real.sqrt_pos.mpr ht0
  have hd := one_pos.trans_le (DynWeight.one_le_siteNorm hx)
  have h := hC (√t) (Real.one_le_sqrt.mpr ht) x
  rw [smoothingKernel, Real.sq_sqrt ht0.le] at h
  have hp (s : ℝ) (hs : 0 ≤ s) : s ^ (-5 : ℝ) = (s ^ 5)⁻¹ := by
    rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs, Real.rpow_natCast]
  rw [hp _ hs.le, hp _ (by positivity), mul_assoc, ← mul_inv, ← mul_pow, mul_add, mul_one,
    mul_div_cancel₀ _ hs.ne'] at h
  have hh := h.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
    (show 0 ≤ ((√t + siteNorm x) ^ 5)⁻¹ by positivity))
  refine ⟨hh.trans ?_, hh.trans ?_⟩
  · exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
      (pow_le_pow_left₀ hd.le (le_add_of_nonneg_left hs.le) 5)) (abs_nonneg _)
  · have hpow : t ^ (-(5 / 2) : ℝ) = (√t ^ 5)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le, ← Real.rpow_neg ht0.le]
      norm_num
    rw [hpow]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
      (pow_le_pow_left₀ hs.le (le_add_of_nonneg_right hd.le) 5)) (abs_nonneg _)

private theorem integral_heat_error {β d C : ℝ} (hβ : 3 / 4 ≤ β) (hβ1 : β ≤ 1)
    (hd : 1 ≤ d) (hC : 0 ≤ C) {f : ℝ → ℝ}
    (hi : IntegrableOn (fun t : ℝ => t ^ (β - 1) * f t) (Ioi 0))
    (hf : ∀ t, 0 < t → t ≤ d ^ 2 → f t ≤ C * (d ^ 5)⁻¹)
    (hf' : ∀ t, d ^ 2 < t → f t ≤ C * t ^ (-(5 / 2) : ℝ)) :
    ∫ t in Ioi 0, t ^ (β - 1) * f t ≤ 3 * C * d ^ (2 * β - 5) := by
  have hd0 : 0 < d := by linarith
  have hd2 : 0 < d ^ 2 := by positivity
  have h₀ : IntegrableOn (fun t : ℝ => (C * (d ^ 5)⁻¹) * t ^ (β - 1)) (Ioc 0 (d ^ 2)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hd2.le).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
  have hfar : IntegrableOn (fun t : ℝ => C * t ^ (β - 1 - 5 / 2)) (Ioi (d ^ 2)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hd2).const_mul C
  have hhead := setIntegral_mono_on (hi.mono_set Ioc_subset_Ioi_self) h₀ measurableSet_Ioc
    (fun t ht => by
      rw [mul_comm (C * (d ^ 5)⁻¹)]
      exact mul_le_mul_of_nonneg_left (hf t ht.1 ht.2) (Real.rpow_nonneg ht.1.le _))
  have htail := setIntegral_mono_on (hi.mono_set (Ioi_subset_Ioi hd2.le)) hfar measurableSet_Ioi
    (fun t ht => by
      have ht0 := hd2.trans ht
      rw [show β - 1 - 5 / 2 = (β - 1) + -(5 / 2) by ring, Real.rpow_add ht0, ← mul_assoc, mul_comm C, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hf' t ht) (Real.rpow_nonneg ht0.le _))
  rw [integral_const_mul,
    ← intervalIntegral.integral_of_le (f := fun t => t ^ (β - 1)) hd2.le, integral_rpow (Or.inl (by linarith)),
    sub_add_cancel, Real.zero_rpow (by linarith : β ≠ 0), sub_zero, sq_rpow hd0] at hhead
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hd2, sq_rpow hd0,
    show 2 * (β - 1 - 5 / 2 + 1) = 2 * β - 5 by ring] at htail
  have hP : 0 ≤ d ^ (2 * β - 5) := by positivity
  have hH : C * (d ^ 5)⁻¹ * (d ^ (2 * β) / β) ≤ 2 * C * d ^ (2 * β - 5) := by
    rw [show C * (d ^ 5)⁻¹ * (d ^ (2 * β) / β) =
        C * ((d ^ 5)⁻¹ * d ^ (2 * β)) / β by ring,
      ← Real.rpow_natCast, ← Real.rpow_neg hd0.le, ← Real.rpow_add hd0,
      show -((5 : ℕ) : ℝ) + 2 * β = 2 * β - 5 by norm_num; ring,
      div_le_iff₀ (by linarith : 0 < β)]
    nlinarith only [mul_nonneg hC hP, mul_nonneg (mul_nonneg hC hP) (show 0 ≤ 2 * β - 1 by linarith)]
  have hT : C * (-d ^ (2 * β - 5) / (β - 1 - 5 / 2 + 1)) ≤ C * d ^ (2 * β - 5) := by
    rw [neg_div, ← div_neg, ← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith only [mul_nonneg (mul_nonneg hC hP) (show 0 ≤ 3 / 2 - β by linarith)]
  rw [← Ioc_union_Ioi_eq_Ioi hd2.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hd2.le))]
  linarith only [hhead.trans hH, htail.trans hT]

/-- Green-function asymptotics with an absolute constant (paper, e.scal.riesz, line 3867). -/
public theorem greenKernelAsymptotics : GreenKernelAsymptotics.Stmt := by
  obtain ⟨L, hL, hlarge⟩ := large_heat_error
  obtain ⟨m, hm, _, _, hΓ⟩ := exists_Gamma_bounds
  let C := L + (120 * Real.exp (6 * Real.exp 1) + 384 * (4 * Real.pi) ^ (-(3 / 2) : ℝ))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hLC : L ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨m⁻¹ * (3 * C), fun ε hε hε1 x hx => ?_⟩
  let β := alphaExp ε / 2
  let d := siteNorm x
  have hβ : 3 / 4 ≤ β := by dsimp [β, alphaExp]; linarith
  have hβ1 : β ≤ 1 := by dsimp [β, alphaExp]; linarith
  have hβ0 : 0 < β := by linarith
  have hd : 1 ≤ d := DynWeight.one_le_siteNorm hx
  have hd0 : 0 < d := one_pos.trans_le hd
  obtain ⟨hi, hgreen⟩ := greenSubordination ε hε hε1 x
  have hα : alphaExp ε < 3 := by unfold alphaExp; linarith
  obtain ⟨hj, hriesz⟩ := riesz_heat_integral ε hα (x := siteToSpace x) hd0
  let f (t : ℝ) := heatKernel t x - spaceHeatKernel (√t) (siteToSpace x)
  have hi' : IntegrableOn (fun t : ℝ => t ^ (β - 1) * f t) (Ioi 0) := by
    exact (hi.sub hj).congr_fun (fun _ _ => by simp only [f, Pi.sub_apply, mul_sub, β]) measurableSet_Ioi
  have habs : IntegrableOn (fun t : ℝ => t ^ (β - 1) * |f t|) (Ioi 0) := by
    refine hi'.abs.congr ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    dsimp only
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (le_of_lt ht) _)]
  rw [hgreen, hriesz, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (Real.Gamma_pos_of_pos hβ0)),
    ← integral_sub hi hj]
  simp_rw [← mul_sub]
  have hbound := integral_heat_error hβ hβ1 hd hC habs
    (fun t ht _ => by
      rcases le_total 1 t with h1 | h1
      · exact ((hlarge t h1 x hx).1).trans (mul_le_mul_of_nonneg_right hLC (by positivity))
      · refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (Kernels.heatKernel_nonneg ht.le x), abs_of_nonneg (spaceHeatKernel_nonneg _ _)]
        have h := add_le_add (small_lattice_heat hx ht h1) (small_continuum_heat hx ht h1)
        refine h.trans ?_
        rw [← add_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_add_of_nonneg_left hL)
    (fun t ht => ((hlarge t (le_trans (one_le_pow₀ hd) ht.le) x hx).2).trans
      (mul_le_mul_of_nonneg_right hLC (Real.rpow_nonneg ((zero_le_one.trans (one_le_pow₀ hd)).trans ht.le) _)))
  have hnorm : |∫ t in Ioi (0 : ℝ), t ^ (β - 1) * f t| ≤
      ∫ t in Ioi (0 : ℝ), t ^ (β - 1) * |f t| := by
    refine abs_integral_le_integral_abs.trans_eq (setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_)
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (le_of_lt ht) _)]
  have hg := (hΓ β ⟨by linarith, hβ1⟩).1
  have hp := Real.Gamma_pos_of_pos hβ0
  change (Real.Gamma β)⁻¹ * |∫ t in Ioi (0 : ℝ), t ^ (β - 1) * f t| ≤ _
  refine (mul_le_mul (inv_anti₀ hm hg) (hnorm.trans hbound) (abs_nonneg _) (by positivity)).trans_eq ?_
  dsimp only [β, d]
  rw [show 2 * (alphaExp ε / 2) - 5 = alphaExp ε - 5 by ring]
  ring

end Phi44Eps.Proofs
