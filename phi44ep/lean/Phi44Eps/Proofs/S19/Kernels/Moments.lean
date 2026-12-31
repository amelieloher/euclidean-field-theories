module

public import Phi44Eps.Statements.S19.KernelStatements
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S19.Kernels.Lift
import Phi44Eps.Proofs.S19.Kernels.Setup
import Phi44Eps.Proofs.S19.Kernels.Sigma
import Phi44Eps.Proofs.S19.Kernels.Symbol
import Phi44Eps.Proofs.S19.Transport.Block
import Phi44Eps.Proofs.S19.Transport.Main
import Phi44Eps.Proofs.S20.Kernels.Weight
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Phi44Eps.Proofs.S8.Cutoff.ExpMoment
import Phi44Eps.Proofs.S8.Cutoff.Profile
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Lemma 19.5(iii): the exponential moments at the length `R`

Paper `paper/phi44eps.tex`, lines 8295–8310. `D_{r,R}/d_r` and `d_r G_r` have lifts to `ℤ³` (`HasLift`): the first is an integral over heat times of the heat kernel of `ℤ³`, the second is the even family of the masses `d_r G_r(x)/2` at the two
sites `±x`. So the first order in `θ` vanishes, and the bounds are `(1-ρ) + C b²ρ` and `y_r + C b²ρ` for `|θ| ≤ b/R`. Their product is at most `1 - ρ/4` for a small absolute `b`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.BlockSymbol

open Cutoff

variable {B : UpperBlock} {C₀ c₀ : ℝ}

/-! ### Elementary bounds -/

private theorem cosh_sub_one_le {x : ℝ} (hx : |x| ≤ 1) : Real.cosh x - 1 ≤ x ^ 2 := by
  have h1 : x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one x).2 hx
  have h2 := (abs_le.1 (Real.abs_exp_sub_one_le (x := x ^ 2 / 2) (by rw [abs_of_nonneg (by positivity)]; linarith))).2
  rw [abs_of_nonneg (by positivity)] at h2
  linarith [Real.cosh_le_exp_half_sq x]

private theorem cosh_sub_one_le_exp (x : ℝ) : Real.cosh x - 1 ≤ x ^ 2 * Real.exp |x| := by
  have h (y : ℝ) : Real.exp y - 1 - y ≤ y ^ 2 * Real.exp |y| := by
    have h1 := Complex.norm_exp_sub_sum_le_norm_mul_exp (y : ℂ) 2
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, div_one, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
    refine le_trans ?_ h1
    have h2 : (Complex.exp y - (1 + (y : ℂ))) = ((Real.exp y - (1 + y) : ℝ) : ℂ) := by push_cast; ring
    rw [h2, Complex.norm_real, Real.norm_eq_abs]
    exact le_trans (by linarith) (le_abs_self _)
  have h1 := h x
  have h2 := h (-x)
  rw [abs_neg, neg_sq] at h2
  rw [Real.cosh_eq]
  linarith

/-- The rate of the heat semigroup is of second order. -/
private theorem expRate_le {a : ℝ} (ha1 : a ≤ 1) {θ : Fin 3 → ℝ} (hθ : ∀ k, |θ k| ≤ a) : expRate θ ≤ 6 * a ^ 2 := by
  have h (k : Fin 3) : 2 * (Real.cosh (θ k) - 1) ≤ 2 * a ^ 2 := by
    have h1 := cosh_sub_one_le ((hθ k).trans ha1)
    have h2 : θ k ^ 2 ≤ a ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hθ k) 2
    linarith
  refine (Finset.sum_le_sum fun k _ => h k).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-! ### The lift of `D_{r,R}/d_r` -/

/-- The density of the heat times. -/
private noncomputable def density (B : UpperBlock) (t : ℝ) : ℝ := subordConst B.ε / B.d * t ^ (-1 - B.α / 2)

private theorem density_nonneg (hB : BlockFacts C₀ c₀ B) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ density B t :=
  mul_nonneg (div_nonneg (subordConst_pos hB.contractive.nonneg hB.contractive.le).le (mass_pos hB).le) (Real.rpow_nonneg ht _)

private theorem measurable_density (B : UpperBlock) : Measurable (density B) := by unfold density; fun_prop

private theorem integrableOn_density (hB : BlockFacts C₀ c₀ B) {s : ℝ} (hs : 0 < s) : IntegrableOn (density B) (Set.Ioi s) :=
  (integrableOn_Ioi_rpow_of_lt (by linarith [(alpha_mem hB).1]) hs).const_mul _

private theorem sq_le_sq (hB : BlockFacts C₀ c₀ B) : B.r ^ 2 ≤ B.R ^ 2 := pow_le_pow_left₀ hB.contractive.pos.le hB.contractive.lt.le 2

private theorem integrableOn_heat (hB : BlockFacts C₀ c₀ B) {s : ℝ} (hs : 0 < s) (x : TorusSite B.N) : IntegrableOn (fun t => density B t * torusHeatKernel B.N t x) (Set.Ioi s) := by
  have hc : Continuous fun t => torusHeatKernel B.N t x := by
    unfold torusHeatKernel torusLaplaceKernel
    fun_prop
  refine (integrableOn_density hB hs).mono' ((measurable_density B).mul hc.measurable).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_))
  have ht0 : 0 ≤ t := (hs.trans ht).le
  have h1 : torusHeatKernel B.N t x ≤ 1 := by
    rw [← Kernels.sum_torusHeatKernel B.N t]
    exact single_le_sum (f := fun y => torusHeatKernel B.N t y) (fun y _ => Kernels.torusHeatKernel_nonneg B.N ht0 y) (mem_univ x)
  rw [Real.norm_of_nonneg (mul_nonneg (density_nonneg hB ht0) (Kernels.torusHeatKernel_nonneg B.N ht0 x))]
  exact mul_le_of_le_one_right (density_nonneg hB ht0) h1

private theorem D_div_eq (hB : BlockFacts C₀ c₀ B) (x : TorusSite B.N) : B.D x 0 / B.d = ∫ t in Set.Ioc (B.r ^ 2) (B.R ^ 2), density B t * torusHeatKernel B.N t x := by
  have hr := hB.contractive.pos
  have hR := hr.trans hB.contractive.lt
  have h1 (s : ℝ) : torusCutKernel B.N B.ε s x / B.d = ∫ t in Set.Ioi (s ^ 2), density B t * torusHeatKernel B.N t x := by
    rw [torusCutKernel, mul_div_right_comm, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [density, UpperBlock.α]
    ring
  change torusWindowKernel B.N B.ε B.r (.ofReal B.R) (x - 0) / B.d = _
  rw [sub_zero, torusWindowKernel_ofReal B.N B.ε B.r hR, sub_div, h1, h1, intervalIntegral.integral_Ioi_sub_Ioi (integrableOn_heat hB (pow_pos hr 2) x) (sq_le_sq hB),
    intervalIntegral.integral_of_le (sq_le_sq hB)]

/-- The heat kernel of the torus is the projection of that of `ℤ³`. -/
private theorem heat_project {N : ℕ} [NeZero N] {t : ℝ} (ht : 0 ≤ t) (φ : TorusSite N → ℝ≥0∞) :
    ∑' z, ENNReal.ofReal (heatKernel t z) * φ (torusProj N z) = ∑ x, ENNReal.ofReal (torusHeatKernel N t x) * φ x := by
  have h1 (x : TorusSite N) : ENNReal.ofReal (torusHeatKernel N t x) = ∑' z, ENNReal.ofReal (if torusProj N z = x then heatKernel t z else 0) := by
    have h2 := Kernels.hasSum_torusHeatKernel N ht x
    rw [← h2.tsum_eq]
    exact ENNReal.ofReal_tsum_of_nonneg (fun z => by split_ifs; exacts [Kernels.heatKernel_nonneg ht z, le_rfl]) h2.summable
  simp only [h1, ← ENNReal.tsum_mul_right]
  rw [← tsum_fintype (L := .unconditional _), ENNReal.tsum_comm]
  refine tsum_congr fun z => ?_
  rw [tsum_fintype, Finset.sum_eq_single (torusProj N z)]
  · rw [ite_eq_left rfl]
  · intro x _ hx
    rw [ite_eq_right (Ne.symm hx), ENNReal.ofReal_zero, zero_mul]
  · exact fun h => absurd (mem_univ _) h

/-- The time integral of the exponential moments. -/
private theorem time_integral_le (hB : BlockFacts C₀ c₀ B) {κ : ℝ} (hκ : 0 ≤ κ) :
    IntegrableOn (fun t => density B t * (1 + 2 * (t * κ))) (Set.Ioc (B.r ^ 2) (B.R ^ 2)) ∧
    ∫ t in Set.Ioc (B.r ^ 2) (B.R ^ 2), density B t * (1 + 2 * (t * κ)) ≤ (1 - B.ρ) + 8 * κ * B.R ^ 2 * B.ρ := by
  have hr := hB.contractive.pos
  have hR := hr.trans hB.contractive.lt
  have hd := mass_pos hB
  have hr2 : 0 < B.r ^ 2 := pow_pos hr 2
  obtain ⟨a1, a2⟩ := alpha_mem hB
  have hc := subordConst_pos hB.contractive.nonneg hB.contractive.le
  have i1 : IntegrableOn (density B) (Set.Ioc (B.r ^ 2) (B.R ^ 2)) := (integrableOn_density hB hr2).mono_set Set.Ioc_subset_Ioi_self
  have i2' : IntervalIntegrable (fun t : ℝ => t ^ (-(B.α / 2))) volume (B.r ^ 2) (B.R ^ 2) := intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have i2 : IntegrableOn (fun t : ℝ => 2 * κ * (subordConst B.ε / B.d) * t ^ (-(B.α / 2))) (Set.Ioc (B.r ^ 2) (B.R ^ 2)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (sq_le_sq hB)).1 i2').const_mul _
  have e : Set.EqOn (fun t => density B t * (1 + 2 * (t * κ))) (fun t => density B t + 2 * κ * (subordConst B.ε / B.d) * t ^ (-(B.α / 2))) (Set.Ioc (B.r ^ 2) (B.R ^ 2)) := fun t ht => by
    have ht0 : 0 < t := hr2.trans ht.1
    have h1 : t ^ (-(B.α / 2)) = t * t ^ (-1 - B.α / 2) := by
      rw [← Real.rpow_one_add' ht0.le (by linarith)]
      congr 1
      ring
    simp only [density, h1]
    ring
  refine ⟨(i1.add i2).congr_fun (fun t ht => (e ht).symm) measurableSet_Ioc, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc e, integral_add i1 i2, integral_const_mul, ← intervalIntegral.integral_of_le (sq_le_sq hB), ← intervalIntegral.integral_of_le (sq_le_sq hB)]
  have h1 : ∫ t in (B.r ^ 2)..(B.R ^ 2), density B t = 1 - B.ρ := by
    have h2 := window_mult hB le_rfl
    simp only [mul_zero, Real.exp_zero, one_mul] at h2
    rw [(mult_zero hB).1, (mult_zero hB).2] at h2
    simp only [density]
    rw [intervalIntegral.integral_const_mul, div_mul_eq_mul_div, h2]
    field_simp
  have h2 : ∫ t in (B.r ^ 2)..(B.R ^ 2), t ^ (-(B.α / 2)) ≤ B.R ^ (2 - B.α) / (1 - B.α / 2) := by
    rw [integral_rpow (Or.inl (by linarith)), show -(B.α / 2) + 1 = 1 - B.α / 2 by ring]
    have h3 : (B.R ^ 2) ^ (1 - B.α / 2) = B.R ^ (2 - B.α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
      congr 1
      push_cast
      ring
    rw [h3]
    exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg hr2.le _)) (by linarith)
  have h3 : subordConst B.ε / B.d = B.α / 2 * B.r ^ B.α := by
    have hΓ : 0 < Real.Gamma (1 - alphaExp B.ε / 2) := Real.Gamma_pos_of_pos (by change B.α ≤ 8 / 5 at a2; unfold UpperBlock.α at a2; linarith)
    have hp : 0 < B.r ^ alphaExp B.ε := Real.rpow_pos_of_pos hr _
    simp only [subordConst, UpperBlock.d, cutMass, UpperBlock.α, Real.rpow_neg hr.le]
    rw [div_div_div_cancel_right₀ hΓ.ne', div_inv_eq_mul]
  have h4 : B.r ^ B.α * B.R ^ (2 - B.α) = B.R ^ 2 * B.ρ := by
    have hp : 0 < B.R ^ B.α := Real.rpow_pos_of_pos hR _
    rw [hB.rho_eq, Real.div_rpow hr.le hR.le, Real.rpow_sub hR, Real.rpow_two]
    field_simp
  have h5 : B.α / 2 / (1 - B.α / 2) ≤ 4 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hρ := rho_pos hB
  rw [h1]
  refine add_le_add_right ?_ _
  calc 2 * κ * (subordConst B.ε / B.d) * ∫ t in (B.r ^ 2)..(B.R ^ 2), t ^ (-(B.α / 2)) ≤ 2 * κ * (subordConst B.ε / B.d) * (B.R ^ (2 - B.α) / (1 - B.α / 2)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 * κ * (B.α / 2 / (1 - B.α / 2)) * (B.r ^ B.α * B.R ^ (2 - B.α)) := by rw [h3]; ring
    _ ≤ 2 * κ * 4 * (B.r ^ B.α * B.R ^ (2 - B.α)) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (by positivity)) (by positivity)
    _ = _ := by rw [h4]; ring

private theorem hasLift_D (hB : BlockFacts C₀ c₀ B) {a : ℝ} (ha1 : a ≤ 1) (ha : 6 * (a * B.R) ^ 2 ≤ 1) :
    HasLift a (fun x => ENNReal.ofReal (B.D x 0 / B.d)) (.ofReal ((1 - B.ρ) + 48 * (a * B.R) ^ 2 * B.ρ)) := by
  have hr2 : 0 < B.r ^ 2 := pow_pos hB.contractive.pos 2
  have hK : Measurable fun t => ENNReal.ofReal (density B t) := (measurable_density B).ennreal_ofReal
  have hp (z : Site) : Measurable fun t => ENNReal.ofReal (heatKernel t z) := (Kernels.continuous_heatKernel z).measurable.ennreal_ofReal
  have hD (x : TorusSite B.N) : ENNReal.ofReal (B.D x 0 / B.d) = ∫⁻ t in Set.Ioc (B.r ^ 2) (B.R ^ 2), ENNReal.ofReal (density B t) * ENNReal.ofReal (torusHeatKernel B.N t x) := by
    rw [D_div_eq hB, ofReal_integral_eq_lintegral_ofReal ((integrableOn_heat hB hr2 x).mono_set Set.Ioc_subset_Ioi_self)]
    · refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      exact ENNReal.ofReal_mul (density_nonneg hB (hr2.trans ht.1).le)
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun t ht => ?_)
      exact mul_nonneg (density_nonneg hB (hr2.trans ht.1).le) (Kernels.torusHeatKernel_nonneg B.N (hr2.trans ht.1).le x)
  have hP (x : TorusSite B.N) : Measurable fun t => ENNReal.ofReal (torusHeatKernel B.N t x) := by
    refine Measurable.ennreal_ofReal (Continuous.measurable ?_)
    unfold torusHeatKernel torusLaplaceKernel
    fun_prop
  have m1 (z : Site) (c : ℝ≥0∞) : Measurable fun t => ENNReal.ofReal (density B t) * (ENNReal.ofReal (heatKernel t z) * c) := hK.mul ((hp z).mul_const c)
  have m2 (z : Site) : Measurable fun t => ENNReal.ofReal (density B t) * ENNReal.ofReal (heatKernel t z) := hK.mul (hp z)
  have m3 (x : TorusSite B.N) (c : ℝ≥0∞) : Measurable fun t => ENNReal.ofReal (density B t) * (ENNReal.ofReal (torusHeatKernel B.N t x) * c) := hK.mul ((hP x).mul_const c)
  have m4 (x : TorusSite B.N) : Measurable fun t => ENNReal.ofReal (density B t) * ENNReal.ofReal (torusHeatKernel B.N t x) := hK.mul (hP x)
  have swap (ψ : Site → ℝ≥0∞) : ∑' z, (∫⁻ t in Set.Ioc (B.r ^ 2) (B.R ^ 2), ENNReal.ofReal (density B t) * ENNReal.ofReal (heatKernel t z)) * ψ z =
      ∫⁻ t in Set.Ioc (B.r ^ 2) (B.R ^ 2), ENNReal.ofReal (density B t) * ∑' z, ENNReal.ofReal (heatKernel t z) * ψ z := by
    simp only [← ENNReal.tsum_mul_left]
    rw [lintegral_tsum fun z => (m1 z (ψ z)).aemeasurable]
    refine tsum_congr fun z => ?_
    rw [← lintegral_mul_const _ (m2 z)]
    simp only [mul_assoc]
  refine ⟨Site, fun z => ∫⁻ t in Set.Ioc (B.r ^ 2) (B.R ^ 2), ENNReal.ofReal (density B t) * ENNReal.ofReal (heatKernel t z), id, fun φ => ?_, fun θ hθ => ?_⟩
  · simp only [id_eq]
    rw [swap fun z => φ (torusProj B.N z)]
    calc ∑ x, ENNReal.ofReal (B.D x 0 / B.d) * φ x
        = ∑ x, ∫⁻ t in Set.Ioc (B.r ^ 2) (B.R ^ 2), ENNReal.ofReal (density B t) * (ENNReal.ofReal (torusHeatKernel B.N t x) * φ x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hD, ← lintegral_mul_const _ (m4 x)]
          simp only [mul_assoc]
      _ = ∫⁻ t in Set.Ioc (B.r ^ 2) (B.R ^ 2), ENNReal.ofReal (density B t) * ∑ x, ENNReal.ofReal (torusHeatKernel B.N t x) * φ x := by
          rw [← lintegral_finsetSum _ fun x _ => m3 x (φ x)]
          simp only [Finset.mul_sum]
      _ = _ := setLIntegral_congr_fun measurableSet_Ioc fun t ht => by rw [heat_project (hr2.trans ht.1).le φ]
  · simp only [id_eq]
    rw [swap fun z => ENNReal.ofReal (expWeight θ z)]
    have hκ := expRate_nonneg θ
    have hκ1 := expRate_le ha1 hθ
    obtain ⟨h1, h2⟩ := time_integral_le hB hκ
    calc ∫⁻ t in Set.Ioc (B.r ^ 2) (B.R ^ 2), ENNReal.ofReal (density B t) * ∑' z, ENNReal.ofReal (heatKernel t z) * ENNReal.ofReal (expWeight θ z)
        ≤ ∫⁻ t in Set.Ioc (B.r ^ 2) (B.R ^ 2), ENNReal.ofReal (density B t * (1 + 2 * (t * expRate θ))) := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
          have ht0 : 0 ≤ t := (hr2.trans ht.1).le
          have h3 := hasSum_heatKernel_mul_expWeight ht0 θ
          have h4 : ∑' z, ENNReal.ofReal (heatKernel t z) * ENNReal.ofReal (expWeight θ z) = ENNReal.ofReal (Real.exp (t * expRate θ)) := by
            rw [← h3.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (Kernels.heatKernel_nonneg ht0 z) (expWeight_nonneg θ z)) h3.summable]
            exact tsum_congr fun z => (ENNReal.ofReal_mul (Kernels.heatKernel_nonneg ht0 z)).symm
          rw [h4, ENNReal.ofReal_mul (density_nonneg hB ht0)]
          refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
          have h5 : t * expRate θ ≤ 1 := by
            calc t * expRate θ ≤ B.R ^ 2 * (6 * a ^ 2) := mul_le_mul ht.2 hκ1 hκ (sq_nonneg _)
              _ = 6 * (a * B.R) ^ 2 := by ring
              _ ≤ 1 := ha
          have h6 := (abs_le.1 (Real.abs_exp_sub_one_le (x := t * expRate θ) (by rwa [abs_of_nonneg (by positivity)]))).2
          rw [abs_of_nonneg (by positivity)] at h6
          linarith
      _ = ENNReal.ofReal (∫ t in Set.Ioc (B.r ^ 2) (B.R ^ 2), density B t * (1 + 2 * (t * expRate θ))) := by
          refine (ofReal_integral_eq_lintegral_ofReal h1 ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun t ht => ?_))).symm
          have ht0 : 0 ≤ t := (hr2.trans ht.1).le
          exact mul_nonneg (density_nonneg hB ht0) (by positivity)
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal (h2.trans (add_le_add_right ?_ _))
          calc 8 * expRate θ * B.R ^ 2 * B.ρ ≤ 8 * (6 * a ^ 2) * B.R ^ 2 * B.ρ := by
                have := rho_pos hB
                gcongr
            _ = _ := by ring

/-! ### The lift of `d_r G_r` -/

/-- The weight `cosh(θ·x)` for a small `θ`. -/
private theorem cosh_moment_le (hB : BlockFacts C₀ c₀ B) (hc₀ : 0 < c₀) {a : ℝ} (ha0 : 0 ≤ a) (ha : 6 * (a * B.R) ≤ c₀) {θ : Fin 3 → ℝ} (hθ : ∀ k, |θ k| ≤ a) :
    ∑ x : TorusSite B.N, B.d * B.G 0 x 0 * Real.cosh (∑ k, θ k * (torusRep x k : ℝ)) ≤ B.y + 72 * C₀ ^ 2 / c₀ ^ 2 * (a * B.R) ^ 2 * B.ρ := by
  have hr := hB.contractive.pos
  have hR := hr.trans hB.contractive.lt
  have hd := mass_pos hB
  have hpt (x : TorusSite B.N) : Real.cosh (∑ k, θ k * (torusRep x k : ℝ)) ≤ 1 + 72 / c₀ ^ 2 * (a * B.r) ^ 2 * Real.exp (c₀ * torusNorm x / B.r) := by
    set S := ∑ k, θ k * (torusRep x k : ℝ)
    set v := torusNorm x / B.r with hv
    have hn : 0 ≤ torusNorm x := norm_nonneg _
    have hv0 : 0 ≤ v := by positivity
    have h1 : |S| ≤ 3 * (a * B.r) * v := by
      calc |S| ≤ ∑ k, |θ k * (torusRep x k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin 3, a * torusNorm x := Finset.sum_le_sum fun k _ => by
            rw [abs_mul]
            exact mul_le_mul (hθ k) (KernelBounds.abs_coord_le_siteNorm _ k) (abs_nonneg _) ha0
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hv]
            push_cast
            field_simp
    have h2 : 3 * (a * B.r) * v ≤ c₀ / 2 * v := by
      refine mul_le_mul_of_nonneg_right ?_ hv0
      have := mul_le_mul_of_nonneg_left hB.contractive.lt.le ha0
      linarith
    have h3 : v ^ 2 ≤ 8 / c₀ ^ 2 * Real.exp (c₀ / 2 * v) := by
      have h4 := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ c₀ / 2 * v)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg hc₀.le hv0]
    have h5 : S ^ 2 ≤ (3 * (a * B.r) * v) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h6 := cosh_sub_one_le_exp S
    have h7 : S ^ 2 * Real.exp |S| ≤ 9 * (a * B.r) ^ 2 * (8 / c₀ ^ 2 * Real.exp (c₀ / 2 * v)) * Real.exp (c₀ / 2 * v) := by
      refine mul_le_mul (h5.trans ?_) (Real.exp_le_exp.2 (h1.trans h2)) (Real.exp_pos _).le (by positivity)
      calc (3 * (a * B.r) * v) ^ 2 = 9 * (a * B.r) ^ 2 * v ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
    have h8 : Real.exp (c₀ * torusNorm x / B.r) = Real.exp (c₀ / 2 * v) * Real.exp (c₀ / 2 * v) := by
      rw [← Real.exp_add, hv]
      congr 1
      ring
    rw [h8]
    calc Real.cosh S ≤ 1 + 9 * (a * B.r) ^ 2 * (8 / c₀ ^ 2 * Real.exp (c₀ / 2 * v)) * Real.exp (c₀ / 2 * v) := by linarith
      _ = _ := by ring
  have hG (x : TorusSite B.N) : 0 ≤ B.G 0 x 0 := Transport.G_nonneg hB.contractive 0 x 0
  have hC : 0 ≤ C₀ := (mul_nonneg hd.le (Real.rpow_nonneg hr.le _)).trans hB.mass_mul_le
  have hsum : B.d * ∑ x, Real.exp (c₀ * torusNorm x / B.r) * B.G 0 x 0 ≤ C₀ * C₀ := by
    calc B.d * ∑ x, Real.exp (c₀ * torusNorm x / B.r) * B.G 0 x 0 ≤ B.d * (C₀ * B.r ^ B.α) := mul_le_mul_of_nonneg_left hB.row hd.le
      _ = C₀ * (B.d * B.r ^ B.α) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hB.mass_mul_le hC
  have hratio : (a * B.r) ^ 2 ≤ (a * B.R) ^ 2 * B.ρ := by
    have t0 : 0 < B.r / B.R := div_pos hr hR
    have t1 : B.r / B.R ≤ 1 := (div_le_one hR).2 hB.contractive.lt.le
    have h1 : (B.r / B.R) ^ 2 ≤ B.ρ := by
      rw [hB.rho_eq, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge t0 t1 (by push_cast; linarith [(alpha_mem hB).2])
    calc (a * B.r) ^ 2 = (a * B.R) ^ 2 * (B.r / B.R) ^ 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  calc ∑ x : TorusSite B.N, B.d * B.G 0 x 0 * Real.cosh (∑ k, θ k * (torusRep x k : ℝ))
      ≤ ∑ x : TorusSite B.N, B.d * B.G 0 x 0 * (1 + 72 / c₀ ^ 2 * (a * B.r) ^ 2 * Real.exp (c₀ * torusNorm x / B.r)) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (mul_nonneg hd.le (hG x))
    _ = B.y + 72 / c₀ ^ 2 * (a * B.r) ^ 2 * (B.d * ∑ x, Real.exp (c₀ * torusNorm x / B.r) * B.G 0 x 0) := by
        rw [y_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ B.y + 72 / c₀ ^ 2 * ((a * B.R) ^ 2 * B.ρ) * (C₀ * C₀) := by
        have h0 : 0 ≤ B.d * ∑ x, Real.exp (c₀ * torusNorm x / B.r) * B.G 0 x 0 := mul_nonneg hd.le (Finset.sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (hG x))
        have := rho_pos hB
        gcongr
    _ = _ := by ring

private theorem hasLift_G (hB : BlockFacts C₀ c₀ B) (hc₀ : 0 < c₀) {a : ℝ} (ha0 : 0 ≤ a) (ha : 6 * (a * B.R) ≤ c₀) :
    HasLift a (fun x => ENNReal.ofReal (B.d * B.G 0 x 0)) (.ofReal (B.y + 72 * C₀ ^ 2 / c₀ ^ 2 * (a * B.R) ^ 2 * B.ρ)) := by
  have hw (x : TorusSite B.N) : 0 ≤ B.d * B.G 0 x 0 / 2 := div_nonneg (mul_nonneg (mass_pos hB).le (Transport.G_nonneg hB.contractive 0 x 0)) zero_le_two
  refine ⟨TorusSite B.N × Bool, fun i => ENNReal.ofReal (B.d * B.G 0 i.1 0 / 2), fun i => if i.2 then torusRep i.1 else -torusRep i.1, fun φ => ?_, fun θ hθ => ?_⟩
  · have hneg (x : TorusSite B.N) : torusProj B.N (-torusRep x) = -x := by
      conv_rhs => rw [← torusProj_torusRep x]
      funext k
      simp [torusProj]
    have h1 : ∑ x : TorusSite B.N, ENNReal.ofReal (B.d * B.G 0 x 0 / 2) * φ (-x) = ∑ x : TorusSite B.N, ENNReal.ofReal (B.d * B.G 0 x 0 / 2) * φ x := by
      rw [← Equiv.sum_comp (Equiv.neg (TorusSite B.N))]
      exact Finset.sum_congr rfl fun x _ => by rw [Equiv.neg_apply, neg_neg, G_even]
    rw [tsum_fintype, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, torusProj_torusRep, hneg]
    rw [Finset.sum_add_distrib, h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← add_mul, ← ENNReal.ofReal_add (hw x) (hw x), add_halves]
  · rw [tsum_fintype, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (cosh_moment_le hB hc₀ ha0 ha hθ))
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (by linarith [hw x]) (Real.cosh_pos _).le]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hE (y : Site) : 0 ≤ expWeight θ y := expWeight_nonneg θ y
    rw [← mul_add, ← ENNReal.ofReal_add (hE _) (hE _), ← ENNReal.ofReal_mul (hw x)]
    congr 1
    have h1 : expWeight θ (-torusRep x) = Real.exp (-∑ k, θ k * (torusRep x k : ℝ)) := by simp [expWeight]
    rw [h1, expWeight, Real.cosh_eq]
    ring

/-! ### The Neumann series -/

private theorem contraction_arith {ρ y t L K : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) (hy : y ≤ 2) (hy1 : (1 - ρ) * y ≤ 1 - ρ / 2) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hL : 0 ≤ L)
    (hK : K = L + 48 * (2 + L)) (htK : t * K ≤ 1 / 4) : ((1 - ρ) + 48 * t * ρ) * (y + L * t * ρ) ≤ 1 - ρ / 4 := by
  have htρ : 0 ≤ t * ρ := by positivity
  have htρ1 : t * ρ ≤ 1 := by nlinarith
  have e1 : (1 - ρ) * (L * (t * ρ)) ≤ L * (t * ρ) := mul_le_of_le_one_left (by positivity) (by linarith)
  have e2 : 48 * (t * ρ) * (y + L * (t * ρ)) ≤ 48 * (t * ρ) * (2 + L) := mul_le_mul_of_nonneg_left (add_le_add hy (mul_le_of_le_one_right hL htρ1)) (by positivity)
  have e3 : t * K * ρ ≤ 1 / 4 * ρ := mul_le_mul_of_nonneg_right htK h0.le
  rw [hK] at e3
  linarith

/-- The equation `𝒮⁻¹ = 1 + D_{r,R} G_r 𝒮⁻¹` for the column at the origin. -/
private theorem inv_eq (B : UpperBlock) (hS : IsUnit B.S.det) (x : TorusSite B.N) : B.S⁻¹ x 0 = (if x = 0 then 1 else 0) + ∑ z, (B.D * B.G 0) (x - z) 0 * B.S⁻¹ z 0 := by
  have h1 : B.S⁻¹ = 1 + B.D * B.G 0 * B.S⁻¹ := by
    have h2 := Matrix.mul_nonsing_inv _ hS
    have h3 : B.S = 1 - B.D * B.G 0 := rfl
    nth_rewrite 1 [h3] at h2
    rw [Matrix.sub_mul, Matrix.one_mul] at h2
    exact eq_add_of_sub_eq h2
  have h4 (z : TorusSite B.N) : (B.D * B.G 0) x z = (B.D * B.G 0) (x - z) 0 := by
    rw [DG_apply, Matrix.mul_apply, ← Equiv.sum_comp (Equiv.addRight z)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Equiv.coe_addRight, D_apply, G_apply, add_sub_cancel_right, sub_sub, add_comm z w]
  conv_lhs => rw [h1]
  rw [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply]
  simp only [h4]

private theorem ofReal_DG (hB : BlockFacts C₀ c₀ B) (x : TorusSite B.N) :
    ENNReal.ofReal ((B.D * B.G 0) x 0) = ∑ z, ENNReal.ofReal (B.D (x - z) 0 / B.d) * ENNReal.ofReal (B.d * B.G 0 z 0) := by
  have hd := mass_pos hB
  have hD0 := Transport.D_nonneg hB.contractive
  rw [DG_apply, ENNReal.ofReal_sum_of_nonneg fun z _ => mul_nonneg (hD0 _ 0) (Transport.G_nonneg hB.contractive 0 z 0)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← ENNReal.ofReal_mul (div_nonneg (hD0 _ 0) hd.le)]
  congr 1
  field_simp

private theorem moment_toReal {N : ℕ} [NeZero N] {f : TorusSite N → ℝ} (hf : ∀ x, 0 ≤ f x) {a M : ℝ} (hM : 0 ≤ M)
    (h : ∑ x, ENNReal.ofReal (f x) * ENNReal.ofReal (Real.exp (a * torusNorm x)) ≤ .ofReal M) : ∑ x, f x * Real.exp (a * torusNorm x) ≤ M := by
  rw [← ENNReal.ofReal_le_ofReal_iff hM, ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (hf x) (Real.exp_pos _).le]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) h
  exact ENNReal.ofReal_mul (hf x)

end BlockSymbol

open BlockSymbol in
/-- **Lemma 19.5(iii)** (`Phi44Eps.BlockKernels.partMoments.Stmt`). -/
theorem blockKernelsMoments : Phi44Eps.BlockKernels.partMoments.Stmt := by
  refine forUpperConstants_of_block fun C₀ c₀ hC₀ hc₀ => ?_
  set L := 72 * C₀ ^ 2 / c₀ ^ 2 with hL
  have hL0 : 0 ≤ L := by positivity
  set K := L + 48 * (2 + L) with hK
  have hK0 : 0 < K := by positivity
  set b := min (1 / 3) (min (c₀ / 6) (1 / (4 * K))) with hb
  have hb0 : 0 < b := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hb1 : b ≤ 1 / 3 := min_le_left _ _
  have hb2 : 6 * b ≤ c₀ := by linarith [(min_le_right (1 / 3) (min (c₀ / 6) (1 / (4 * K)))).trans (min_le_left _ _)]
  have hb3 : b ^ 2 * K ≤ 1 / 4 := by
    have h1 : b ≤ 1 / (4 * K) := (min_le_right _ _).trans (min_le_right _ _)
    calc b ^ 2 * K ≤ b * K := mul_le_mul_of_nonneg_right (by nlinarith) hK0.le
      _ ≤ 1 / (4 * K) * K := mul_le_mul_of_nonneg_right h1 hK0.le
      _ = 1 / 4 := by field_simp
  refine ⟨72, by norm_num, b, hb0, fun B hB => ?_⟩
  obtain ⟨hS, hS0, -⟩ := covarianceTransport B hB.contractive
  have hD0 := Transport.D_nonneg hB.contractive
  have hR : 0 < B.R := hB.contractive.pos.trans hB.contractive.lt
  have hR1 : 1 ≤ B.R := hB.one_le.trans hB.contractive.lt.le
  have hd := mass_pos hB
  have hρ := rho_pos hB
  have hρ1 := rho_le_one hB
  set a := b / B.R with ha
  have ha0 : 0 ≤ a := by positivity
  have haR : a * B.R = b := div_mul_cancel₀ _ hR.ne'
  have ha1 : a ≤ 1 := (div_le_self hb0.le hR1).trans (by linarith)
  have hb4 : 6 * b ^ 2 ≤ 1 := by nlinarith
  have hexp (x : TorusSite B.N) : b * torusNorm x / B.R = a * torusNorm x := by rw [ha]; ring
  have lD := hasLift_D hB ha1 (by rw [haR]; exact hb4)
  have lG := hasLift_G hB hc₀ ha0 (by rw [haR]; exact hb2)
  rw [haR] at lD lG
  refine ⟨hS, fun x y => ⟨hD0 x y, hS0 x y⟩, ?_, ?_⟩
  · simp only [hexp]
    refine moment_toReal (fun x => div_nonneg (hD0 x 0) hd.le) (by norm_num) ((lD.moment_le ha0).trans ?_)
    rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : b ^ 2 * B.ρ ≤ b ^ 2 * 1 := mul_le_mul_of_nonneg_left hρ1 (sq_nonneg _)
    linarith
  · simp only [hexp]
    have hy : B.y ≤ 2 := by
      have := hB.y_le
      have := hB.eps_le_rho
      linarith
    have hy1 : (1 - B.ρ) * B.y ≤ 1 - B.ρ / 2 := by linarith [sigma_zero hB, half_rho_le hB]
    have hq := contraction_arith hρ hρ1 hy hy1 (sq_nonneg b) (by nlinarith) hL0 hK hb3
    have h1 : 0 ≤ (1 - B.ρ) + 48 * b ^ 2 * B.ρ := add_nonneg (by linarith) (by positivity)
    have lF : HasLift a (fun x => ENNReal.ofReal ((B.D * B.G 0) x 0)) (.ofReal (1 - B.ρ / 4)) := by
      obtain ⟨ι, f, X, h2, h3⟩ := lD.conv lG
      refine ⟨ι, f, X, fun φ => ?_, fun θ hθ => (h3 θ hθ).trans ?_⟩
      · rw [← h2]
        exact Finset.sum_congr rfl fun x _ => congrArg (· * φ x) (ofReal_DG hB x)
      · rw [← ENNReal.ofReal_mul h1]
        exact ENNReal.ofReal_le_ofReal hq
    have hF0 (x : TorusSite B.N) : 0 ≤ (B.D * B.G 0) x 0 := by
      rw [DG_apply]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (hD0 _ 0) (Transport.G_nonneg hB.contractive 0 z 0)
    refine moment_toReal (fun x => hS0 x 0) (by positivity) ((lF.resolvent_moment_le ha0 (by linarith) (by linarith) (V := fun x => ENNReal.ofReal (B.S⁻¹ x 0)) (fun x => ENNReal.ofReal_ne_top) fun x => ?_).trans ?_)
    · rw [inv_eq B hS x, ENNReal.ofReal_add (by split_ifs <;> norm_num) (Finset.sum_nonneg fun z _ => mul_nonneg (hF0 _) (hS0 z 0)), ENNReal.ofReal_sum_of_nonneg fun z _ => mul_nonneg (hF0 _) (hS0 z 0)]
      congr 1
      · split_ifs <;> simp
      · exact Finset.sum_congr rfl fun z _ => ENNReal.ofReal_mul (hF0 _)
    · refine ENNReal.ofReal_le_ofReal ?_
      rw [sub_sub_cancel, div_le_div_iff₀ (by positivity) hρ]
      linarith

end Phi44Eps.Proofs
