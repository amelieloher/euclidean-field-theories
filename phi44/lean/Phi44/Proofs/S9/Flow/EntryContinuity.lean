module

public import Phi44.Defs.S7.FirstEnergy
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Continuity of the level-zero quartic jet

For positive bare coupling, all the one-site tilted moments vary
continuously in the bare mass and observation. Differentiating the
logarithm of the normalizer gives the fourth derivative used in
paper line 2936.
-/

open Filter MeasureTheory
open scoped Topology

namespace Phi44.Proofs

private noncomputable def exponent (g mass u s : ℝ) :=
  -32 * s ^ 2 - mass / 2 * s ^ 2 - g / 4 * s ^ 4 + 64 * u * s

private noncomputable def Z (g : ℝ) (k : ℕ) (mass u : ℝ) :=
  ∫ s : ℝ, (64 * s) ^ k * Real.exp (exponent g mass u s)

private noncomputable def majorant (g M U : ℝ) (k : ℕ) (s : ℝ) :=
  64 ^ k * Real.exp (((M / 2 + 2) ^ 2 / g) + (64 * U) ^ 2 / 4) *
    (|s| ^ k * Real.exp (-(s ^ 2)))

private theorem majorant_integrable (g M U : ℝ) (k : ℕ) :
    Integrable (majorant g M U k) := by
  have hh := integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
    (s := (k : ℝ)) ((by norm_num : (-1 : ℝ) < 0).trans_le (Nat.cast_nonneg k))
  have hi : Integrable (fun s : ℝ => |s| ^ k * Real.exp (-(s ^ 2))) := by
    simpa only [Real.rpow_natCast, neg_one_mul, abs_mul, abs_pow, abs_of_nonneg (Real.exp_nonneg _)]
      using hh.abs
  exact hi.const_mul _

private theorem norm_integrand_le {g M U mass u : ℝ} (hg : 0 < g)
    (hM : |mass| ≤ M) (hU : |u| ≤ U) (k : ℕ) (s : ℝ) :
    ‖(64 * s) ^ k * Real.exp (exponent g mass u s)‖ ≤ majorant g M U k s := by
  have hmass : -mass ≤ M := (neg_le_abs _).trans hM
  have hu : 64 * u * s ≤ 64 * U * |s| := by
    calc
      _ ≤ |64 * u * s| := le_abs_self _
      _ = 64 * |u| * |s| := by rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 64)]
      _ ≤ _ := by gcongr
  have hlin : 64 * U * |s| ≤ s ^ 2 + (64 * U) ^ 2 / 4 := by
    nlinarith only [sq_nonneg (|s| - 64 * U / 2), sq_abs s]
  let a := M / 2 + 2
  have hquart : a * s ^ 2 - g / 4 * s ^ 4 ≤ a ^ 2 / g := by
    have hh := mul_nonneg (show 0 ≤ g / 4 by positivity) (sq_nonneg (s ^ 2 - 2 * a / g))
    field_simp [hg.ne'] at hh ⊢
    nlinarith only [hh]
  have hExp : exponent g mass u s ≤ a ^ 2 / g + (64 * U) ^ 2 / 4 - s ^ 2 := by
    unfold exponent a at *
    nlinarith only [hquart, hu, hlin, mul_le_mul_of_nonneg_right hmass (sq_nonneg s), sq_nonneg s]
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 64),
    abs_of_nonneg (Real.exp_nonneg _), mul_pow]
  calc
    _ ≤ (64 ^ k * |s| ^ k) * Real.exp (a ^ 2 / g + (64 * U) ^ 2 / 4 - s ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by positivity)
    _ = _ := by
      unfold majorant a
      rw [sub_eq_add_neg, Real.exp_add]
      ring

private theorem Z_integrable {g : ℝ} (hg : 0 < g) (k : ℕ) (mass u : ℝ) :
    Integrable (fun s : ℝ => (64 * s) ^ k * Real.exp (exponent g mass u s)) :=
  (majorant_integrable g |mass| |u| k).mono'
    (by unfold exponent; fun_prop)
    (ae_of_all _ fun s => norm_integrand_le hg le_rfl le_rfl k s)

private theorem Z_pos {g : ℝ} (hg : 0 < g) (mass u : ℝ) : 0 < Z g 0 mass u := by
  simpa only [Z, pow_zero, one_mul] using
    (integral_exp_pos (show Integrable (fun s : ℝ => Real.exp (exponent g mass u s)) by
      simpa only [pow_zero, one_mul] using Z_integrable hg 0 mass u))

private theorem Z_continuous {g : ℝ} (hg : 0 < g) (k : ℕ) :
    Continuous (fun p : ℝ × ℝ => Z g k p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  apply continuousAt_of_dominated
    (bound := majorant g (|p.1| + 1) (|p.2| + 1) k)
  · exact .of_forall fun q => (Z_integrable hg k q.1 q.2).aestronglyMeasurable
  · have hh (i : ℝ) : Set.Ioo (- (|i| + 1)) (|i| + 1) ∈ 𝓝 i :=
      Ioo_mem_nhds (by linarith only [neg_le_abs i]) (by linarith only [le_abs_self i])
    filter_upwards [continuous_fst.continuousAt.eventually (hh p.1),
      continuous_snd.continuousAt.eventually (hh p.2)] with q hq₁ hq₂
    exact ae_of_all _ fun s => norm_integrand_le hg (abs_lt.mpr hq₁).le (abs_lt.mpr hq₂).le k s
  · exact majorant_integrable ..
  · exact ae_of_all _ fun s => (show Continuous (fun q : ℝ × ℝ =>
      (64 * s) ^ k * Real.exp (exponent g q.1 q.2 s)) by unfold exponent; fun_prop).continuousAt

private theorem Z_deriv {g : ℝ} (hg : 0 < g) (k : ℕ) (mass u : ℝ) :
    HasDerivAt (Z g k mass) (Z g (k + 1) mass u) u := by
  have hneigh : Set.Ioo (- (|u| + 1)) (|u| + 1) ∈ 𝓝 u :=
    Ioo_mem_nhds (by linarith only [neg_le_abs u]) (by linarith only [le_abs_self u])
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u s => (64 * s) ^ k * Real.exp (exponent g mass u s))
    (F' := fun u s => (64 * s) ^ (k + 1) * Real.exp (exponent g mass u s))
    hneigh (.of_forall fun u => (Z_integrable hg k mass u).aestronglyMeasurable)
    (Z_integrable hg k mass u) (Z_integrable hg (k + 1) mass u).aestronglyMeasurable
    (ae_of_all _ fun s v hv => norm_integrand_le hg le_rfl (abs_lt.mpr hv).le (k + 1) s)
    (majorant_integrable g |mass| (|u| + 1) (k + 1)) ?_).2
  exact ae_of_all _ fun s u _ => by
    have h := ((((hasDerivAt_id u).const_mul (64 * s)).const_add
      (-32 * s ^ 2 - mass / 2 * s ^ 2 - g / 4 * s ^ 4)).exp).const_mul ((64 * s) ^ k)
    convert h using 1
    · funext v
      congr 2
      unfold exponent
      simp only [id_eq]
      ring
    · simp only [id_eq, mul_one, pow_succ]
      change (64 * s) ^ k * (64 * s) * Real.exp (exponent g mass u s) =
        (64 * s) ^ k * (Real.exp
          (-32 * s ^ 2 - mass / 2 * s ^ 2 - g / 4 * s ^ 4 + 64 * s * u) * (64 * s))
      rw [show -32 * s ^ 2 - mass / 2 * s ^ 2 - g / 4 * s ^ 4 + 64 * s * u =
        exponent g mass u s by unfold exponent; ring]
      ring

private noncomputable def ratio (g : ℝ) (k : ℕ) (mass u : ℝ) :=
  Z g k mass u / Z g 0 mass u

private theorem ratio_deriv {g : ℝ} (hg : 0 < g) (k : ℕ) (mass u : ℝ) :
    HasDerivAt (ratio g k mass)
      (ratio g (k + 1) mass u - ratio g k mass u * ratio g 1 mass u) u := by
  have hp := (Z_pos hg mass u).ne'
  have he : HasDerivAt (ratio g k mass)
      ((Z g (k + 1) mass u * Z g 0 mass u - Z g k mass u * Z g 1 mass u) /
        Z g 0 mass u ^ 2) u :=
    (Z_deriv hg k mass u).div (Z_deriv hg 0 mass u) hp
  convert he using 1
  unfold ratio
  field_simp [hp]

private theorem potential_identity {g : ℝ} (hg : 0 < g) (mass u : ℝ) :
    singleSitePotential mass g u = 32 * u ^ 2 - Real.log (Z g 0 mass u) := by
  have he (s : ℝ) : -32 * (s - u) ^ 2 - mass / 2 * s ^ 2 - g / 4 * s ^ 4 =
      -(32 * u ^ 2) + exponent g mass u s := by unfold exponent; ring
  simp_rw [singleSitePotential, he, Real.exp_add, integral_const_mul]
  have hZ : (∫ s, Real.exp (exponent g mass u s)) = Z g 0 mass u := by simp only [Z, pow_zero, one_mul]
  rw [hZ, Real.log_mul (Real.exp_ne_zero _) (Z_pos hg mass u).ne', Real.log_exp]
  ring

private theorem potential_quartic {g : ℝ} (hg : 0 < g) (mass u : ℝ) :
    iteratedDeriv 4 (singleSitePotential mass g) u =
      -ratio g 4 mass u + 4 * ratio g 1 mass u * ratio g 3 mass u + 3 * ratio g 2 mass u ^ 2 -
        12 * ratio g 1 mass u ^ 2 * ratio g 2 mass u + 6 * ratio g 1 mass u ^ 4 := by
  let R (k : ℕ) := ratio g k mass
  have hR (k : ℕ) (v : ℝ) : HasDerivAt (R k) (R (k + 1) v - R k v * R 1 v) v :=
    ratio_deriv hg k mass v
  have h₁ : deriv (singleSitePotential mass g) = fun v => 64 * v - R 1 v := by
    funext v
    rw [show singleSitePotential mass g = _ from funext (potential_identity hg mass)]
    have hh := (((hasDerivAt_id v).pow 2).const_mul 32).sub
      ((Z_deriv hg 0 mass v).log (Z_pos hg mass v).ne')
    have hd : deriv (fun x => 32 * x ^ 2 - Real.log (Z g 0 mass x)) v = _ := hh.deriv
    rw [hd]
    simp only [id_eq, mul_one, Nat.zero_add, R, ratio]
    ring
  have h₂ : deriv (fun v => 64 * v - R 1 v) = fun v => 64 - R 2 v + R 1 v ^ 2 := by
    funext v
    have hd : deriv (fun x => 64 * x - R 1 x) v = _ :=
      (((hasDerivAt_id v).const_mul 64).sub (hR 1 v)).deriv
    rw [hd]
    ring
  have h₃ : deriv (fun v => 64 - R 2 v + R 1 v ^ 2) =
      fun v => -R 3 v + 3 * R 1 v * R 2 v - 2 * R 1 v ^ 3 := by
    funext v
    have hd : deriv (fun x => 64 - R 2 x + R 1 x ^ 2) v = _ :=
      (((hasDerivAt_const v (64 : ℝ)).sub (hR 2 v)).add ((hR 1 v).pow 2)).deriv
    rw [hd]
    ring
  have h₄ : deriv (fun v => -R 3 v + 3 * R 1 v * R 2 v - 2 * R 1 v ^ 3) =
      fun v => -R 4 v + 4 * R 1 v * R 3 v + 3 * R 2 v ^ 2 -
        12 * R 1 v ^ 2 * R 2 v + 6 * R 1 v ^ 4 := by
    funext v
    have hd : deriv (fun x => -R 3 x + 3 * R 1 x * R 2 x - 2 * R 1 x ^ 3) v = _ :=
      (((hR 3 v).neg.add (((hR 1 v).const_mul 3).mul (hR 2 v))).sub
        (((hR 1 v).pow 3).const_mul 2)).deriv
    rw [hd]
    ring
  change iteratedDeriv ((((0 + 1) + 1) + 1) + 1) (singleSitePotential mass g) u = _
  rw [iteratedDeriv_succ', h₁,
    iteratedDeriv_succ', h₂, iteratedDeriv_succ', h₃, iteratedDeriv_succ', h₄, iteratedDeriv_zero]

/-- Joint continuity in the bare mass and field of the single-site
quartic jet at positive coupling. -/
public theorem criticalFlow_entry_quartic_continuous {g : ℝ} (hg : 0 < g) :
    Continuous (fun p : ℝ × ℝ => iteratedDeriv 4 (singleSitePotential p.1 g) p.2) := by
  simp_rw [potential_quartic hg]
  have hR (k : ℕ) : Continuous (fun p : ℝ × ℝ => ratio g k p.1 p.2) :=
    (Z_continuous hg k).div (Z_continuous hg 0) fun p => (Z_pos hg p.1 p.2).ne'
  exact ((((hR 4).neg.add ((continuous_const.mul (hR 1)).mul (hR 3))).add
    (continuous_const.mul ((hR 2).pow 2))).sub
    ((continuous_const.mul ((hR 1).pow 2)).mul (hR 2))).add (continuous_const.mul ((hR 1).pow 4))

end Phi44.Proofs
