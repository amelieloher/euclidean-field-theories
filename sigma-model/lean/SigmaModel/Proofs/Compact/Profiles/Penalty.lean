module

public import SigmaModel.Statements.Compact.Tests
public import SigmaModel.Proofs.Compact.Profiles.PenaltyBounds

/-! # CompactPenaltyProfile (P2:L891–897, L1130–1138, L1280–1290). -/

public section

open MeasureTheory Set
namespace SigmaModel
open Compact CompactProfiles

private theorem penalty_energy_eq (f : PassProfile 1 2) {s : ℝ} (hs : 0 < s) :
    (fun v : ℝ => v + penalty (fun x => 1 - f.f x) s (Real.sqrt (2 * v))) =
      fun v => ∫ x in (0 : ℝ)..v, growth (fun x => 1 - f.f x) (x / s) := by
  let w := growth (fun x => 1 - f.f x)
  have hw : Continuous (fun x => w (x / s)) :=
    (growth_smooth f).continuous.comp (by fun_prop)
  funext v
  by_cases hv : 0 ≤ v
  · have hv' : (Real.sqrt (2 * v)) ^ 2 / 2 = v := by
      rw [Real.sq_sqrt (by positivity)]
      ring
    change v + (∫ x in (0 : ℝ)..(Real.sqrt (2 * v)) ^ 2 / 2, w (x / s) - 1) = _
    rw [hv', intervalIntegral.integral_sub (hw.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, mul_one]
    ring
  · have hsq : Real.sqrt (2 * v) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
    simp only [hsq, penalty, zero_pow (by decide : 2 ≠ 0), zero_div,
      intervalIntegral.integral_same, add_zero]
    change v = ∫ x in (0 : ℝ)..v, w (x / s)
    calc
      v = ∫ _ in (0 : ℝ)..v, (1 : ℝ) := by simp
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_ge (by linarith : v ≤ 0)] at hx
        exact (growth_one f ((div_le_one hs).mpr (by linarith [hx.2]))).symm

private theorem penalty_energy_deriv_bounds (f : PassProfile 1 2) {s : ℝ} (hs : 0 < s)
    {u : ℝ} (hu : 0 ≤ u) :
    let F := fun v : ℝ => v + penalty (fun x => 1 - f.f x) s (Real.sqrt (2 * v))
    0 ≤ u * deriv (deriv F) u ∧ u * deriv (deriv F) u ≤ deriv F u / 4 := by
  let w := growth (fun x => 1 - f.f x)
  have hw : Continuous (fun x => w (x / s)) :=
    (growth_smooth f).continuous.comp (by fun_prop)
  have hd : deriv (fun v : ℝ => v + penalty (fun x => 1 - f.f x) s (Real.sqrt (2 * v))) =
      fun v => w (v / s) := by
    rw [penalty_energy_eq f hs]
    funext v
    exact (primitive_hasDerivAt isOpen_univ ordConnected_univ hw.continuousOn
      (a := 0) (x := v) (mem_univ _) (mem_univ _)).deriv
  have hd₂ : deriv (fun v => w (v / s)) u = deriv w (u / s) / s := by
    have h := ((growth_smooth f).differentiable (by simp) (u / s)).hasDerivAt
    have hdiv := (hasDerivAt_id u).div_const s
    convert (h.comp u hdiv).deriv using 1
    · rfl
    · simp
      ring
  dsimp only
  rw [hd, hd₂]
  have he : u * (deriv w (u / s) / s) = (u / s) * deriv w (u / s) := by ring
  rw [he]
  exact growth_deriv_bounds f (div_nonneg hu hs.le)

private theorem lower_threshold {cw s t : ℝ} (hcw : 0 < cw) (hs : 0 < s)
    (ht : 2 * Real.sqrt (max 2 ((2 / cw) ^ 4)) * Real.sqrt s ≤ t) :
    0 < t ∧ 2 ≤ t ^ 2 / (4 * s) ∧
      2 ≤ cw * (t ^ 2 / (4 * s)) ^ (1 / 4 : ℝ) := by
  let D := max 2 ((2 / cw) ^ 4)
  have hD : 0 < D := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have htpos : 0 < t := (show 0 < 2 * Real.sqrt D * Real.sqrt s by positivity).trans_le ht
  have ht' : (2 * Real.sqrt D * Real.sqrt s) ^ 2 ≤ t ^ 2 :=
    pow_le_pow_left₀ (by positivity) ht 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hD.le, Real.sq_sqrt hs.le] at ht'
  have hbig : D ≤ t ^ 2 / (4 * s) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * s)).mpr
    nlinarith
  have hpow : (2 / cw) ^ 4 ≤ t ^ 2 / (4 * s) := (le_max_right _ _).trans hbig
  have hpow' := Real.rpow_le_rpow (by positivity : 0 ≤ (2 / cw) ^ 4) hpow
    (by norm_num : 0 ≤ (1 / 4 : ℝ))
  have he : ((2 / cw) ^ 4) ^ (1 / 4 : ℝ) = 2 / cw := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [he] at hpow'
  refine ⟨htpos, (le_max_left _ _).trans hbig, ?_⟩
  exact (div_le_iff₀ hcw).mp hpow' |>.trans_eq (mul_comm _ _)

theorem CompactPenaltyProfile.proof : CompactPenaltyProfile.Stmt := by
  intro f
  let w := growth (fun v => 1 - f.f v)
  let cw := w 2 / (2 : ℝ) ^ (1 / 4 : ℝ)
  have hcw : 0 < cw := div_pos (Real.exp_pos _) (by positivity)
  let K := max (w 2) cw
  have hK : 0 < K := hcw.trans_le (le_max_right _ _)
  have hK₂ : w 2 ≤ K := le_max_left _ _
  have hcK : cw ≤ K := le_max_right _ _
  have hp : ∀ u ≥ 2, w u = cw * u ^ (1 / 4 : ℝ) := fun u hu => growth_power f hu
  let A := 2 * Real.sqrt (max 2 ((2 / cw) ^ 4))
  have hA : 0 < A := by
    dsimp [A]
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr ((by norm_num : (0 : ℝ) < 2).trans_le
      (le_max_left _ _)))
  let c := cw / 8 * (4 : ℝ) ^ (-1 / 4 : ℝ)
  have hc : 0 < c := by dsimp [c]; positivity
  let C := 1 + K
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨c, C, A, cw, hc, hC, hA, hcw, growth_smooth f, ?_, hp, ?_⟩
  · intro u hu
    have hb := growth_sub_bound f K cw hK hK₂ hcK hp hu
    have hder := growth_deriv_bounds f hu
    refine ⟨growth_ge_one f hu, ?_, hder.1, hder.2⟩
    change w u ≤ (1 + K) * (1 + u ^ (1 / 4 : ℝ))
    nlinarith [Real.rpow_nonneg hu (1 / 4 : ℝ)]
  · intro s hs
    refine ⟨penalty_smooth f s, ?_, fun u hu => penalty_energy_deriv_bounds f hs hu⟩
    intro t ht
    refine ⟨penalty_nonneg f hs, ?_, penalty_flat f hs ht, ?_⟩
    · apply (penalty_upper f hK hK₂ hcK hp hs ht).trans
      gcongr
      dsimp [C]
      linarith
    · intro htA
      obtain ⟨htpos, hthresh, hlarge⟩ := lower_threshold hcw hs htA
      exact penalty_lower f hcw hs htpos hp hthresh hlarge

end SigmaModel
