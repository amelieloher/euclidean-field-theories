module

public import SigmaModel.Statements.Join.Cutoff
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Time-dependent weights for L2 (P2:L4158–4171).
The time scale grows logarithmically, while the cutoff cost tends to zero.

-/

public section

namespace SigmaModel.JoinLatticeProof

open Compact

theorem tw_exp (χ T : ℝ) : 1 - χ ^ 2 * joinTimeWeight χ T = Real.exp (-χ ^ 2 * T) := by
  by_cases h : χ = 0
  · simp [h]
  · have : χ ^ 2 ≠ 0 := by positivity
    simp only [joinTimeWeight, h, ite_false]; field_simp; ring

theorem tw_contDiff (χ : ℝ) : ContDiff ℝ 2 (joinTimeWeight χ) := by
  by_cases h : χ = 0
  · have : joinTimeWeight χ = fun T => T := by funext t; simp [joinTimeWeight, h]
    rw [this]; exact contDiff_id
  · have : joinTimeWeight χ = fun T => (1 - Real.exp (-χ ^ 2 * T)) / χ ^ 2 := by
      funext t; simp [joinTimeWeight, h]
    rw [this]
    exact (contDiff_const.sub (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).div_const _

theorem tw_hasDeriv (χ T : ℝ) :
    HasDerivAt (joinTimeWeight χ) (Real.exp (-χ ^ 2 * T)) T := by
  by_cases h : χ = 0
  · have : joinTimeWeight χ = fun T => T := by funext t; simp [joinTimeWeight, h]
    rw [this, h]; simpa using hasDerivAt_id' T
  · have : joinTimeWeight χ = fun T => (1 - Real.exp (-χ ^ 2 * T)) / χ ^ 2 := by
      funext t; simp [joinTimeWeight, h]
    rw [this]
    have h2 : χ ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun T : ℝ => -χ ^ 2 * T) (-χ ^ 2) T := by
      simpa using (hasDerivAt_id T).const_mul (-χ ^ 2)
    have := (h1.exp.const_sub 1).div_const (χ ^ 2)
    convert this using 1
    field_simp

/-- Choice of the radius: the time is 2 log r + const, the cost tends to zero. -/
theorem choose_radius (a : ℕ) (ha : 2 ≤ a) (K B δ : ℝ) (hK : 1 ≤ K) (hB : 0 < B) (hδ : 0 < δ) :
    ∃ r : ℕ, a < r ∧ 0 < Real.log (K * r ^ 2) ∧
      B * (Real.sqrt (Real.log (K * r ^ 2)) / Real.log ((r : ℝ) / a) +
        Real.log (K * r ^ 2) / Real.log ((r : ℝ) / a) ^ 2) ≤ δ := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hlim : Filter.Tendsto (fun r : ℕ => Real.log ((r : ℝ) / a)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const ha0)
  set Y : ℝ := max 1 (max ((4 * B / δ) ^ 2) (max (8 * B / δ) (Real.log K + 2 * Real.log a)))
  obtain ⟨r, hr1, hr2⟩ := ((hlim.eventually (Filter.eventually_ge_atTop Y)).and
    (Filter.eventually_gt_atTop a)).exists
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  set Λ := Real.log ((r : ℝ) / a) with hΛ
  have y1 : 1 ≤ Λ := (le_max_left _ _).trans hr1
  have y2 : (4 * B / δ) ^ 2 ≤ Λ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hr1
  have y3 : 8 * B / δ ≤ Λ :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hr1
  have y4 : Real.log K + 2 * Real.log a ≤ Λ :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hr1
  have hT : Real.log (K * r ^ 2) = Real.log K + 2 * Real.log r := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
  have hΛ' : Λ = Real.log r - Real.log a := Real.log_div hr0.ne' ha0.ne'
  have hT4 : Real.log (K * r ^ 2) ≤ 4 * Λ := by rw [hT]; linarith
  have hTpos : 0 < Real.log (K * r ^ 2) := by
    apply Real.log_pos
    have : (1 : ℝ) < r := by exact_mod_cast (by omega : 1 < r)
    nlinarith
  refine ⟨r, hr2, hTpos, ?_⟩
  set T := Real.log (K * r ^ 2)
  have hs : Real.sqrt T ≤ 2 * Real.sqrt Λ := by
    rw [show 2 * Real.sqrt Λ = Real.sqrt (4 * Λ) by
      rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT4
  have hsΛ : 4 * B / δ ≤ Real.sqrt Λ := Real.le_sqrt_of_sq_le y2
  have hsq : Real.sqrt Λ * Real.sqrt Λ = Λ := Real.mul_self_sqrt (by linarith)
  have hΛ0 : 0 < Λ := by linarith
  have hsΛ0 : 0 < Real.sqrt Λ := Real.sqrt_pos.2 hΛ0
  have p1 : B * (Real.sqrt T / Λ) ≤ δ / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hΛ0]
    rw [div_le_iff₀ hδ] at hsΛ
    nlinarith [mul_le_mul_of_nonneg_left hs hB.le, mul_le_mul_of_nonneg_left hsΛ hsΛ0.le]
  have p2 : B * (T / Λ ^ 2) ≤ δ / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hδ] at y3
    nlinarith [mul_le_mul_of_nonneg_left hT4 hB.le, mul_le_mul_of_nonneg_left y3 hΛ0.le]
  linarith

theorem cost_bound {p : ℕ} (χ : Site p p → ℝ) (hχ : ∀ x, χ x ∈ Set.Icc 0 1) (x : Site p p) :
    0 ≤ joinCutoffCost χ x ∧ joinCutoffCost χ x ≤ 24 * Real.sqrt 2 := by
  have h : ∀ y, 0 ≤ (χ x - χ y) ^ 2 ∧ (χ x - χ y) ^ 2 ≤ 1 := fun y => by
    refine ⟨sq_nonneg _, ?_⟩
    have := hχ x; have := hχ y
    simp only [Set.mem_Icc] at *
    nlinarith
  have hs : 0 < Real.sqrt 2 := by positivity
  rw [joinCutoffCost, Fin.sum_univ_two]
  constructor
  · have := (h (x + step p p 0)).1; have := (h (x + step p p 1)).1
    have := (h (x - step p p 0)).1; have := (h (x - step p p 1)).1
    positivity
  · have := (h (x + step p p 0)).2; have := (h (x + step p p 1)).2
    have := (h (x - step p p 0)).2; have := (h (x - step p p 1)).2
    nlinarith

private theorem weight_deriv (χ A ρ t : ℝ) :
    deriv (fun t => A * joinTimeWeight χ t + ρ * Real.exp (-t)) t =
      A * Real.exp (-χ ^ 2 * t) - ρ * Real.exp (-t) := by
  have h : HasDerivAt (fun t => A * joinTimeWeight χ t + ρ * Real.exp (-t))
      (A * Real.exp (-χ ^ 2 * t) + ρ * (Real.exp (-t) * -1)) t :=
    ((tw_hasDeriv χ t).const_mul A).add (((hasDerivAt_neg t).exp).const_mul ρ)
  rw [h.deriv]
  ring

private theorem weight_second (χ A ρ t : ℝ) :
    deriv (deriv (fun t => A * joinTimeWeight χ t + ρ * Real.exp (-t))) t =
      -(A * (χ ^ 2 * Real.exp (-χ ^ 2 * t))) + ρ * Real.exp (-t) := by
  have e : deriv (fun t => A * joinTimeWeight χ t + ρ * Real.exp (-t)) =
      fun t => A * Real.exp (-χ ^ 2 * t) - ρ * Real.exp (-t) :=
    funext (weight_deriv χ A ρ)
  rw [e]
  have h0 : HasDerivAt (fun T : ℝ => -χ ^ 2 * T) (-χ ^ 2) t := by
    simpa using (hasDerivAt_id t).const_mul (-χ ^ 2)
  have h : HasDerivAt (fun t => A * Real.exp (-χ ^ 2 * t) - ρ * Real.exp (-t))
      (A * (Real.exp (-χ ^ 2 * t) * (-χ ^ 2)) - ρ * (Real.exp (-t) * -1)) t :=
    (h0.exp.const_mul A).sub (((hasDerivAt_neg t).exp).const_mul ρ)
  rw [h.deriv]
  ring

/-- The weight equation and uniform bounds for a nonnegative source and ring weight.
The ring weight is supported where the cutoff is one. -/
theorem weight_bounds (ht : JoinTimeWeight.Stmt) {χ A ρ B pw T : ℝ}
    (hχ : χ ∈ Set.Icc 0 1) (hA : 0 ≤ A) (hAB : A ≤ B)
    (hρ : 0 ≤ ρ) (hρp : ρ ≤ pw) (hT : 0 ≤ T) (hs : ρ = 0 ∨ χ = 1) :
    let μ := fun t => A * joinTimeWeight χ t + ρ * Real.exp (-t)
    let U := B * (T + 1) + pw
    ContDiff ℝ 2 μ ∧ ∀ t ∈ Set.Icc 0 T,
      0 ≤ μ t ∧ μ t ≤ U ∧ |deriv μ t| ≤ U ∧
      |deriv (deriv μ) t| ≤ U ∧ deriv μ t = A - χ ^ 2 * μ t := by
  dsimp only
  refine ⟨(contDiff_const.mul (tw_contDiff χ)).add
    (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg)), ?_⟩
  intro t htt
  have hw := ht χ t htt.1
  have e0 := Real.exp_pos (-t)
  have e1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [htt.1])
  have f0 := Real.exp_pos (-χ ^ 2 * t)
  have f1 : Real.exp (-χ ^ 2 * t) ≤ 1 := Real.exp_le_one_iff.2 (by
    nlinarith [mul_nonneg (sq_nonneg χ) htt.1])
  have hχ2 : χ ^ 2 ≤ 1 := by nlinarith [hχ.1, hχ.2]
  have hB := hA.trans hAB
  have g1 : 0 ≤ ρ * Real.exp (-t) ∧ ρ * Real.exp (-t) ≤ pw :=
    ⟨mul_nonneg hρ e0.le, by nlinarith⟩
  have g2 : 0 ≤ A * joinTimeWeight χ t ∧ A * joinTimeWeight χ t ≤ B * T :=
    ⟨mul_nonneg hA hw.1, mul_le_mul hAB (hw.2.1.trans htt.2) hw.1 hB⟩
  have g3 : 0 ≤ A * Real.exp (-χ ^ 2 * t) ∧ A * Real.exp (-χ ^ 2 * t) ≤ B :=
    ⟨mul_nonneg hA f0.le, by nlinarith [mul_le_mul hAB f1 f0.le hB]⟩
  have g4 : 0 ≤ A * (χ ^ 2 * Real.exp (-χ ^ 2 * t)) ∧
      A * (χ ^ 2 * Real.exp (-χ ^ 2 * t)) ≤ B := by
    refine ⟨mul_nonneg hA (by positivity), ?_⟩
    have : χ ^ 2 * Real.exp (-χ ^ 2 * t) ≤ 1 := by nlinarith [sq_nonneg χ]
    simpa using mul_le_mul hAB this (by positivity) hB
  have hBT : 0 ≤ B * T := mul_nonneg hB hT
  refine ⟨add_nonneg g2.1 g1.1, ?_, ?_, ?_, ?_⟩
  · linarith [g2.2, g1.2]
  · rw [weight_deriv, abs_le]
    constructor <;> linarith [g3.1, g3.2, g1.1, g1.2]
  · rw [weight_second, abs_le]
    constructor <;> linarith [g4.1, g4.2, g1.1, g1.2]
  · rw [weight_deriv, ← tw_exp χ t]
    rcases hs with h | h
    · rw [h]; ring
    · rw [h]; ring

end SigmaModel.JoinLatticeProof
