module

public import Phi44Eps.Statements.S9.LinearEquation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The bootstrap in the proof of Lemma 14.3

Paper `paper/phi44eps.tex`, lines 5246–5262, the step "All sources": the bounds of Theorem 9.10 and of zero source give `Y ≤ C([U_r]_3+[U_r]_4) + C X sup g` and `X ≤ C + C Y`, and the smallness of the coupling closes the estimate. Here `X (r/S)^b` bounds the sum of the
norms, and the argument is an iteration.
-/

public section

open Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SourceFlow

/-- The bounds of Theorem 9.10 depend only on the values in the interval. -/
theorem bounds_congr {l₀ l₁ : ℕ} {c C R₀ : ℝ} {R₁ : ℝ≥0∞} {gbar : ℝ → ℝ} {a z s a' z' s' : ℕ → ℝ → ℝ≥0∞} (H : LinearEquationBounds l₀ l₁ c C R₀ R₁ gbar a z s)
    (h : ∀ R, R₀ ≤ R → ENNReal.ofReal R < R₁ → ∀ l, 1 ≤ l → a l R = a' l R ∧ z l R = z' l R ∧ s l R = s' l R) : LinearEquationBounds l₀ l₁ c C R₀ R₁ gbar a' z' s' := by
  have mem {r R : ℝ} (hR : ENNReal.ofReal R < R₁) (hr : r ∈ Set.Icc R₀ R) : ENNReal.ofReal r < R₁ := (ENNReal.ofReal_le_ofReal hr.2).trans_lt hR
  refine ⟨fun R hR hR' l hl hl' => ?_, fun R hR hR' => ?_⟩
  · have h1 := H.gap R hR hR' l hl hl'
    rw [(h R hR hR' l (by omega)).1, (h R₀ le_rfl (mem hR' ⟨le_rfl, hR⟩) l (by omega)).1] at h1
    refine h1.trans (add_le_add le_rfl (mul_le_mul' le_rfl (iSup₂_mono fun r hr => mul_le_mul' le_rfl (le_of_eq ?_))))
    rw [(h r hr.1 (mem hR' hr) l (by omega)).2.2]
    refine congrArg (· + _) (sum_congr rfl fun j hj => ?_)
    rw [(h r hr.1 (mem hR' hr) (l + 1 - j) (by have := (mem_Icc.1 hj).2; omega)).1]
  · have h1 := H.all R hR hR'
    have e (S : ℝ) (hS : R₀ ≤ S) (hS' : ENNReal.ofReal S < R₁) : ∑ j ∈ Icc 1 l₁, a j S = ∑ j ∈ Icc 1 l₁, a' j S := sum_congr rfl fun j hj => (h S hS hS' j (mem_Icc.1 hj).1).1
    rw [e R hR hR', e R₀ le_rfl (mem hR' ⟨le_rfl, hR⟩)] at h1
    refine h1.trans (add_le_add le_rfl (mul_le_mul' le_rfl (iSup₂_mono fun r hr => mul_le_mul' le_rfl (le_of_eq ?_))))
    exact congrArg₂ (· + ·) (sum_congr rfl fun j hj => (h r hr.1 (mem hR' hr) j (mem_Icc.1 hj).1).2.1) (sum_congr rfl fun j hj => (h r hr.1 (mem hR' hr) j (mem_Icc.1 hj).1).2.2)

/-- The bounds of Theorem 9.10 with a smaller exponent. -/
theorem bounds_exponent {l₀ l₁ : ℕ} {c c' C R₀ : ℝ} {R₁ : ℝ≥0∞} {gbar : ℝ → ℝ} {a z s : ℕ → ℝ → ℝ≥0∞} (H : LinearEquationBounds l₀ l₁ c C R₀ R₁ gbar a z s) (hR₀ : 0 < R₀) (hC : 0 ≤ C) (hc : c' ≤ c) : LinearEquationBounds l₀ l₁ c' C R₀ R₁ gbar a z s := by
  have key {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) : (r / R) ^ c ≤ (r / R) ^ c' := Real.rpow_le_rpow_of_exponent_ge (div_pos hr (hr.trans_le hR)) ((div_le_one (hr.trans_le hR)).2 hR) hc
  have h1 {R : ℝ} (hR : R₀ ≤ R) : ENNReal.ofReal (C * (R₀ / R) ^ c) ≤ ENNReal.ofReal (C * (R₀ / R) ^ c') := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (key hR₀ hR) hC)
  have h2 {R : ℝ} (f : ℝ → ℝ≥0∞) : ⨆ r ∈ Set.Icc R₀ R, ENNReal.ofReal ((r / R) ^ c) * f r ≤ ⨆ r ∈ Set.Icc R₀ R, ENNReal.ofReal ((r / R) ^ c') * f r :=
    iSup₂_mono fun r hr => mul_le_mul' (ENNReal.ofReal_le_ofReal (key (hR₀.trans_le hr.1) hr.2)) le_rfl
  exact ⟨fun R hR hR' l hl hl' => (H.gap R hR hR' l hl hl').trans (add_le_add (mul_le_mul' (h1 hR) le_rfl) (mul_le_mul' le_rfl (h2 _))),
    fun R hR hR' => (H.all R hR hR').trans (add_le_add (mul_le_mul' (h1 hR) le_rfl) (mul_le_mul' le_rfl (h2 _)))⟩

/-- The norms `u` of `U`, `z` of `U` at zero source and `s` of the forcing term, on `[r,R₂]`. -/
structure Boot (r R₂ b P A₀ C₁ C₂ : ℝ) (R₁ : ℝ≥0∞) (gbar : ℝ → ℝ) (u z s : ℕ → ℝ → ℝ≥0∞) : Prop where
  hr : 0 < r
  hP : 0 ≤ P
  hA : 0 < A₀
  hC₁ : 0 ≤ C₁
  hC₂ : 0 ≤ C₂
  bounds : LinearEquationBounds 2 4 b P r R₁ gbar u z s
  lt : ENNReal.ofReal R₂ < R₁
  coupling : ∀ S ∈ Set.Icc r R₂, 0 ≤ gbar S ∧ gbar S ≤ 1
  start : ∀ j ∈ Icc 1 4, u j r ≤ ENNReal.ofReal A₀
  forcing : ∀ S ∈ Set.Icc r R₂, ∀ m : ℝ, 0 ≤ m → u 4 S ≤ ENNReal.ofReal m → ∀ j ∈ Icc 1 4, s j S ≤ ENNReal.ofReal (C₂ * m)
  forcing' : ∀ S ∈ Set.Icc r R₂, ∀ m : ℝ, 0 ≤ m → u 4 S ≤ ENNReal.ofReal m → ∀ j ∈ Icc 3 4, s j S ≤ ENNReal.ofReal (C₂ * gbar S * m)
  zero : ∀ m : ℝ, 0 < m → ∀ R ∈ Set.Icc r R₂, u 2 r ≤ ENNReal.ofReal m → (∀ S ∈ Set.Icc r R, u 4 S ≤ ENNReal.ofReal (m * (r / S) ^ b)) → z 1 R + z 2 R ≤ ENNReal.ofReal (C₁ * (m * (r / R) ^ b))

namespace Boot

variable {r R₂ b P A₀ C₁ C₂ : ℝ} {R₁ : ℝ≥0∞} {gbar : ℝ → ℝ} {u z s : ℕ → ℝ → ℝ≥0∞} (H : Boot r R₂ b P A₀ C₁ C₂ R₁ gbar u z s)
include H

private theorem damp_pos {S : ℝ} (hS : r ≤ S) : 0 < (r / S) ^ b := Real.rpow_pos_of_pos (div_pos H.hr (H.hr.trans_le hS)) _

/-- The supremum of a function that decreases like `(r/S)^b`. -/
private theorem iSup_damp {S K : ℝ} {f : ℝ → ℝ≥0∞} (h : ∀ r' ∈ Set.Icc r S, f r' ≤ ENNReal.ofReal (K * (r / r') ^ b)) : ⨆ r' ∈ Set.Icc r S, ENNReal.ofReal ((r' / S) ^ b) * f r' ≤ ENNReal.ofReal (K * (r / S) ^ b) := by
  refine iSup₂_le fun r' hr' => ?_
  have h0 := H.hr.trans_le hr'.1
  have hS := h0.trans_le hr'.2
  have hp := Real.rpow_nonneg (div_pos h0 hS).le b
  refine (mul_le_mul' le_rfl (h r' hr')).trans ?_
  rw [← ENNReal.ofReal_mul hp]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [mul_left_comm, ← Real.mul_rpow (div_pos h0 hS).le (div_pos H.hr h0).le, mul_comm (r' / S), div_mul_div_cancel₀ h0.ne']

private theorem combine {S K₁ K₂ : ℝ} (hS : r ≤ S) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) : ENNReal.ofReal (P * (r / S) ^ b) * ENNReal.ofReal K₁ + ENNReal.ofReal P * ENNReal.ofReal (K₂ * (r / S) ^ b) = ENNReal.ofReal ((P * K₁ + P * K₂) * (r / S) ^ b) := by
  have h1 := (H.damp_pos hS).le
  have hP := H.hP
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hP, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- The bound for `Y`. -/
theorem gap_step {X G y₀ : ℝ} (hX : 0 ≤ X) (hy : 0 ≤ y₀) (hy₀ : ∀ j ∈ Icc 3 4, u j r ≤ ENNReal.ofReal y₀) {R : ℝ} (hR : R ∈ Set.Icc r R₂) (hG : ∀ S ∈ Set.Icc r R, gbar S ≤ G)
    (h : ∀ S ∈ Set.Icc r R₂, ∑ j ∈ Icc 1 4, u j S ≤ ENNReal.ofReal (X * (r / S) ^ b)) : ∀ l ∈ Icc 3 4, u l R ≤ ENNReal.ofReal ((P * y₀ + P * ((3 + C₂) * G * X)) * (r / R) ^ b) := by
  intro l hl
  obtain ⟨hl3, hl4⟩ := mem_Icc.1 hl
  have hC₂ := H.hC₂
  have hG0 : 0 ≤ G := (H.coupling r ⟨le_rfl, hR.1.trans hR.2⟩).1.trans (hG r ⟨le_rfl, hR.1⟩)
  have h1 (S : ℝ) (hS : S ∈ Set.Icc r R₂) (j : ℕ) (hj : j ∈ Icc 1 4) : u j S ≤ ENNReal.ofReal (X * (r / S) ^ b) := (single_le_sum (f := fun j => u j S) (fun _ _ => zero_le) hj).trans (h S hS)
  refine (H.bounds.gap R hR.1 ((ENNReal.ofReal_le_ofReal hR.2).trans_lt H.lt) l (by omega) hl4).trans ((add_le_add (mul_le_mul' le_rfl (hy₀ l hl)) (mul_le_mul' le_rfl (H.iSup_damp (K := (3 + C₂) * G * X) fun r' hr' => ?_))).trans_eq (H.combine hR.1 hy (by positivity)))
  have hr'2 : r' ∈ Set.Icc r R₂ := ⟨hr'.1, hr'.2.trans hR.2⟩
  have hw := (H.damp_pos hr'.1).le
  obtain ⟨g0, g1⟩ := H.coupling r' hr'2
  have hXw : 0 ≤ X * (r / r') ^ b := mul_nonneg hX hw
  have a1 : ∑ j ∈ Icc 2 l, ENNReal.ofReal (gbar r' ^ (j / 2)) * u (l + 1 - j) r' ≤ ENNReal.ofReal (3 * (G * (X * (r / r') ^ b))) := by
    refine (sum_le_card_nsmul (Icc 2 l) _ (ENNReal.ofReal (G * (X * (r / r') ^ b))) fun j hj => ?_).trans ?_
    · obtain ⟨hj2, hjl⟩ := mem_Icc.1 hj
      rw [ENNReal.ofReal_mul hG0]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal ((pow_le_of_le_one g0 g1 (by omega)).trans (hG r' hr'))) (h1 r' hr'2 _ (mem_Icc.2 ⟨by omega, by omega⟩))
    · rw [Nat.card_Icc, nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
      refine mul_le_mul' ?_ le_rfl
      rw [show ENNReal.ofReal 3 = ((3 : ℕ) : ℝ≥0∞) by norm_num]
      exact_mod_cast (by omega : l + 1 - 2 ≤ 3)
  have a2 : s l r' ≤ ENNReal.ofReal (C₂ * G * (X * (r / r') ^ b)) :=
    (H.forcing' r' hr'2 _ hXw (h1 r' hr'2 4 (by simp)) l hl).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hG r' hr') hC₂) hXw))
  refine (add_le_add a1 a2).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- The bound for `X`. -/
theorem all_step {Y : ℝ} (hY : 0 ≤ Y) (h : ∀ S ∈ Set.Icc r R₂, u 4 S ≤ ENNReal.ofReal (Y * (r / S) ^ b)) {R : ℝ} (hR : R ∈ Set.Icc r R₂) :
    ∑ j ∈ Icc 1 4, u j R ≤ ENNReal.ofReal ((P * (4 * A₀) + P * (C₁ * (Y + A₀) + 4 * C₂ * Y)) * (r / R) ^ b) := by
  have hC₁ := H.hC₁
  have hC₂ := H.hC₂
  have hA := H.hA
  have a0 : ∑ j ∈ Icc 1 4, u j r ≤ ENNReal.ofReal (4 * A₀) := by
    refine (sum_le_card_nsmul (Icc 1 4) _ _ H.start).trans_eq ?_
    rw [Nat.card_Icc, nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  refine (H.bounds.all R hR.1 ((ENNReal.ofReal_le_ofReal hR.2).trans_lt H.lt)).trans ((add_le_add (mul_le_mul' le_rfl a0) (mul_le_mul' le_rfl (H.iSup_damp (K := C₁ * (Y + A₀) + 4 * C₂ * Y) fun r' hr' => ?_))).trans_eq (H.combine hR.1 (by positivity) (by positivity)))
  have hr'2 : r' ∈ Set.Icc r R₂ := ⟨hr'.1, hr'.2.trans hR.2⟩
  have hw := (H.damp_pos hr'.1).le
  have a1 : ∑ j ∈ Icc 1 2, z j r' ≤ ENNReal.ofReal (C₁ * ((Y + A₀) * (r / r') ^ b)) := by
    rw [show Icc 1 2 = {1, 2} from rfl, sum_pair (by norm_num)]
    exact H.zero (Y + A₀) (by positivity) r' hr'2 ((H.start 2 (by simp)).trans (ENNReal.ofReal_le_ofReal (by linarith))) fun S hS =>
      (h S ⟨hS.1, hS.2.trans hr'2.2⟩).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (H.damp_pos hS.1).le))
  have a2 : ∑ j ∈ Icc 1 4, s j r' ≤ ENNReal.ofReal (4 * (C₂ * (Y * (r / r') ^ b))) := by
    refine (sum_le_card_nsmul (Icc 1 4) _ _ (H.forcing r' hr'2 _ (mul_nonneg hY hw) (h r' hr'2))).trans_eq ?_
    rw [Nat.card_Icc, nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  refine (add_le_add a1 a2).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- **The bootstrap.** -/
theorem close {G M : ℝ} (hrR : r ≤ R₂) (hb : 0 ≤ b) (hG : ∀ S ∈ Set.Icc r R₂, gbar S ≤ G) (hsmall : P * ((C₁ + 4 * C₂) * (P * (3 + C₂))) * G ≤ 1 / 2) (hM : ∀ S ∈ Set.Icc r R₂, ∑ j ∈ Icc 1 4, u j S ≤ ENNReal.ofReal M) :
    ∀ S ∈ Set.Icc r R₂, ∑ j ∈ Icc 1 4, u j S ≤ ENNReal.ofReal (2 * (P * (4 * A₀) + P * (C₁ * A₀) + P * ((C₁ + 4 * C₂) * (P * A₀))) * (r / S) ^ b) := by
  obtain ⟨A, hA⟩ : ∃ A, A = P * (4 * A₀) + P * (C₁ * A₀) + P * ((C₁ + 4 * C₂) * (P * A₀)) := ⟨_, rfl⟩
  have hP := H.hP
  have hA₀ := H.hA
  have hC₁ := H.hC₁
  have hC₂ := H.hC₂
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hG0 : 0 ≤ G := (H.coupling r ⟨le_rfl, hrR⟩).1.trans (hG r ⟨le_rfl, hrR⟩)
  rw [← hA]
  -- one step
  have step (X : ℝ) (hX : 0 ≤ X) (h : ∀ S ∈ Set.Icc r R₂, ∑ j ∈ Icc 1 4, u j S ≤ ENNReal.ofReal (X * (r / S) ^ b)) : ∀ S ∈ Set.Icc r R₂, ∑ j ∈ Icc 1 4, u j S ≤ ENNReal.ofReal ((A + X / 2) * (r / S) ^ b) := by
    intro S hS
    have h1 (S : ℝ) (hS : S ∈ Set.Icc r R₂) := H.gap_step hX hA₀.le (fun j hj => H.start j (by simp only [mem_Icc] at hj ⊢; omega)) hS (fun t ht => hG t ⟨ht.1, ht.2.trans hS.2⟩) h 4 (by simp)
    refine (H.all_step (by positivity) h1 hS).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (H.damp_pos hS.1).le))
    have h2 := mul_le_mul_of_nonneg_right hsmall hX
    rw [hA]
    linarith
  -- the iteration
  obtain ⟨M', hM', hM0⟩ : ∃ M', 0 ≤ M' ∧ ∀ S ∈ Set.Icc r R₂, ∑ j ∈ Icc 1 4, u j S ≤ ENNReal.ofReal (M' * (r / S) ^ b) := by
    have hw := H.damp_pos hrR
    refine ⟨|M| / (r / R₂) ^ b, by positivity, fun S hS => (hM S hS).trans (ENNReal.ofReal_le_ofReal ((le_abs_self M).trans ?_))⟩
    have h1 : (r / R₂) ^ b ≤ (r / S) ^ b := Real.rpow_le_rpow (div_pos H.hr (H.hr.trans_le hrR)).le (div_le_div_of_nonneg_left H.hr.le (H.hr.trans_le hS.1) hS.2) hb
    rw [div_mul_eq_mul_div, le_div_iff₀ hw]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg M)
  have iter (n : ℕ) : ∀ S ∈ Set.Icc r R₂, ∑ j ∈ Icc 1 4, u j S ≤ ENNReal.ofReal ((2 * A + M' * (1 / 2) ^ n) * (r / S) ^ b) := by
    induction n with
    | zero => exact fun S hS => (hM0 S hS).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by rw [pow_zero]; linarith) (H.damp_pos hS.1).le))
    | succ n ih =>
      have h1 := step _ (by positivity) ih
      have e : A + (2 * A + M' * (1 / 2) ^ n) / 2 = 2 * A + M' * (1 / 2) ^ (n + 1) := by rw [pow_succ]; ring
      rwa [e] at h1
  intro S hS
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ((2 * A + M' * (1 / 2) ^ n) * (r / S) ^ b)) atTop (𝓝 (ENNReal.ofReal ((2 * A + M' * 0) * (r / S) ^ b))) :=
    ENNReal.tendsto_ofReal ((((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul M').const_add _).mul_const _)
  rw [mul_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim fun n => iter n S hS

end Boot

end Phi44Eps.Proofs.SourceFlow
