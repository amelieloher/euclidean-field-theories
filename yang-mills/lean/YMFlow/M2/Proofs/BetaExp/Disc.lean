module

public import YMFlow.Paper.Defs.S12
public import Mathlib.Analysis.Analytic.Constructions

/-!
# l.betaexp (i): the functions `z_i` on the disc `|z| ≤ c/(1+i)`

For numbers `a_{m,h}` bounded by `A` (`1 ≤ h ≤ n`) and `c = 1/(32(nA+1))`: by induction on `i`,
`‖z_i(z) - z‖ ≤ 8nA·i‖z‖²` and `z_i` is analytic at `z` for `‖z‖ ≤ c/(1+i)`; hence `‖z_i(z) - z‖ ≤ ‖z‖/4`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.BetaExp

open Finset

/-- The radius constant `c = 1/(32(nA+1))` of l.betaexp (i). -/
def cst (n : ℕ) (A : ℝ) : ℝ := 1 / (32 * (n * A + 1))

theorem cst_pos {n : ℕ} {A : ℝ} (hA0 : 0 ≤ A) : 0 < cst n A := by
  unfold cst; positivity

theorem zflowC_zero (a : ℕ → ℕ → ℝ) (m n : ℕ) : zflowC a m n 0 = fun z => z := rfl

theorem zflowC_succ (a : ℕ → ℕ → ℝ) (m n i : ℕ) :
    zflowC a m n (i + 1) = fun z => zflowC a m n i z /
      (1 + ∑ h ∈ Icc 1 n, (a (m + i) h : ℂ) * zflowC a m n i z ^ h) := rfl

theorem zflow_zero (a : ℕ → ℕ → ℝ) (m n : ℕ) (x : ℝ) : zflow a m n 0 x = x := rfl

theorem zflow_succ (a : ℕ → ℕ → ℝ) (m n i : ℕ) (x : ℝ) :
    zflow a m n (i + 1) x = zflow a m n i x /
      (1 + ∑ h ∈ Icc 1 n, a (m + i) h * zflow a m n i x ^ h) := rfl

/-- `zflow` is the restriction of `zflowC` to real `z`. -/
theorem zflowC_ofReal (a : ℕ → ℕ → ℝ) (m n : ℕ) (x : ℝ) :
    ∀ i, zflowC a m n i (x : ℂ) = (zflow a m n i x : ℂ)
  | 0 => rfl
  | i + 1 => by
    simp only [zflowC_succ, zflow_succ, zflowC_ofReal a m n x i]
    push_cast
    rfl

private theorem norm_E_le {b : ℕ → ℝ} {n : ℕ} {A : ℝ} (hA : ∀ h ∈ Icc 1 n, |b h| ≤ A)
    {x : ℂ} (hx : ‖x‖ ≤ 1) : ‖∑ h ∈ Icc 1 n, (b h : ℂ) * x ^ h‖ ≤ n * A * ‖x‖ := by
  calc _ ≤ ∑ h ∈ Icc 1 n, ‖(b h : ℂ) * x ^ h‖ := norm_sum_le _ _
    _ ≤ ∑ h ∈ Icc 1 n, A * ‖x‖ := by
        refine sum_le_sum fun h hh => ?_
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        have h1 : h ≠ 0 := by have := (mem_Icc.1 hh).1; omega
        exact mul_le_mul (hA h hh) (pow_le_of_le_one (norm_nonneg _) hx h1)
          (by positivity) ((abs_nonneg _).trans (hA h hh))
    _ = n * A * ‖x‖ := by simp [mul_assoc]

/-- One step of the recursion: for `‖x‖ ≤ 1/(2(nA+1))` the denominator is not zero and the step
moves `x` by at most `2nA‖x‖²`. -/
private theorem step_bound {b : ℕ → ℝ} {n : ℕ} {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ h ∈ Icc 1 n, |b h| ≤ A) {x : ℂ} (hx : ‖x‖ ≤ 1 / (2 * (n * A + 1))) :
    (1 + ∑ h ∈ Icc 1 n, (b h : ℂ) * x ^ h) ≠ 0 ∧
      ‖x / (1 + ∑ h ∈ Icc 1 n, (b h : ℂ) * x ^ h) - x‖ ≤ 2 * (n * A) * ‖x‖ ^ 2 := by
  set E := ∑ h ∈ Icc 1 n, (b h : ℂ) * x ^ h
  have hQ : 0 ≤ (n : ℝ) * A := by positivity
  have hx1 : ‖x‖ ≤ 1 := hx.trans (by rw [div_le_one (by positivity)]; linarith)
  have hE := norm_E_le hA hx1
  have hE2 : ‖E‖ ≤ 1 / 2 := by
    calc ‖E‖ ≤ n * A * ‖x‖ := hE
      _ ≤ n * A * (1 / (2 * (n * A + 1))) := by gcongr
      _ ≤ 1 / 2 := by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have h1 : ‖(1 : ℂ)‖ ≤ ‖1 + E‖ + ‖E‖ := by
    calc ‖(1 : ℂ)‖ = ‖(1 + E) - E‖ := by rw [add_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
  rw [norm_one] at h1
  have hD : 1 / 2 ≤ ‖1 + E‖ := by linarith
  have hD0 : (1 + E) ≠ 0 := by
    intro h; rw [h, norm_zero] at hD; linarith
  refine ⟨hD0, ?_⟩
  have heq : x / (1 + E) - x = -(x * E) / (1 + E) := by field_simp; ring
  rw [heq, norm_div, norm_neg, norm_mul, div_le_iff₀ (by linarith)]
  calc ‖x‖ * ‖E‖ ≤ ‖x‖ * (n * A * ‖x‖) := by gcongr
    _ = 2 * (n * A) * ‖x‖ ^ 2 * (1 / 2) := by ring
    _ ≤ 2 * (n * A) * ‖x‖ ^ 2 * ‖1 + E‖ := by gcongr

private theorem key {n : ℕ} {A : ℝ} (hA0 : 0 ≤ A) {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r)
    (h : r ≤ cst n A / (1 + t)) : 8 * (n * A) * t * r ≤ 1 / 4 := by
  have hQ : 0 ≤ (n : ℝ) * A := by positivity
  unfold cst at h
  rw [div_div, le_div_iff₀ (by positivity)] at h
  nlinarith [mul_nonneg hQ ht, mul_nonneg hQ hr, mul_nonneg (mul_nonneg hQ ht) hr]

/-- The induction of l.betaexp (i). -/
theorem disc_ind {a : ℕ → ℕ → ℝ} {n : ℕ} {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ m h, h ∈ Icc 1 n → |a m h| ≤ A) (m : ℕ) :
    ∀ i : ℕ, ∀ z : ℂ, ‖z‖ ≤ cst n A / (1 + (i : ℝ)) →
      ‖zflowC a m n i z - z‖ ≤ 8 * (n * A) * i * ‖z‖ ^ 2 ∧ AnalyticAt ℂ (zflowC a m n i) z
  | 0 => fun z _ => by
    rw [zflowC_zero]
    exact ⟨by simp, analyticAt_id⟩
  | i + 1 => fun z hz => by
    have hQ : 0 ≤ (n : ℝ) * A := by positivity
    have hc := cst_pos (n := n) hA0
    push_cast at hz
    have hz' : ‖z‖ ≤ cst n A / (1 + (i : ℝ)) :=
      hz.trans (div_le_div_of_nonneg_left hc.le (by positivity) (by linarith))
    obtain ⟨hb, han⟩ := disc_ind hA0 hA m i z hz'
    have hk := key hA0 (Nat.cast_nonneg i) (norm_nonneg z) hz'
    set x := zflowC a m n i z
    have hxz : ‖x - z‖ ≤ ‖z‖ / 4 := by nlinarith [norm_nonneg z]
    have hx : ‖x‖ ≤ 5 / 4 * ‖z‖ := by
      have := norm_sub_norm_le x z; linarith
    have hzc : ‖z‖ ≤ cst n A :=
      hz'.trans (div_le_self hc.le (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]))
    have hx0 : ‖x‖ ≤ 1 / (2 * (n * A + 1)) := by
      have : cst n A = 1 / (2 * (n * A + 1)) / 16 := by unfold cst; field_simp; ring
      rw [this] at hzc; nlinarith [norm_nonneg z]
    obtain ⟨hD, hs⟩ := step_bound hA0 (hA (m + i)) hx0
    refine ⟨?_, ?_⟩
    · rw [zflowC_succ]
      calc ‖x / (1 + ∑ h ∈ Icc 1 n, (a (m + i) h : ℂ) * x ^ h) - z‖
          ≤ ‖x / (1 + ∑ h ∈ Icc 1 n, (a (m + i) h : ℂ) * x ^ h) - x‖ + ‖x - z‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 2 * (n * A) * ‖x‖ ^ 2 + 8 * (n * A) * i * ‖z‖ ^ 2 := add_le_add hs hb
        _ ≤ 2 * (n * A) * (5 / 4 * ‖z‖) ^ 2 + 8 * (n * A) * i * ‖z‖ ^ 2 := by gcongr
        _ ≤ 8 * (n * A) * ((i : ℝ) + 1) * ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖]
        _ = 8 * (n * A) * ((i + 1 : ℕ) : ℝ) * ‖z‖ ^ 2 := by push_cast; ring
    · rw [zflowC_succ]
      refine han.div (analyticAt_const.add (Finset.analyticAt_fun_sum _ fun h _ =>
        analyticAt_const.mul (han.pow h))) hD

/-- **l.betaexp (i)** for numbers bounded by `A`, with `c = cst n A`. -/
theorem disc {a : ℕ → ℕ → ℝ} {n : ℕ} {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ m h, h ∈ Icc 1 n → |a m h| ≤ A) (m i : ℕ) :
    (∀ z : ℂ, ‖z‖ ≤ cst n A / (1 + (i : ℝ)) → ∀ i' < i,
        1 + ∑ h ∈ Icc 1 n, (a (m + i') h : ℂ) * zflowC a m n i' z ^ h ≠ 0) ∧
      AnalyticOnNhd ℂ (zflowC a m n i) (Metric.closedBall 0 (cst n A / (1 + (i : ℝ)))) ∧
      ∀ z : ℂ, ‖z‖ ≤ cst n A / (1 + (i : ℝ)) → ‖zflowC a m n i z - z‖ ≤ ‖z‖ / 4 := by
  have hc := cst_pos (n := n) hA0
  refine ⟨fun z hz i' hi' => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have hi'' : (i' : ℝ) + 1 ≤ i := by exact_mod_cast hi'
    have hz' : ‖z‖ ≤ cst n A / (1 + (i' : ℝ)) :=
      hz.trans (div_le_div_of_nonneg_left hc.le (by positivity) (by linarith))
    have hb := (disc_ind hA0 hA m i' z hz').1
    have hk := key hA0 (Nat.cast_nonneg i') (norm_nonneg z) hz'
    set x := zflowC a m n i' z
    have hx : ‖x‖ ≤ 5 / 4 * ‖z‖ := by
      have := norm_sub_norm_le x z; nlinarith [norm_nonneg z]
    have hzc : ‖z‖ ≤ cst n A :=
      hz'.trans (div_le_self hc.le (by linarith [(Nat.cast_nonneg i' : (0 : ℝ) ≤ i')]))
    have hx0 : ‖x‖ ≤ 1 / (2 * (n * A + 1)) := by
      have : cst n A = 1 / (2 * (n * A + 1)) / 16 := by unfold cst; field_simp; ring
      rw [this] at hzc; nlinarith [norm_nonneg z]
    exact (step_bound hA0 (hA (m + i')) hx0).1
  · rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact (disc_ind hA0 hA m i z hz).2
  · have hb := (disc_ind hA0 hA m i z hz).1
    have hk := key hA0 (Nat.cast_nonneg i) (norm_nonneg z) hz
    nlinarith [norm_nonneg z]

end YMFlow.M2.Proofs.BetaExp
