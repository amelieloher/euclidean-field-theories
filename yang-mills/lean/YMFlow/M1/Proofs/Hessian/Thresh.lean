module

public import YMFlow.M1.Proofs.Hessian.Final
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Hessian, helper: the thresholds `α ≥ A₀`

All the numerical facts used on the event: `2 (log α)^{2D+7} < α^{1/2}`, `4 s (log α)^{2D+7} ≤ δ₀`, `|sA| < r₀`,
the cube `Y` contains the `(log α)^4`-neighbourhood of `o` with the room `R₀ + 1`, and `M₂ + 3 M₁² ≤ α²`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius

namespace YMFlow.M1.Hessian

theorem big_enough (P κ : ℝ) (hκ : 0 < κ) :
    ∃ A : ℝ, 1 < A ∧ ∀ α : ℝ, A ≤ α → 8 * Real.log α ^ P ≤ κ * α ^ (1 / 2 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop P (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (c := κ / 8) (by positivity)
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.1 h
  refine ⟨max A 2, by simp, fun α hα => ?_⟩
  have h1 := hA α (le_trans (le_max_left _ _) hα)
  have hα2 : 2 ≤ α := le_trans (le_max_right _ _) hα
  have hlog : 0 ≤ Real.log α := Real.log_nonneg (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog _),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h1
  linarith

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)}
  {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}

theorem sinv_eq (S : EventSetting F m hm1 c₁ χ₀ D) (hα : 0 < F.βs m) :
    S.s⁻¹ = F.βs m ^ (1 / 2 : ℝ) := by
  unfold EventSetting.s
  rw [Real.rpow_neg hα.le, inv_inv]

/-- The numerical facts. -/
structure Num (S : EventSetting F m hm1 c₁ χ₀ D) (H : HaarChart N) : Prop where
  hα : 0 < F.βs m
  hL : 0 < Real.log (F.βs m)
  hs : 0 < S.s
  hbig : 2 * Real.log (F.βs m) ^ (2 * D + 7) < S.s⁻¹
  hδ : 4 * (S.s * (2 * Real.log (F.βs m) ^ (2 * D + 7))) ≤ K.δ₀
  hr : S.s * (2 * Real.log (F.βs m) ^ (2 * D + 7)) < H.r
  hR : ⌊Real.log (F.βs m) ^ 4⌋₊ + K.R₀ + 1 ≤ S.RY
  hC : M2c S + 3 * M1c S ^ 2 ≤ F.βs m ^ 2

theorem exists_num (K : Construction N ε) (H : HaarChart N) (D : ℝ) :
    ∃ A : ℝ, 3 ≤ A ∧ ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (c₁ : ℝ) (χ₀ : ℝ → ℝ)
      (S : EventSetting F m hm1 c₁ χ₀ D), A ≤ F.βs m → Num S H := by
  have hκ : 0 < min (min 1 K.δ₀) H.r := lt_min (lt_min one_pos K.δ₀_pos) H.r_pos
  obtain ⟨A1, hA1, hbig⟩ := big_enough (2 * D + 7) _ hκ
  refine ⟨max (max (max A1 3) (Real.exp (K.R₀ + 3))) ((N : ℝ) ^ 2 + 3 * (N : ℝ) ^ 3 + 1), ?_, ?_⟩
  · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) le_rfl))
  intro F m hm1 c₁ χ₀ S hA
  have hA1' : A1 ≤ F.βs m := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hA))
  have hA3 : 3 ≤ F.βs m := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hA))
  have hAe : Real.exp (K.R₀ + 3) ≤ F.βs m := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hA)
  have hAN : (N : ℝ) ^ 2 + 3 * (N : ℝ) ^ 3 + 1 ≤ F.βs m := le_trans (le_max_right _ _) hA
  have hα : 0 < F.βs m := by linarith
  have hL : 0 < Real.log (F.βs m) := Real.log_pos (by linarith)
  have hs : 0 < S.s := s_pos S hα
  have hsi := sinv_eq S hα
  have h8 := hbig _ hA1'
  have hP : 0 < Real.log (F.βs m) ^ (2 * D + 7) := Real.rpow_pos_of_pos hL _
  have hsα : S.s ^ 2 * F.βs m = 1 := by
    have := sinv_sq S hα
    field_simp at this ⊢
    linarith
  have hsqrt : 0 < F.βs m ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hα _
  have hκ1 : min (min 1 K.δ₀) H.r ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hκ2 : min (min 1 K.δ₀) H.r ≤ K.δ₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hκ3 : min (min 1 K.δ₀) H.r ≤ H.r := min_le_right _ _
  have hss : S.s * F.βs m ^ (1 / 2 : ℝ) = 1 := by
    rw [← hsi]; exact mul_inv_cancel₀ hs.ne'
  have hs8 : S.s * (8 * Real.log (F.βs m) ^ (2 * D + 7)) ≤ min (min 1 K.δ₀) H.r := by
    calc S.s * (8 * Real.log (F.βs m) ^ (2 * D + 7)) ≤
        S.s * (min (min 1 K.δ₀) H.r * F.βs m ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h8 hs.le
      _ = min (min 1 K.δ₀) H.r := by rw [mul_left_comm, hss, mul_one]
  have hsqN : Real.sqrt N ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg N)
  have hm2 : M2c S = (N : ℝ) ^ 2 := by
    unfold M2c
    rw [mul_pow, hsqN]
    calc F.βs m * (N * (N * S.s ^ 2)) = (N : ℝ) ^ 2 * (S.s ^ 2 * F.βs m) := by ring
      _ = (N : ℝ) ^ 2 := by rw [hsα, mul_one]
  have hm1' : M1c S ^ 2 = (N : ℝ) ^ 3 * F.βs m := by
    unfold M1c
    calc (F.βs m * (N * (Real.sqrt N * S.s))) ^ 2 =
        F.βs m ^ 2 * N ^ 2 * (Real.sqrt N ^ 2 * S.s ^ 2) := by ring
      _ = (N : ℝ) ^ 3 * F.βs m * (S.s ^ 2 * F.βs m) := by rw [hsqN]; ring
      _ = (N : ℝ) ^ 3 * F.βs m := by rw [hsα, mul_one]
  refine ⟨hα, hL, hs, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsi]; nlinarith
  · nlinarith
  · calc S.s * (2 * Real.log (F.βs m) ^ (2 * D + 7)) < S.s * (8 * Real.log (F.βs m) ^ (2 * D + 7)) :=
        mul_lt_mul_of_pos_left (by linarith) hs
      _ ≤ min (min 1 K.δ₀) H.r := hs8
      _ ≤ H.r := hκ3
  · have hLge : (K.R₀ : ℝ) + 3 ≤ Real.log (F.βs m) := by
      rw [Real.le_log_iff_exp_le hα]; exact hAe
    have hRY := S.RY_lo
    have hR0 : (0 : ℝ) ≤ K.R₀ := Nat.cast_nonneg _
    set L := Real.log (F.βs m) with hLdef
    have hL3 : 3 ≤ L := by linarith
    have hL2 : 9 ≤ L ^ 2 := by nlinarith
    have hL4 : L ≤ L ^ 4 := by nlinarith [pow_pos hL 2, pow_pos hL 3]
    have hfl : (⌊L ^ 4⌋₊ : ℝ) ≤ L ^ 4 := Nat.floor_le (by positivity)
    have : (⌊L ^ 4⌋₊ : ℝ) + K.R₀ + 1 ≤ S.RY := by
      have h6 : L ^ 6 = L ^ 4 * L ^ 2 := by ring
      nlinarith [pow_pos hL 4]
    exact_mod_cast this
  · rw [hm2]
    nlinarith [sq_nonneg (N : ℝ), pow_nonneg (Nat.cast_nonneg (α := ℝ) N) 3]

end YMFlow.M1.Hessian
