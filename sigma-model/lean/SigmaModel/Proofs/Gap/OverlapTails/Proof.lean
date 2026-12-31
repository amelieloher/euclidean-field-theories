module

public import SigmaModel.Proofs.Gap.OverlapTails.Circle
public import SigmaModel.Proofs.Gap.OverlapTails.Interval

/-!
# `GapOverlapTails`, P2:L6084–6094

Geometry of one trial and the two exponential sums. The rate is `d = c`. The extension `T₂` is
taken of width `B` beyond the strip, in place of the logarithmic width of the paper (the statement
asks for no upper bound on `T₂`), so that the influence on the sites beyond it is
`exp(-c N^(1/4))` up to a power of `N`, and the trial advances by `t' - t = 2 B + 1` columns. On
an interval and on a circle, in both directions, the sets are regions of a depth along the axis.
-/

public section

namespace SigmaModel.GapOverlapTails

/-- The far interaction is smaller than the power used here. -/
private theorem tail_small {C c : ℝ} (hc : 0 < c) (hC : 0 < C) {N h B : ℕ} (hh : h ≤ N)
    (hN : C * (Nat.factorial 64 : ℝ) / c ^ 64 ≤ N) (hN0 : 0 < N)
    (hB : (N : ℝ) ^ (1 / 4 : ℝ) ≤ B) :
    C * ((N * h : ℕ) : ℝ) ^ 2 * Real.exp (-(c * B)) ≤ (N : ℝ) ^ (-11 : ℝ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have h16 : (N : ℝ) ^ 16 ≤ (B : ℝ) ^ 64 := by
    have e : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 64 = (N : ℝ) ^ 16 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNr.le, ← Real.rpow_natCast]
      norm_num
    rw [← e]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hNr.le _) hB 64
  have hf : (0 : ℝ) < (Nat.factorial 64 : ℝ) := by exact_mod_cast Nat.factorial_pos 64
  have hexp : c ^ 64 * (N : ℝ) ^ 16 / (Nat.factorial 64 : ℝ) ≤ Real.exp (c * B) := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (c * B) (by positivity) 64)
    rw [mul_pow]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h16 (by positivity)) hf.le
  have hNh : ((N * h : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul_left N hh
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), Real.rpow_neg hNr.le,
    show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hNh 2) hC.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hexp (inv_nonneg.2 (pow_nonneg hNr.le _)))
  rw [div_le_iff₀ (pow_pos hc _)] at hN
  have key : ((N : ℝ) ^ 11)⁻¹ * (c ^ 64 * (N : ℝ) ^ 16 / (Nat.factorial 64 : ℝ)) =
      (N : ℝ) ^ 4 * (N * c ^ 64) / (Nat.factorial 64 : ℝ) := by
    field_simp
  rw [key, le_div_iff₀ hf]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hN (pow_nonneg hNr.le 4))
  ring

/-- The overlap, of width about `√N`, is at most a quarter of the side. -/
private theorem overlap_le_quarter {N b : ℕ} (hN : 64 ≤ N) (hb : (b - 1) * (b - 1) < N) :
    b + 1 ≤ N / 4 := by
  by_contra hcon
  have h1 : N / 4 - 1 ≤ b - 1 := by omega
  have h2 : N ≤ (N / 4 - 1) * (N / 4 - 1) := by
    have h4 : N ≤ 4 * (N / 4) + 3 := by omega
    obtain ⟨m, hm⟩ : ∃ m, N / 4 = m + 16 := ⟨N / 4 - 16, by omega⟩
    rw [hm] at h4 ⊢
    rw [show m + 16 - 1 = m + 15 by omega]
    nlinarith
  exact absurd (h2.trans (Nat.mul_le_mul h1 h1)) (by omega)

end SigmaModel.GapOverlapTails

namespace SigmaModel

open Gap GapOverlapTails

/-- Geometry of one trial and the two exponential sums, P2:L6084–6094. -/
theorem GapOverlapTails.proof : GapOverlapTails.Stmt := by
  intro C c hC hc
  obtain ⟨S, hS0, hS⟩ := sum_peak hc
  refine ⟨c, hc, fun C₁ hC₁ => ?_⟩
  refine ⟨C * (36 * S ^ 3) * C₁, max 64 ⌈C * (Nat.factorial 64 : ℝ) / c ^ 64⌉₊, by positivity,
    le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro w _ _ D axis fwd k b t hN0 hsplit _ hb B h E St htb
  obtain ⟨hall, hlong, -, hbN, hk⟩ := hsplit
  obtain ⟨N, hN⟩ : ∃ N, D.axisLength axis = N := ⟨_, rfl⟩
  rw [hN] at hlong hbN hk
  have hN64 : 64 ≤ N := hlong ▸ (le_max_left _ _).trans hN0
  have hNbig : C * (Nat.factorial 64 : ℝ) / c ^ 64 ≤ N :=
    hlong ▸ (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN0)
  have hBr : (N : ℝ) ^ (1 / 4 : ℝ) ≤ B := by
    have : B = ⌈(N : ℝ) ^ (1 / 4 : ℝ)⌉₊ := by rw [hlong]
    rw [this]
    exact Nat.le_ceil _
  have hB1 : 1 ≤ B := by
    refine Nat.ceil_pos.2 (Real.rpow_pos_of_pos ?_ _)
    exact_mod_cast (show 0 < D.longest by omega)
  have hhN : D.axisLength (!axis) ≤ N := by
    rw [hlong]
    cases axis
    · exact le_max_left _ _
    · exact le_max_right _ _
  have H : Data D axis N b B C c S :=
    { c_pos := hc
      C_pos := hC
      S_pos := hS0
      peaks := hS
      allowed := hall
      longest := hlong.symm
      along := hN
      across_le := hhN
      width := hlong ▸ hall.1.2.2
      one_le := hB1
      half := hbN
      quarter := overlap_le_quarter hN64 (hlong ▸ hb)
      far := tail_small hc hC hhN hNbig (by omega) hBr }
  change Goal D axis fwd k b t B C c (C * (36 * S ^ 3)) C₁
  by_cases hNc : N = w
  · subst hNc
    exact circle_case H fwd k t htb C₁
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hNc)] at hk
    exact interval_case H hNc fwd k t htb hk.1 hk.2 C₁

end SigmaModel
