module

public import SigmaModel.Statements.Join.Variation
public import Mathlib.Tactic.Linarith

/-! # Uniform time mesh for B, L2, L3 (P2:L4158–4171 replacement). -/

public section

namespace SigmaModel.JoinWalk

/-- The two error budgets control accumulated drift and within-arc energy. -/
structure Mesh (M T lam U g C : ℝ) where
  η : ℝ
  ε : ℝ
  N : ℕ
  Cη : ℝ
  r : ℝ
  loss : ℝ
  η_pos : 0 < η
  ε_pos : 0 < ε
  ε_le : ε ≤ 1
  Cη_pos : 0 < Cη
  r_pos : 0 < r
  sqrt_eq : Real.sqrt η = r
  time_eq : (N : ℝ) * (ε ^ 2 / 6) = T
  loss_nonneg : 0 ≤ loss
  loss_eq : loss = 4 * lam * M * C * ε ^ 3 + M * U * Cη * ε ^ 3 +
    M * (2 + η) * U * (ε ^ 2 / 6) ^ 2 + 2 * M * U * (ε ^ 2 / 6) * Real.sqrt η
  total_loss : (N : ℝ) * loss + M * U * r ≤ g / 4
  arc_budget : lam * (8 * M * C * ε) ≤ g / 8
  defect_taylor : ∀ c w : Sph 3, ∀ X ∈ Set.Icc (0 : ℝ) 1, ∀ e ∈ Set.Icc (0 : ℝ) 1,
    let f := fun a τ => Real.sqrt (joinDefect c (joinCurve c w a X τ) + η)
    |joinMean f e - Real.sqrt (joinDefect c w + η) -
      e ^ 2 / 6 * joinSecond f| ≤ Cη * e ^ 3

theorem mesh_exists {M T lam U g C : ℝ} (hm00 : 0 ≤ M) (hT : 0 < T)
    (hlam : 0 < lam) (hU : 0 ≤ U) (hg : 0 < g) (hC : 0 < C)
    (hDD : ∀ η : ℝ, 0 < η → ∃ Cη : ℝ, 0 < Cη ∧
      ∀ c w : Sph 3, ∀ X ∈ Set.Icc (0 : ℝ) 1, ∀ e ∈ Set.Icc (0 : ℝ) 1,
        let f := fun a τ => Real.sqrt (joinDefect c (joinCurve c w a X τ) + η)
        |joinMean f e - Real.sqrt (joinDefect c w + η) -
          e ^ 2 / 6 * joinSecond f| ≤ Cη * e ^ 3) :
    Nonempty (Mesh M T lam U g C) := by
  -- η
  set A₁ : ℝ := M * U + 2 * T * M * U + 1 with hA₁
  have hA₁0 : 0 < A₁ := by positivity
  set r : ℝ := g / (8 * A₁) with hr
  have hr0 : 0 < r := by positivity
  set η : ℝ := r ^ 2 with hη
  have hη0 : 0 < η := by positivity
  have hrη : Real.sqrt η = r := Real.sqrt_sq hr0.le
  have hr1 : A₁ * r = g / 8 := by rw [hr]; field_simp
  obtain ⟨Cη, hCη, hD⟩ := hDD η hη0
  -- ε, N
  set A₂ : ℝ := 6 * T * (4 * lam * M * C + M * U * Cη + M * (2 + η) * U) +
    8 * M * C * lam + 1 with hA₂
  have hA₂0 : 0 < A₂ := by positivity
  set ε₀ : ℝ := min 1 (g / (8 * A₂)) with hε₀
  have hε₀0 : 0 < ε₀ := lt_min one_pos (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (6 * T / ε₀ ^ 2)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  set ε : ℝ := Real.sqrt (6 * T / N) with hε
  have hε0 : 0 < ε := Real.sqrt_pos.2 (by positivity)
  have hε2 : ε ^ 2 = 6 * T / N := Real.sq_sqrt (by positivity)
  have hεε₀ : ε ≤ ε₀ := by
    rw [hε, Real.sqrt_le_left hε₀0.le, div_le_iff₀ hN0]
    rw [div_lt_iff₀ (by positivity)] at hN; linarith
  have hε1 : ε ≤ 1 := hεε₀.trans (min_le_left _ _)
  have hεA : A₂ * ε ≤ g / 8 := by
    have : ε ≤ g / (8 * A₂) := hεε₀.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hNε : N * (ε ^ 2 / 6) = T := by rw [hε2]; field_simp
  set dd : ℝ := 4 * lam * M * C * ε ^ 3 + M * U * Cη * ε ^ 3 +
        M * (2 + η) * U * (ε ^ 2 / 6) ^ 2 + 2 * M * U * (ε ^ 2 / 6) * Real.sqrt η with hdd
  have hdd0 : 0 ≤ dd := by
    have := Real.sqrt_nonneg η
    positivity
  have hNdd : N * dd + M * U * r ≤ g / 4 := by
    have e : N * dd = 6 * T * (4 * lam * M * C + M * U * Cη) * ε +
        T * (M * (2 + η) * U) * (ε ^ 2 / 6) + 2 * T * M * U * r := by
      rw [hdd, hrη, ← hNε]; ring
    have h1 : ε ^ 2 / 6 ≤ 6 * ε := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ T * (M * (2 + η) * U))
    have h3 : 6 * T * (4 * lam * M * C + M * U * Cη + M * (2 + η) * U) * ε ≤ A₂ * ε := by
      refine mul_le_mul_of_nonneg_right ?_ hε0.le
      rw [hA₂]; have : 0 ≤ 8 * M * C * lam := by positivity
      linarith
    have h4 : (M * U + 2 * T * M * U) * r ≤ A₁ * r :=
      mul_le_mul_of_nonneg_right (by rw [hA₁]; linarith) hr0.le
    rw [e]; linarith
  have hEe : lam * (8 * M * C * ε) ≤ g / 8 := by
    refine le_trans ?_ hεA
    have : 8 * M * C * lam ≤ A₂ := by
      rw [hA₂]
      have : 0 ≤ 6 * T * (4 * lam * M * C + M * U * Cη + M * (2 + η) * U) := by positivity
      linarith
    have := mul_le_mul_of_nonneg_right this hε0.le
    linarith
  exact ⟨⟨η, ε, N, Cη, r, dd, hη0, hε0, hε1, hCη, hr0, hrη,
    hNε, hdd0, hdd, hNdd, hEe, hD⟩⟩

end SigmaModel.JoinWalk
