module

public import YMFlow.M2.Statements.Common
public import YMFlow.Lib.Laplace.Laplace02
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# x.covexp, helper: exit flows with a large coefficient at a fixed level

For the uniqueness of the coefficients ("for fixed `m` we have `β_m → ∞` as `β → ∞`", 12:379): at exit
data of `θ` every `β ≥ β̄` has an exit level and an exit flow, the level tends to infinity with `β`, and
`β_m ≥ β - 2mκ log b` by (e.rough).
-/

public section

open Filter Topology

namespace YMFlow.M2.Proofs.CovExp

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The coefficient falls by at most `2κ log b` in each step. -/
theorem beta_ge (F : Flow K) : ∀ m : ℕ, F.Def m →
    F.βs 0 - m * (2 * (kappa N * Real.log K.b)) ≤ F.βs m
  | 0, _ => by simp
  | m + 1, hm => by
    have ih := beta_ge F m hm.prev
    have h1 := (abs_le.1 (F.rough m hm)).1
    have hk := YMFlow.Lib.Laplace.kappa_log_pos K
    have h2 := mul_le_mul_of_nonneg_right (K.ε_le.trans (by norm_num : (1 / 4 : ℝ) ≤ 1)) hk.le
    rw [← mul_assoc] at h2
    push_cast
    linarith

/-- The exit level tends to infinity with `β`. -/
theorem eventually_level_ge (θ : ℝ) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∀ᶠ β : ℝ in atTop, ∀ M : ℕ, K.IsExitLevelTh θ δ β M → m ≤ M := by
  have hN : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le two_pos K.two_le_N
  have hb1 : (1 : ℝ) ≤ K.b := by exact_mod_cast K.b_pos
  have h := (tendsto_exp_mul_div_rpow_atTop θ (12 * Real.pi ^ 2 / (11 * (N : ℝ) ^ 2))
    (by positivity)).const_mul_atTop hδ
  filter_upwards [h.eventually_ge_atTop ((K.b : ℝ) ^ m), eventually_gt_atTop 0] with β hβ hβ0 M hM
  by_contra hlt
  have h1 : (K.b : ℝ) ^ (M + 1) ≤ (K.b : ℝ) ^ m := pow_le_pow_right₀ hb1 (by omega)
  have h2 : exitRadiusTh N θ δ β =
      δ * (Real.exp (12 * Real.pi ^ 2 / (11 * (N : ℝ) ^ 2) * β) / β ^ θ) := by
    unfold exitRadiusTh oneLoopExponent
    rw [Real.rpow_neg hβ0.le, show 12 * Real.pi ^ 2 * β / (11 * (N : ℝ) ^ 2) =
      12 * Real.pi ^ 2 / (11 * (N : ℝ) ^ 2) * β by ring]
    ring
  have h3 := hM.2
  rw [h2] at h3
  linarith

/-- At exit data every `β ≥ β̄` has an exit level and an exit flow, on the torus of side `L₁ℓ_M`. -/
theorem exists_exitFlow {θ δ : ℝ} {j : ℕ} {βbar β : ℝ} (hS : K.ExitSettingTh θ δ j βbar)
    (hβ : βbar ≤ β) : ∃ M : ℕ, K.IsExitLevelTh θ δ β M ∧ ∃ F : Flow K, F.IsExitFlowTh θ j β M := by
  obtain ⟨M, hM, hlt, hle, hlo, hhi⟩ := hS.2.2 β hβ
  refine ⟨M, hM, ?_⟩
  obtain ⟨F, hn, hL, h0⟩ := Flow.exists_flow K (K.exitStepsTh θ β) (by omega)
    ⟨K.L₀ * K.b ^ (M + j - K.exitStepsTh θ β), Nat.mul_pos K.L₀_pos (Nat.pow_pos K.b_pos)⟩
    (Dvd.intro _ rfl) β hlo hhi
  refine ⟨F, hn, h0, dvd_of_eq ?_⟩
  show K.L₀ * K.b ^ j * K.b ^ M = K.b ^ (F.n - 0) * (F.L' : ℕ)
  rw [hL, hn, Nat.sub_zero, PNat.mk_coe, mul_left_comm, ← pow_add, Nat.add_sub_cancel' hle, mul_assoc,
    ← pow_add, Nat.add_comm j M]

/-- For fixed `m` there are exit flows with `m ≤ M` and `β_m` as large as we want. -/
theorem exists_large_beta {θ δ : ℝ} {j : ℕ} {βbar : ℝ} (hS : K.ExitSettingTh θ δ j βbar) (m : ℕ) (R : ℝ) :
    ∃ β : ℝ, βbar ≤ β ∧ ∃ M : ℕ, K.IsExitLevelTh θ δ β M ∧ m ≤ M ∧
      ∃ F : Flow K, F.IsExitFlowTh θ j β M ∧ (F.Def m → R ≤ F.βs m) := by
  obtain ⟨β, h1, h2, h3⟩ := ((eventually_level_ge (K := K) θ hS.1 m).and
    ((eventually_ge_atTop βbar).and
      (eventually_ge_atTop (R + m * (2 * (kappa N * Real.log K.b)))))).exists
  obtain ⟨M, hM, F, hF⟩ := exists_exitFlow hS h2
  refine ⟨β, h2, M, hM, h1 M hM, F, hF, fun hm => ?_⟩
  have := beta_ge F m hm
  rw [hF.2.1] at this
  linarith

end YMFlow.M2.Proofs.CovExp
