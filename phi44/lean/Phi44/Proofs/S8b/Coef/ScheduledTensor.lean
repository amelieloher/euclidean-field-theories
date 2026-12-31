module

public import Phi44.Statements.S7.ConsecutiveLevels
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.Foundations.S8a.CoefficientDomains
public import Phi44.Statements.Foundations.S7.ReferenceChain
public import Phi44.Statements.Foundations.S7.ReferenceCompose
import Phi44.Proofs.S8b.Coef.StepNStiffness
import Phi44.Proofs.S8b.Coef.StepNConsecutive
import Mathlib.Tactic.Linarith

/-!
# Consecutive and stiffness comparisons at a scheduled mass

The short-line and long-line bounds yield the two quartic tensor estimates
of Proposition 8.12 with the parameters in paper lines 2120–2124.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs

private theorem coef_stop_tensor_domain {b Q M : ℕ} [NeZero b] [NeZero Q]
    {θ : ℝ} (hθ : θ ≤ 1) (hQ : IsDepthRatio b θ Q) (s : Stop b θ M) {m : ℕ} (hm : m < s.n) :
    let N := levelSide Q b M (m + 1)
    Even N ∧ s.sched m ∈ Set.Ioc (0 : ℝ) ((b : ℝ) ^ 2)⁻¹ ∧
      1 ≤ s.sched m * ((b * N : ℕ) : ℝ) ^ 2 := by
  intro N
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_of_lt (NeZero.pos b)
  have hb₂ : 0 < (b : ℝ) ^ 2 := by positivity
  have hmM : m < M := hm.trans_le s.n_le
  have hside : b * N = levelSide Q b M m := by
    have hsub : M - m = (M - (m + 1)) + 1 := by omega
    dsimp only [N, levelSide]
    rw [hsub, pow_succ]
    ac_rfl
  have hnext : s.sched (m + 1) ≤ 1 := (mul_le_of_le_one_right s.θ'_pos.le
    (zpow_le_one_of_nonpos₀ hb₁ (by omega))).trans (s.upper.trans hθ)
  rw [s.sched_succ (NeZero.ne b), mul_comm] at hnext
  exact ⟨hQ.2.2.1.mul_right _,
    ⟨s.sched_pos m, by simpa only [one_div] using (le_div_iff₀ hb₂).mpr hnext⟩,
    hside ▸ s.one_le_sched_mul_sq hQ hmM.le⟩

/-- At the scheduled mass, both quartic tensor comparisons of Proposition
8.12 hold with a common constant. -/
public theorem coef_scheduled_tensor_comparisons
    (href : GaussianReference.Stmt) (hlevels : ConsecutiveLevels.Stmt)
    (htotal : ReferenceTotals.partRef.Stmt) (hr : ReferenceChain.Stmt)
    (hc : ReferenceChain.compose.Stmt) :
    ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ (b : ℕ) in atTop, ∀ [NeZero b], Odd b →
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ (Q : ℕ) [NeZero Q], IsDepthRatio b θ Q →
    ∃ c > (0 : ℝ), ∃ K > (0 : ℝ), ∀ (M : ℕ) (s : Stop b θ M) (m : ℕ), m < s.n →
    let N := levelSide Q b M (m + 1)
    (1 ≤ m → ∀ ν ∈ Set.Icc (3 / 4 : ℝ) (5 / 4),
      norm4 ϱ (fun xs => stepN b m N ν (s.sched m) xs - stepN b (m - 1) N ν (s.sched m) xs) ≤
        K * ((b : ℝ) ^ m) ^ (-c)) ∧
    (∀ ν ∈ Set.Icc (3 / 4 : ℝ) (5 / 4), ∀ ν' ∈ Set.Icc (3 / 4 : ℝ) (5 / 4),
      norm4 ϱ (fun xs => stepN b m N ν (s.sched m) xs - stepN b m N ν' (s.sched m) xs) ≤
        K * |ν - ν'| ∧
      (1 ≤ m → norm4 ϱ (fun xs => stepN b (m - 1) N ν (s.sched m) xs -
        stepN b (m - 1) N ν' (s.sched m) xs) ≤ K * |ν - ν'|)) := by
  obtain ⟨r₁, hr₁, h₁⟩ := coef_stepN_consecutive href hlevels hr hc
  obtain ⟨r₂, hr₂, h₂⟩ := coef_stepN_stiffness href htotal hr hc
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr₁ hr₂)] with ϱ hϱ
  have hϱ₁ : ϱ ∈ Set.Ioc (0 : ℝ) r₁ := ⟨hϱ.1, hϱ.2.le.trans (min_le_left _ _)⟩
  have hϱ₂ : ϱ ∈ Set.Icc (0 : ℝ) r₂ := ⟨hϱ.1.le, hϱ.2.le.trans (min_le_right _ _)⟩
  filter_upwards [eventually_ge_atTop (64 : ℕ)] with b hb
  intro _ ho
  have hb' : 3 ≤ b := by omega
  obtain ⟨c, hc', K₁, hK₁, h₁⟩ := h₁ ϱ hϱ₁ b hb ho
  obtain ⟨K₂, hK₂, h₂⟩ := h₂ ϱ hϱ₂ b hb' ho
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with θ hθ
  intro Q _ hQ
  refine ⟨c, hc', K₁ + K₂, add_pos hK₁ hK₂, ?_⟩
  intro M s m hm N
  have ⟨hN, ht, hsize⟩ := coef_stop_tensor_domain hθ.2.le hQ s hm
  have hband (ν : ℝ) (hν : ν ∈ Set.Icc (3 / 4 : ℝ) (5 / 4)) : ν ∈ Set.Icc (1 / 2 : ℝ) 2 :=
    ⟨by linarith [hν.1], by linarith [hν.2]⟩
  have hK₁' : K₁ ≤ K₁ + K₂ := le_add_of_nonneg_right hK₂.le
  have hK₂' : K₂ ≤ K₁ + K₂ := le_add_of_nonneg_left hK₁.le
  refine ⟨?_, ?_⟩
  · intro hm₁ ν hν
    exact (h₁ N hN m hm₁ (s.sched m) ht hsize ν (hband ν hν)).trans
      (mul_le_mul_of_nonneg_right hK₁' (Real.rpow_nonneg (by positivity) _))
  · intro ν hν ν' hν'
    have h (k : ℕ) := (h₂ N hN k (s.sched m) ht hsize ν (hband ν hν) ν' (hband ν' hν')).trans
      (mul_le_mul_of_nonneg_right hK₂' (abs_nonneg _))
    exact ⟨h m, fun _ => h (m - 1)⟩

end Phi44.Proofs
