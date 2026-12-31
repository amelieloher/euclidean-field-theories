module

public import Phi44.Statements.S1011.Covariance
public import Phi44.Statements.S9.CriticalFlow
import Mathlib.Topology.Order.LeftRightNhds

/-! Uniform stiffness bounds inherited from the critical flow.
The setup is chosen before the small-coupling interval. -/

public noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Phi44.Proofs.W2

private theorem stiffnessSetupAnd {P Q : TunedSetup → Prop} (hp : TunedSetup.Eventually P)
    (hq : TunedSetup.Eventually Q) : TunedSetup.Eventually fun D => P D ∧ Q D := by
  unfold TunedSetup.Eventually at *
  filter_upwards [hp, hq] with κ hp hq
  filter_upwards [hp, hq] with b hp hq
  intro hb hbodd
  filter_upwards [hp hb hbodd, hq hb hbodd] with θ hp hq
  intro n hn hratio
  filter_upwards [hp n hn hratio, hq n hn hratio] with C hp hq
  filter_upwards [hp, hq] with K hp hq
  exact ⟨hp, hq⟩

private theorem chooseStiffnessSetup {P : TunedSetup → Prop} (h : TunedSetup.Eventually P) :
    ∃ D : TunedSetup, 1 < D.b ∧ P D := by
  obtain ⟨κ, hκ⟩ := h.exists
  obtain ⟨N, hN⟩ := eventually_atTop.1 hκ
  let b := 2 * N + 3
  have hb : 1 < b := by dsimp [b]; omega
  have hbN : N ≤ b := by dsimp [b]; omega
  have ho : Odd b := ⟨N + 1, by dsimp [b]; omega⟩
  obtain ⟨θ, hθ, hθp⟩ := ((hN b hbN (zero_lt_one.trans hb) ho).and self_mem_nhdsWithin).exists
  have ht : 0 < θ := hθp
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 ((b : ℝ) ^ 2 / θ))
  have hn₀ : 0 < n := by exact_mod_cast (show (0 : ℝ) < n from by linarith [le_max_left (1 : ℝ) ((b : ℝ) ^ 2 / θ)])
  let Q := 2 * n
  have hQ : 0 < Q := Nat.mul_pos (by decide) hn₀
  have hratio : IsDepthRatio b θ Q := by
    refine ⟨ht, hQ, ⟨n, by dsimp [Q]; omega⟩, ?_⟩
    have hQ' : (n : ℝ) ≤ Q := by
      exact_mod_cast (show n ≤ Q from by dsimp [Q]; omega)
    have hn' := (le_max_left (1 : ℝ) ((b : ℝ) ^ 2 / θ)).trans hn.le
    exact ((le_max_right (1 : ℝ) ((b : ℝ) ^ 2 / θ)).trans hn.le).trans
      (hQ'.trans (le_self_pow₀ (hn'.trans hQ') (by norm_num)))
  obtain ⟨Cbar, hCbar⟩ := (hθ Q hQ hratio).exists
  obtain ⟨K', hK'⟩ := hCbar.exists
  exact ⟨⟨κ, b, θ, Q, Cbar, K', zero_lt_one.trans hb, hQ⟩, hb, hK'⟩

private theorem stiffnessSmallInterval {P : ℝ → Prop} (h : ∀ᶠ g in 𝓝[>] (0 : ℝ), P g) :
    ∃ δ > 0, ∀ g, 0 < g → g ≤ δ → P g := by
  obtain ⟨e, he, hP⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  exact ⟨e / 2, div_pos he (by norm_num), fun g hg hg' => hP ⟨hg, hg'.trans_lt (by linarith)⟩⟩

/-- The uniform interval in paper line 2957 passes to the limit
identified at lines 3239–3252. -/
theorem criticalStiffnessRange (hFlow : CriticalFlow.Stmt)
    (hStiff : FlowStiffnessEq.Stmt) (hExists : TunedFlowExists.Stmt) :
    ∃ g₀ > (0 : ℝ), ∀ g : ℝ, 0 < g → g ≤ g₀ →
      (3 / 4 : ℝ) ≤ stiffness g ∧ stiffness g ≤ 5 / 4 := by
  obtain ⟨D, _, hf, he, hx⟩ :=
    chooseStiffnessSetup (stiffnessSetupAnd hFlow (stiffnessSetupAnd hStiff hExists))
  obtain ⟨c, hc, C, hC, hf⟩ := hf
  obtain ⟨g₀, hg₀, h⟩ := stiffnessSmallInterval (hf.and (he.and hx))
  refine ⟨g₀, hg₀, fun g hg hg' => ?_⟩
  obtain ⟨hf, he, ⟨T⟩⟩ := h g hg hg'
  have ht := he.2.2 T
  have hm (m : ℕ) := abs_le.mp ((hf.2 T).2.2.1 m).2.2
  exact ⟨ge_of_tendsto' ht (fun m => by linarith only [(hm m).1]),
    le_of_tendsto' ht (fun m => by linarith only [(hm m).2])⟩

end Phi44.Proofs.W2
