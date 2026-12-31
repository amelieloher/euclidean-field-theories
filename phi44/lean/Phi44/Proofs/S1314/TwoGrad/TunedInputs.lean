module

public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S8b.Exports
public import Phi44.Defs.S9.TunedFlow

/-!
# Coupling and zero-wave estimates on the tuned torus

These are the consequences of Theorem 8.15 and (S4) used at
lines 5234 and 5250 of Lemma 14.4.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.TwoGrad

private theorem tuned_coords_at_mass {b Q M : ℕ} [NeZero b] [NeZero Q]
    {θ g a z : ℝ} (s : Stop b θ M) (hdepth : s.n = M)
    {ν r c ν' r' c' : ℕ → ℝ → ℝ}
    (hu : UniqueFlowCoords b Q M θ g s.sched s.n (Set.Ioo a z))
    (h₁ : IsFlowCoords b Q M θ g s.sched s.n (Set.Ioo a z) ν r c)
    {mass : ℝ} (hmass : mass ∈ Set.Ioo a z)
    (h₂ : IsFlowCoords b Q M θ g s.sched M {mass} ν' r' c')
    (n : ℕ) (hn : n ≤ M) :
    c n mass = c' n mass := by
  have hn' : n ≤ s.n := hdepth.symm ▸ hn
  have h₁' : IsCoords b n (levelSide Q b M n) θ (s.sched n)
      (flowEnergy b Q M mass g n) (ν n mass, r n mass, c n mass).1
      (ν n mass, r n mass, c n mass).2.1 (ν n mass, r n mass, c n mass).2.2 := h₁ n hn' mass hmass
  have h₂' : IsCoords b n (levelSide Q b M n) θ (s.sched n)
      (flowEnergy b Q M mass g n) (ν' n mass, r' n mass, c' n mass).1
      (ν' n mass, r' n mass, c' n mass).2.1 (ν' n mass, r' n mass, c' n mass).2.2 :=
    h₂ n hn mass (Set.mem_singleton mass)
  exact congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) ((hu n hn' mass hmass).unique h₁' h₂')

/-- Two-sided bounds for the couplings and the inverse squared
norm of the zero wave, in the order of the tuned setup. -/
public theorem tuned_inputs (hTune : TunedMass.Stmt) (hFlow : FlowExports.Stmt) :
    TunedSetup.Eventually fun D => ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ B > (0 : ℝ),
      ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M →
        (∀ n ≤ M, c / (g⁻¹ + n) ≤ T.coup M n ∧ T.coup M n ≤ C / (g⁻¹ + n)) ∧
        MemLp (wave 0) 2 (T.gibbs M) ∧ 0 < sqNorm (T.gibbs M) (wave 0) ∧
        (sqNorm (T.gibbs M) (wave 0)).toReal⁻¹ ≤ B / (D.ell M) ^ 2 := by
  obtain ⟨_, _, hFlow⟩ := hFlow
  obtain ⟨ϱ, hTune⟩ := hTune.exists
  unfold TunedSetup.Eventually
  filter_upwards [hTune] with κ hTune
  obtain ⟨δ, hTune⟩ := hTune.exists
  obtain ⟨Λ, hTune⟩ := hTune.exists
  obtain ⟨ϱ', hTune, hFlow⟩ := (hTune.and hFlow).exists
  filter_upwards [hTune, hFlow, eventually_ge_atTop (3 : ℕ)] with b hTune hFlow hb
  intro bpos hodd
  let : NeZero b := ⟨bpos.ne'⟩
  filter_upwards [hTune hodd, hFlow hodd, Ioo_mem_nhdsGT zero_lt_one] with θ hTune hFlow hθ
  intro Q Qpos hratio
  let : NeZero Q := ⟨Qpos.ne'⟩
  obtain ⟨Λ', hTune⟩ := hTune.exists
  obtain ⟨ς, hTune⟩ := hTune.exists
  obtain ⟨K, hTune⟩ := (hTune Q hratio).exists
  obtain ⟨c, hc, C, hC, hTune⟩ := hTune
  filter_upwards [hTune, hFlow Q hratio] with Cbar hTune hFlow
  filter_upwards [hTune, hFlow] with K' hTune hFlow
  obtain ⟨B, hB, hFlow⟩ := hFlow
  refine ⟨c, hc, C, hC, B, hB, ?_⟩
  filter_upwards [hTune, hFlow] with g hTune hFlow
  intro T M hM
  let s := Stop.last b θ M hM hb hodd hratio.1
  obtain ⟨a, z, ha, hz, hU, hInfo⟩ :=
    (hTune M s).2 (T.lam M) (T.isTunedMass M hM)
  obtain ⟨ν, rem, gm, hCoords⟩ := hU.exists_isFlowCoords
  obtain ⟨rem', hTCoords⟩ := T.isFlowCoords M hM
  have hInfo' := hInfo ν rem gm hCoords
  refine ⟨?_, ?_⟩
  · intro n hn
    have hcoup := tuned_coords_at_mass s rfl hU hCoords ⟨ha, hz⟩ hTCoords n hn
    rw [← hcoup]
    exact ⟨(hInfo'.2.2.2.2 n hn).2.2.2.1, (hInfo'.2.2.2.2 n hn).2.2.2.2.1⟩
  · have hh := hFlow M s (T.lam M) (T.isTunedMass M hM) (fun n _ => T.nu M n)
      rem' (fun n _ => T.coup M n) hTCoords 0 (Nat.zero_le _)
    obtain ⟨hLp, hpos, _, hnorm⟩ := hh.2.2.2.2.1 0
    refine ⟨hLp, hpos, ?_⟩
    have ho : omegaSymbol (torusMomentum (0 : TorusSite (levelSide Q b M 0))) = 0 := by
      simp [omegaSymbol, torusMomentum]
    rw [ho, zero_add] at hnorm
    have h₁ : B * (θ / ((b : ℝ) ^ M) ^ 2) ≤ B / ((b : ℝ) ^ M) ^ 2 := by
      rw [← mul_div_assoc]
      have hBθ : B * θ ≤ B := (mul_le_mul_of_nonneg_left hθ.2.le hB.le).trans_eq (mul_one B)
      exact div_le_div_of_nonneg_right hBθ (sq_nonneg _)
    exact hnorm.trans h₁

end Phi44.Proofs.TwoGrad
