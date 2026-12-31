module

public import SigmaModel.Proofs.Step.FormalContraction.KernelBounds
public import SigmaModel.Proofs.Obs.Covariance.Covariance
public import SigmaModel.Statements.Exp.Scales
public import SigmaModel.Statements.Step.LowExpansionAssembly

/-! Uniform exact-kernel budgets for LowKernelRows and LowKernelConnected (L2040–L2055). -/

public section

namespace SigmaModel.LowKernelEstimates

open FormalContraction

/-- Exact kernels and their common absolute budget, fixed with the grid scale. -/
structure RegularBounds (X : StepData) (K : ℝ) : Prop where
  lawful : X.g.IsLawful
  side : (X.g.side : ℝ) ≤ K
  exact : X.O.IsExact unitStep unitStep X.S.c₀
  small : X.O.SmallOn X.g Periods.plane Periods.plane K⁻¹ K

theorem RegularBounds.mono {X : StepData} {K K' : ℝ} (h : RegularBounds X K)
    (hK : 1 ≤ K) (hKK : K ≤ K') : RegularBounds X K' :=
  ⟨h.lawful, h.side.trans hKK, h.exact, smallOn_bound_mono
    (smallOn_rate_mono h.small (inv_anti₀ (zero_lt_one.trans_le hK) hKK)) hKK⟩

/-- The exact kernel budget is uniform in the scales of the observation. -/
theorem regular_bounds (hPrediction : Prediction.Stmt) (n : ℕ) (Cl : StepClass)
    (_hn : 3 ≤ n) (hCl : Cl.IsValid) :
    Uniformly n Cl fun _ K X => RegularBounds X K := by
  obtain ⟨cP, BP, L₀, hcP, hBP, hPred⟩ := hPrediction Cl.A Cl.F
  refine ⟨0, max L₀ 2, 0, ?_⟩
  intro L hL σ a
  have hL₀ := (le_max_left L₀ 2).trans hL
  have hL₂ := (le_max_right L₀ 2).trans hL
  obtain ⟨c₁, B₁, hc₁, _, hB₁, hsmall₁⟩ :=
    class_smallOn Covariance.proof Cl hCl cP BP hcP hBP L (by omega) 1 one_pos
  obtain ⟨c₂, B₂, hc₂, _, hB₂, hsmall₂⟩ :=
    class_smallOn Covariance.proof Cl hCl cP BP hcP hBP (5 * L) (by omega) 1 one_pos
  let K : ℝ := 1 + B₁ + B₂ + c₁⁻¹ + c₂⁻¹ + 5 * L
  have hK : 1 ≤ K := by
    dsimp [K]
    linarith [inv_pos.mpr hc₁, inv_pos.mpr hc₂, Nat.cast_nonneg (α := ℝ) L]
  have hB₁K : B₁ ≤ K := by dsimp [K]; linarith [inv_pos.mpr hc₁, inv_pos.mpr hc₂]
  have hB₂K : B₂ ≤ K := by dsimp [K]; linarith [inv_pos.mpr hc₁, inv_pos.mpr hc₂]
  have hK₁ : K⁻¹ ≤ c₁ := by
    have h := inv_anti₀ (inv_pos.mpr hc₁) (show c₁⁻¹ ≤ K by
      dsimp [K]; linarith [inv_pos.mpr hc₂])
    simpa using h
  have hK₂ : K⁻¹ ≤ c₂ := by
    have h := inv_anti₀ (inv_pos.mpr hc₂) (show c₂⁻¹ ≤ K by
      dsimp [K]; linarith [inv_pos.mpr hc₁])
    simpa using h
  refine ⟨1, le_rfl, fun W _ => ⟨1, le_rfl, fun Kc _ =>
    ⟨K, hK, fun P _ => ⟨0, fun H _ k _ X hX => ?_⟩⟩⟩⟩
  obtain ⟨ε, κ, C, hS, hO, _⟩ := hX.kernels
  have hside : L ≤ X.g.side := by rcases hX.side with h | h <;> omega
  have hside' : (X.g.side : ℝ) ≤ K := by
    have hs : (X.g.side : ℝ) ≤ 5 * L := by
      exact_mod_cast (show X.g.side ≤ 5 * L by rcases hX.side with h | h <;> omega)
    exact hs.trans (by dsimp [K]; linarith [inv_pos.mpr hc₁, inv_pos.mpr hc₂])
  obtain ⟨hpd, _, _⟩ := hPred X.g hO.grid (hL₀.trans hside) κ C hO.form hO.cov
  rw [← hO.step.2.1] at hpd
  have hp : KernelLe (fun x Y => X.g.centreDist x Y / X.g.side) cP
      X.O.pred BP (BP * (X.g.side : ℝ)^2) := by
    simpa [latticeDiff] using hpd [] (by simp)
  refine ⟨hO.grid.lawful, hside', ?_, ?_⟩
  · rw [hS]
    exact hO.exact
  · rcases hX.side with h | h
    · exact smallOn_bound_mono (smallOn_rate_mono
        (hsmall₁ X.g h X.O κ C (ε X.lvl) (ε (X.lvl + 1)) hO hp) hK₁) hB₁K
    · exact smallOn_bound_mono (smallOn_rate_mono
        (hsmall₂ X.g h X.O κ C (ε X.lvl) (ε (X.lvl + 1)) hO hp) hK₂) hB₂K

end SigmaModel.LowKernelEstimates
