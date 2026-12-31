module

public import SigmaModel.Statements.Mass.Plane
public import SigmaModel.Proofs.Excess.Slope.Grid
public import SigmaModel.Proofs.Model.Literal.GridRemaining

/-! Grid level for MassPlaneAngleWitness, L6625–L6628. -/

public section

open Filter

namespace SigmaModel.MassPlaneWitness

theorem grid_choice {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) {H B₀ : ℝ}
    (hH : 2 ≤ H) :
    ∃ d β₀ : ℝ, 0 < d ∧ 0 < β₀ ∧ ∀ β ≥ β₀,
      ∃ (B : ℕ → ℝ) (j : ℕ), MassGridData n L H β B j ∧ B₀ ≤ B j ∧
        d * rBeta n β ≤ (L ^ j : ℕ) := by
  let H' := max H B₀
  have hb : (2 * Real.pi)⁻¹ ≤ H := by
    have hp : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    exact (inv_le_one_of_one_le₀ hp).trans (by linarith)
  have hHH' : H ≤ H' := le_max_left _ _
  obtain ⟨d, C, hd, _, hgrid⟩ := grid_compare hn hL H'
  obtain ⟨b, hb'⟩ := eventually_atTop.mp hgrid
  refine ⟨d, max H' b, hd, by dsimp [H']; linarith [le_max_left H B₀, le_max_left H' b], ?_⟩
  intro β hβ
  have hβ' : H' ≤ β := (le_max_left _ _).trans hβ
  have hβH := hHH'.trans hβ'
  have hlog : 0 < Real.log L := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  have hmono := logLength_strictMonoOn hn
  let N := gridTop n L H β
  let j := gridTop n L H' β
  have hj : j ≤ N := by
    apply Nat.floor_mono
    apply div_le_div_of_nonneg_right _ hlog.le
    have := hmono.monotoneOn hb (hb.trans hHH') hHH'
    linarith
  have hex : ∀ i : ℕ, i ≤ N → ∃ b, IsRemaining n β ((L : ℝ)^i) b ∧ H ≤ b :=
    fun i hi => GridRemaining.proof n hn L (by omega) H β hb hβH i hi
  classical
  let B (i : ℕ) := if hi : i ≤ N then (hex i hi).choose else β
  have hB (i : ℕ) (hi : i ≤ N) : IsRemaining n β ((L : ℝ)^i) (B i) ∧ H ≤ B i := by
    simpa only [B, dite_eq_left hi] using (hex i hi).choose_spec
  obtain ⟨b', hbR, hbH⟩ := GridRemaining.proof n hn L (by omega) H' β
    (hb.trans hHH') hβ' j le_rfl
  have he := isRemaining_unique hn (hB j hj).1 hbR
  exact ⟨B, j, ⟨hβH, hj, fun i hi => (hB i hi).1⟩,
    (le_max_right H B₀).trans (he ▸ hbH),
    (hb' β ((le_max_right _ _).trans hβ)).1⟩

end SigmaModel.MassPlaneWitness
