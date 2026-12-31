module

public import SigmaModel.Statements.Obs.Grid
import SigmaModel.Proofs.Obs.Grid.Differences
import SigmaModel.Proofs.Obs.Grid.Inclined
import SigmaModel.Proofs.Obs.Grid.Mass
import SigmaModel.Proofs.Obs.Grid.Paths

/-!
# GridInstances (L763, L853, L6652–L6665)

One sequence of constants controls both grids. The only parity restriction is for the
inclined-grid arithmetic, where L6654 uses even scales.
-/

public section

namespace SigmaModel

namespace GridInstances

private theorem regular_of_bounds {g : StepGrid} (hg : g.IsLawful) (hφ : IsBump g.bump)
    (B : ℕ → ℝ) (hm : 0 < ∑ z ∈ g.block, g.rawWeight z)
    (hw : ∀ x, g.weight x ≤ B 0 / (g.side : ℝ) ^ 2)
    (hd : ∀ (ds : List (Fin 2)) (S : Finset Lattice),
      ∑ x ∈ S, |latticeDiff ds g.weight x| ≤ B ds.length / (g.side : ℝ) ^ ds.length)
    (hp : ∀ x ∈ g.block, ∀ y ∈ g.block, ∃ (k : ℕ) (v : ℕ → Lattice),
      (k : ℝ) ≤ 8 * g.side ∧ v 0 = x ∧ v k = y ∧
      (∀ j ≤ k, v j ∈ g.block) ∧ ∀ j < k, stepNorm (v (j + 1) - v j) = 1) :
    g.IsRegular (fun j => max 8 (B j)) := by
  refine ⟨hg, hφ, hm, fun x => (hw x).trans ?_, fun ds S => (hd ds S).trans ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  · exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  · intro x hx y hy
    obtain ⟨k, v, hk, h₀, h₁, h₂, h₃⟩ := hp x hx y hy
    exact ⟨k, v, hk.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)),
      h₀, h₁, h₂, h₃⟩

end GridInstances

theorem GridInstances.proof : GridInstances.Stmt := by
  intro φ hφ
  obtain ⟨c, hc, hm⟩ := GridInstances.uniform_mass hφ
  obtain ⟨B, _, hd⟩ := GridInstances.uniform_differences hφ hc
  have regular (g : StepGrid) (hg : g.IsLawful) (he : g.bump = φ) (hl : 80 ≤ g.side)
      (hp : ∀ x ∈ g.block, ∀ y ∈ g.block, ∃ (k : ℕ) (v : ℕ → Lattice),
        (k : ℝ) ≤ 8 * g.side ∧ v 0 = x ∧ v k = y ∧
        (∀ j ≤ k, v j ∈ g.block) ∧ ∀ j < k, stepNorm (v (j + 1) - v j) = 1) :
      g.IsRegular fun j => max 8 (B j) := by
    have hraw := hm g hg he hl
    have hside : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
    have hpos : 0 < c * (g.side : ℝ) ^ 2 := by positivity
    obtain ⟨hweight, hdiff⟩ := hd g hg he hraw
    exact GridInstances.regular_of_bounds hg (he.symm ▸ hφ) B
      (hpos.trans_le hraw) hweight hdiff hp
  refine ⟨fun j => max 8 (B j), 80, fun L hL => ?_⟩
  have hL' : 0 < L := by omega
  refine ⟨regular _ (ordinaryGrid_isLawful φ hL') rfl hL
    (GridInstances.ordinary_paths φ hL'), ⟨rfl, rfl⟩, fun he => ?_⟩
  exact regular _ (GridInstances.Inclined.lawful φ hL' he) rfl
    (by change 80 ≤ 5 * L; omega) (GridInstances.inclined_paths φ hL' he)

end SigmaModel
