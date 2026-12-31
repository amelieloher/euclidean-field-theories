module

public import SigmaModel.Proofs.Obs.Grid.Differences
import SigmaModel.Proofs.Obs.Grid.Geometry
import SigmaModel.Proofs.Obs.Grid.OrdinaryWeight
import SigmaModel.Proofs.Obs.Grid.Paths

/-!
# Fixed-side grid bounds for `DriftFiniteSide`

The kinetic normalization of L2308 and L2664 uses the ordinary grid. Here
the weight constants may depend on the particular side, including `L = 8`.
-/

public section

namespace SigmaModel.DriftFiniteSide

private theorem ordinary_centre_positive {φ : ℝ → ℝ} (hφ : IsBump φ) {L : ℕ} (hL : 8 ≤ L) :
    0 < ∑ x ∈ (ordinaryGrid φ L).block, (ordinaryGrid φ L).rawWeight x := by
  let g := ordinaryGrid φ L
  have hLpos : 0 < L := by omega
  let x : Lattice := fun _ => ((L / 2 : ℕ) : ℤ)
  have hx : x ∈ g.block := by
    rw [ObsGrid.ordinary_mem_block φ hLpos]
    intro μ
    change 0 ≤ ((L / 2 : ℕ) : ℤ) ∧ ((L / 2 : ℕ) : ℤ) < L
    omega
  have hc (μ : Fin 2) :
      g.coord x μ = (((L / 2 : ℕ) : ℝ) - ((L : ℝ) - 1) / 2) / L := by
    obtain ⟨h₁, h₂⟩ := ObsGrid.coord_formulas g x
    have hcast : (((L : ℤ) / 2 : ℤ) : ℝ) = ((L / 2 : ℕ) : ℝ) := by
      have hi : (L : ℤ) / 2 = ((L / 2 : ℕ) : ℤ) := by omega
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) hi
    fin_cases μ
    · change g.coord x 0 = _
      rw [h₁]
      simp [g, x, ordinaryGrid, StepGrid.centre, StepGrid.twiceCentre, hcast]
      field_simp
    · change g.coord x 1 = _
      rw [h₂]
      simp [g, x, ordinaryGrid, StepGrid.centre, StepGrid.twiceCentre, hcast]
      field_simp
  have hn₁ : (L : ℝ) ≤ 2 * ((L / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show L ≤ 2 * (L / 2) + 1 by omega)
  have hn₂ : 2 * ((L / 2 : ℕ) : ℝ) ≤ L := by
    exact_mod_cast (show 2 * (L / 2) ≤ L by omega)
  have hn₃ : (8 : ℝ) ≤ L := by exact_mod_cast hL
  have hn (μ : Fin 2) : |g.coord x μ| ≤ 0.1 := by
    rw [hc, abs_of_nonneg (div_nonneg (by linarith) (by positivity)), div_le_iff₀ (by positivity)]
    linarith
  have hy (y : Lattice) : 0 ≤ g.rawWeight y := by
    unfold StepGrid.rawWeight
    split_ifs
    · exact mul_nonneg (hφ.nonneg _) (hφ.nonneg _)
    · exact le_rfl
  refine Finset.sum_pos' (fun y _ => hy y) ⟨x, hx, ?_⟩
  rw [StepGrid.rawWeight, ite_eq_left (Finset.mem_filter.mp hx).2]
  exact mul_pos (hφ.pos _ (hn 0)) (hφ.pos _ (hn 1))

theorem ordinary_grid_regular {φ : ℝ → ℝ} (hφ : IsBump φ) {L : ℕ} (hL : 8 ≤ L) :
    ∃ A, (ordinaryGrid φ L).IsRegular A := by
  let g := ordinaryGrid φ L
  have hLpos : 0 < L := by omega
  have hLr : 0 < (L : ℝ) := by exact_mod_cast hLpos
  have hg : g.IsLawful := ordinaryGrid_isLawful φ hLpos
  have hm : 0 < ∑ x ∈ g.block, g.rawWeight x := ordinary_centre_positive hφ hL
  let c := (∑ x ∈ g.block, g.rawWeight x) / (L : ℝ) ^ 2
  have hc : 0 < c := div_pos hm (sq_pos_of_pos hLr)
  have hmass : c * (g.side : ℝ) ^ 2 ≤ ∑ x ∈ g.block, g.rawWeight x := by
    rw [show (g.side : ℝ) = L from rfl]
    exact (div_mul_cancel₀ _ (sq_pos_of_pos hLr).ne').le
  obtain ⟨B, _, hB⟩ := GridInstances.uniform_differences hφ hc
  obtain ⟨hw, hd⟩ := hB g hg rfl hmass
  refine ⟨fun i => max 8 (B i), ⟨hg, hφ, hm, ?_, ?_, ?_⟩⟩
  · intro x
    exact (hw x).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  · intro ds S
    exact (hd ds S).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  · intro x hx y hy
    obtain ⟨k, v, hk, h0, h1, hmem, hstep⟩ := GridInstances.ordinary_paths φ hLpos x hx y hy
    exact ⟨k, v, hk.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      h0, h1, hmem, hstep⟩

end SigmaModel.DriftFiniteSide
