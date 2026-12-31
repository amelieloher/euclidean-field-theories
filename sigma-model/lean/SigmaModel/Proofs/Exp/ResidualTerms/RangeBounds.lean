module

public import SigmaModel.Statements.Exp.Terms
import SigmaModel.Proofs.Obs.TorusStep.SiteDist
import SigmaModel.Proofs.Obs.TorusStep.Distance
import SigmaModel.Proofs.Obs.Grid.IndexSpread
import SigmaModel.Proofs.Obs.Loads.Distance

/-!
# Projection of elementary residual links (L1598–L1604, L1621)

The window covariance has the window range. Multiplying it by the precision
in the defect doubles the range at most. Each such fine link projects to a short
edge of the raw block graph.
-/

public section

namespace SigmaModel.ResidualWalks

open Classical
open scoped Matrix

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

theorem windowCov_range (A : G → G → ℝ) (T : Periods G) (E : Finset G)
    (r v : ℝ) (x y : G) (h : r < T.dist x y) :
    windowCov A T.dist E r v x y = 0 := by
  obtain ⟨D, _, hd⟩ := TorusSiteDist.proof
  have hsym := (hd G T).symm x y
  have h₁ : ¬ (x ∈ window T.dist E r y ∧ y ∈ window T.dist E r y) := by
    simp only [window, Finset.mem_filter]
    exact fun hxy => (not_le_of_gt h) hxy.1.2
  have h₂ : ¬ (y ∈ window T.dist E r x ∧ x ∈ window T.dist E r x) := by
    simp only [window, Finset.mem_filter]
    exact fun hyx => (not_le_of_gt h) (hsym ▸ hyx.1.2)
  simp [windowCov, windowInv, h₁, h₂]

theorem windowDefect_range (A : G → G → ℝ) (T : Periods G) (E : Finset G)
    (r : ℝ) (hr : 0 ≤ r) (v : ℝ) (hrange : ∀ x y, A x y ≠ 0 → T.dist x y ≤ r)
    (x y : G) (h : 2 * r < T.dist x y) :
    windowDefect A T.dist E r v x y = 0 := by
  obtain ⟨D, _, hd⟩ := TorusSiteDist.proof
  have hdist := hd G T
  have hne : x ≠ y := by
    intro he
    subst y
    linarith [hdist.self x]
  unfold windowDefect
  split
  · simp only [sub_zero]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hz : T.dist z y ≤ r
    · have hfar : r < T.dist x z := by linarith [hdist.triangle x z y]
      have hAz : A x z = 0 := by
        by_contra hn
        exact (not_le_of_gt hfar) (hrange x z hn)
      have hn : x ≠ z := by intro he; subst z; linarith [hdist.self x]
      simp [hAz, hn]
    · rw [windowCov_range A T E r v _ _ (lt_of_not_ge hz), mul_zero]
  · rfl

/-- The lifted index does not change modulo the coarse periods when a lift is changed. -/
private theorem block_index (g : StepGrid) (hg : g.IsLawful) (T : Periods G) (T' : Periods G')
    (hc : T.IsCoarse g T') (x : G) (a : Lattice) (ha : T.proj a = x) :
    T'.proj (g.index a) = T.blockOf g T' x := by
  have he : T.proj (T.lift x - a) = 0 := by rw [map_sub, T.proj_lift, ha, sub_self]
  obtain ⟨p, hp, hpeq⟩ := (hc _).mp he
  have h : T.lift x = a + g.mat *ᵥ p := by
    rw [← hpeq]
    abel
  unfold Periods.blockOf
  rw [h, hg.index_add, map_add, hp, add_zero]

theorem block_graph_distance (g : StepGrid) (hg : g.IsLawful) (T : Periods G)
    (T' : Periods G') (hc : T.IsCoarse g T') (x y : G) :
    (T'.graphDist (T.blockOf g T' x) (T.blockOf g T' y) : ℝ) ≤
      4 * (1 + T.dist x y / g.side) := by
  obtain ⟨z, hz, hd⟩ := ObsTorus.exists_shortest T x y
  let a := T.lift x
  let b := a + z
  have ha : T.proj a = x := T.proj_lift x
  have hb : T.proj b = y := by
    dsimp [b]
    rw [map_add, ha, hz]
    abel
  have hp := ObsLoads.graphDist_le T' (x := T.blockOf g T' x)
    (y := T.blockOf g T' y) (z := g.index b - g.index a) (by
      rw [map_sub, block_index g hg T T' hc y b hb, block_index g hg T T' hc x a ha])
  refine (Nat.cast_le.mpr hp).trans ?_
  have h := (IndexSpread.proof g hg b a).1
  have hba : b - a = z := by dsimp [b]; abel
  rw [hba, hd] at h
  exact h

theorem short_link_projects (g : StepGrid) (hg : g.IsLawful) (T : Periods G) (T' : Periods G')
    (hc : T.IsCoarse g T') (M : ℕ) (hM : 100 * g.side ≤ M)
    (x y : G) (hxy : T.dist x y ≤ 2 * (M / 10 ^ 5 : ℕ)) :
    T'.graphDist (T.blockOf g T' x) (T.blockOf g T' y) ≤ M / g.side := by
  have h := block_graph_distance g hg T T' hc x y
  have hs : 0 < (g.side : ℝ) := by exact_mod_cast hg.side_pos
  have hdiv : ((M / 10 ^ 5 : ℕ) : ℝ) * 10 ^ 5 ≤ M := by
    exact_mod_cast Nat.div_mul_le_self M (10 ^ 5)
  have hM' : 100 * (g.side : ℝ) ≤ M := by exact_mod_cast hM
  apply (Nat.le_div_iff_mul_le hg.side_pos).mpr
  have h' := (le_div_iff₀ hs).mp (show
    (T'.graphDist (T.blockOf g T' x) (T.blockOf g T' y) : ℝ) ≤
      (4 * (g.side : ℝ) + 4 * T.dist x y) / g.side by
    refine h.trans_eq ?_
    field_simp)
  exact_mod_cast (show (T'.graphDist (T.blockOf g T' x) (T.blockOf g T' y) : ℝ) *
    g.side ≤ M by linarith)

end SigmaModel.ResidualWalks
