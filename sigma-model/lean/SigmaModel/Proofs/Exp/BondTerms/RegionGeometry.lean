module

public import SigmaModel.Proofs.Exp.BondTerms.FineGeometry
public import SigmaModel.Defs.Exp.Step
import SigmaModel.Proofs.Obs.Fold.BlockSupport
import SigmaModel.Proofs.Obs.Grid.IndexSpread

/-!
# Membership of the fine and coarse stencils in the region (L1407, L1471)
For BondTermsSmall.
-/

public section

namespace SigmaModel.BondTerms

open ObsTorus
open scoped Matrix

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {g : StepGrid} (T : Periods G) (T' : Periods G')

theorem parent_project (hg : g.IsLawful) (hc : T.IsCoarse g T') (x : Lattice) :
    T.blockOf g T' (T.proj x) = T'.proj (g.index x) := by
  have hp : T.proj (T.lift (T.proj x) - x) = 0 := by rw [map_sub, T.proj_lift, sub_self]
  obtain ⟨Y, hY, he⟩ := (hc _).mp hp
  change T'.proj (g.index (T.lift (T.proj x))) = _
  rw [show T.lift (T.proj x) = x + g.mat *ᵥ Y by rw [← he]; abel,
    hg.index_add, map_add, hY, add_zero]

theorem site_project (hc : T.IsCoarse g T') (Y k : Lattice) :
    T.siteOf g T' (T'.proj Y) k = T.proj (g.mat *ᵥ Y + k) := by
  have h := base_project hc Y
  simp only [Periods.siteOf, add_zero] at h
  unfold Periods.siteOf
  rw [map_add, map_add, h]

theorem parent_mem (hg : g.IsLawful) {a x : Lattice} {o : G'} {M : ℕ}
    (ha : T'.proj a = o) (hx : euclNorm (x - g.mat *ᵥ a) ≤ M) :
    T'.proj (g.index x) ∈ wide g T' M 1 {o} := by
  have hl : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  have hbase : euclNorm (x - g.mat *ᵥ g.index x) ≤ 2 * g.side := by
    linarith [base_displacement hg x (g.index x), (IndexSpread.proof g hg x x).2.1]
  have hnorm := norm_sub_triangle (g.mat *ᵥ g.index x) x (g.mat *ᵥ a)
  rw [← neg_sub x (g.mat *ᵥ g.index x), euclNorm_neg, ← Matrix.mulVec_sub, norm_mat hg] at hnorm
  have hh : g.side * euclNorm (g.index x - a) ≤ M + 2 * g.side := by linarith
  apply wide_proj_mem T' g ha
  have hs : euclNorm (g.index x - a) ≤ (M : ℝ) / g.side + 2 := by
    rw [show (M : ℝ) / g.side + 2 = (M + 2 * (g.side : ℝ)) / g.side by field_simp]
    exact (le_div_iff₀ hl).mpr (by rwa [mul_comm])
  linarith

theorem site_mem_of_parent (hg : g.IsLawful) (hc : T.IsCoarse g T') (x : Lattice)
    (B : Finset G') (h : T'.proj (g.index x) ∈ B) :
    T.proj x ∈ sitesOf g T T' B := by
  classical
  let Y := g.index x
  let k := x - g.mat *ᵥ Y
  have hk : k ∈ g.block := by
    apply (ObsFold.mem_block hg k).mpr
    have he : k = x + g.mat *ᵥ (-Y) := by simp [k, Matrix.mulVec_neg, sub_eq_add_neg]
    rw [he, hg.index_add]
    simp [Y]
  refine Finset.mem_biUnion.mpr ⟨T'.proj Y, h, Finset.mem_image.mpr ⟨k, hk, ?_⟩⟩
  rw [site_project T T' hc, show g.mat *ᵥ Y + k = x by dsimp [k]; abel]

theorem fineEdge_mem (hg : g.IsLawful) (hc : T.IsCoarse g T') {a : Lattice}
    {o : G'} {M : ℕ} (ha : T'.proj a = o) (e : EdgeOf Lattice)
    (he : euclNorm (e.1 - g.mat *ᵥ a) + 1 ≤ M) (B : Finset G')
    (hB : wide g T' M 1 {o} ⊆ B) :
    (T.proj e.1, e.2) ∈ T.bondsIn (sitesOf g T T' B) := by
  classical
  have h0 : euclNorm (e.1 - g.mat *ᵥ a) ≤ M := by linarith
  have h1 : euclNorm (e.1 + unitStep e.2 - g.mat *ᵥ a) ≤ M := by
    have h := euclNorm_add_le (e.1 - g.mat *ᵥ a) (unitStep e.2)
    rw [norm_unit] at h
    have heq : e.1 + unitStep e.2 - g.mat *ᵥ a = (e.1 - g.mat *ᵥ a) + unitStep e.2 := by abel
    rw [heq]
    exact h.trans he
  unfold Periods.bondsIn
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨site_mem_of_parent T T' hg hc e.1 B (hB (parent_mem T' hg ha h0)),
      Finset.mem_univ _⟩, ?_⟩
  change T.proj e.1 + T.step e.2 ∈ _
  rw [Periods.step, ← map_add]
  exact site_mem_of_parent T T' hg hc _ B (hB (parent_mem T' hg ha h1))

theorem coarseSite_mem (hg : g.IsLawful) {a Y : Lattice} {o : G'} {M : ℕ}
    (ha : T'.proj a = o) (hY : euclNorm (g.mat *ᵥ Y - g.mat *ᵥ a) ≤ M) :
    T'.proj Y ∈ wide g T' M 1 {o} := by
  have hl : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  rw [← Matrix.mulVec_sub, norm_mat hg] at hY
  apply wide_proj_mem T' g ha
  have h : euclNorm (Y - a) ≤ (M : ℝ) / g.side :=
    (le_div_iff₀ hl).mpr (by rwa [mul_comm])
  linarith

theorem coarseEdge_mem (hg : g.IsLawful) {a : Lattice} {o : G'} {M : ℕ}
    (ha : T'.proj a = o) (e : EdgeOf Lattice)
    (he : euclNorm (g.mat *ᵥ e.1 - g.mat *ᵥ a) ≤ M) (B : Finset G')
    (hB : wide g T' M 1 {o} ⊆ B) :
    (T'.proj e.1, e.2) ∈ T'.bondsIn B := by
  classical
  have hl : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  rw [← Matrix.mulVec_sub, norm_mat hg] at he
  have h : euclNorm (e.1 - a) ≤ (M : ℝ) / g.side :=
    (le_div_iff₀ hl).mpr (by rwa [mul_comm])
  have hmem := projected_bond_mem T' g (M := M) ha e (by linarith)
  unfold Periods.bondsIn at hmem ⊢
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨hB (Finset.mem_product.mp (Finset.mem_filter.mp hmem).1).1,
      Finset.mem_univ _⟩, hB (Finset.mem_filter.mp hmem).2⟩

theorem coarsePlaquette_mem (hg : g.IsLawful) {a Y : Lattice} {o : G'} {M : ℕ}
    (ha : T'.proj a = o)
    (hY : euclNorm (g.mat *ᵥ Y - g.mat *ᵥ a) ≤ M) (B : Finset G')
    (hB : wide g T' M 1 {o} ⊆ B) : T'.proj Y ∈ T'.plaquettesIn B := by
  classical
  have hl : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  rw [← Matrix.mulVec_sub, norm_mat hg] at hY
  have h : euclNorm (Y - a) ≤ (M : ℝ) / g.side :=
    (le_div_iff₀ hl).mpr (by rwa [mul_comm])
  have hstep (i : Fin 2) : euclNorm (Y + unitStep i - a) ≤ (M : ℝ) / g.side + 1 := by
    have he := euclNorm_add_le (Y - a) (unitStep i)
    rw [norm_unit] at he
    rw [show Y + unitStep i - a = (Y - a) + unitStep i by abel]
    linarith
  have htwo : euclNorm (Y + unitStep 0 + unitStep 1 - a) ≤ (M : ℝ) / g.side + 2 := by
    have he := euclNorm_add_le (Y + unitStep 0 - a) (unitStep 1)
    rw [norm_unit] at he
    rw [show Y + unitStep 0 + unitStep 1 - a = (Y + unitStep 0 - a) + unitStep 1 by abel]
    linarith [hstep 0]
  unfold Periods.plaquettesIn
  refine Finset.mem_filter.mpr ⟨hB (wide_proj_mem T' g ha (h.trans (by linarith))), ?_⟩
  simp only [Periods.step, ← map_add]
  exact ⟨hB (wide_proj_mem T' g ha ((hstep 0).trans (by linarith))),
    hB (wide_proj_mem T' g ha ((hstep 1).trans (by linarith))),
    hB (wide_proj_mem T' g ha (htwo.trans (by linarith)))⟩

end SigmaModel.BondTerms
