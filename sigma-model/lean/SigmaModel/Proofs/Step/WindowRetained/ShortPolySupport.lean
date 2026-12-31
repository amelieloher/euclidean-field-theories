module

public import SigmaModel.Proofs.Exp.PolynomialTerms.Graph
public import SigmaModel.Proofs.Exp.PolynomialTerms.Load
public import SigmaModel.Proofs.Step.WindowRetained.ShortWalkSupport

/-! Polynomial displacements larger than a fixed fraction of M are the only ones
whose supports can leave the short origin buffer, L2050–L2056. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset ExpPolynomialTerms ExpMarginals LocSiteSums

/-- All templates of sufficiently small radius have short support, uniformly over
the grid and ambient fine group. -/
theorem short_poly_support : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G'] {n : ℕ}
      (X : StepOn 𝕜 n G G') (_hg : X.g.IsLawful) (_hc : X.T.IsCoarse X.g X.T'),
      100 * (X.g.side : ℝ) ≤ X.M → C ≤ X.M →
      ∀ {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) (x : G),
        (polyRadius r : ℝ) ≤ X.M / C →
        let o := X.T.blockOf X.g X.T' x;
        let P := blocksOf X.g X.T X.T' (X.T.sites (X.polyEdges r x));
        wide X.g X.T' X.M 20 (insert o P) ⊆ wide X.g X.T' X.M 22 {o} := by
  obtain ⟨C₀,hC₀,hload⟩ := LoadSize.proof
  let C := 1000 * (C₀ + 1)
  have hC : 1 ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro 𝕜 G G' _ _ _ n X hg hc hM hCM h r x hr o P
  let Q := X.T.sites (X.polyEdges r x)
  have hx : x ∈ Q := anchor_mem X r x
  have hcard := poly_sites_card X r x
  have hL := fine_load_real X.T hx (poly_sites_conn X r x) 1 (by norm_num)
  have hL' : (X.T.load 1 Q : ℝ) ≤ 1 + 64 * (polyRadius r : ℝ) := by
    have hcard' : (Q.card : ℝ) ≤ 32 * (polyRadius r : ℝ) := by exact_mod_cast hcard
    simpa using hL.trans (by norm_num; linarith)
  have hd (y : G) (hy : y ∈ Q) : X.T.dist x y ≤ X.M / 2 := by
    have he := (hload G X.T 1 Q (by norm_num)).2.2.2.2 x hx y hy
    have h₁ : C₀ * (polyRadius r : ℝ) ≤ X.M / 1000 := by
      have hr' := (le_div_iff₀ (zero_lt_one.trans_le hC)).mp hr
      dsimp [C] at hr'
      nlinarith only [hr', Nat.cast_nonneg (α := ℝ) (polyRadius r)]
    have h₂ : C₀ ≤ X.M / 1000 := by dsimp [C] at hCM; linarith
    exact (Tools.dist_le_graphDist X.T x y).trans (by
      norm_num at he
      nlinarith only [he, mul_le_mul_of_nonneg_left hL' hC₀.le, h₁,h₂,
        Nat.cast_nonneg (α := ℝ) X.M])
  have hstart : x ∈ X.sites {o} :=
    (sites_mem X hg hc _ _).mpr (mem_singleton_self _)
  have hP : P ⊆ wide X.g X.T' X.M 1 {o} := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact (sites_mem X hg hc _ _).mp
      (local_site X hg hc hM Finset.Subset.rfl hstart (site_close X.T (hd z hz)))
  have hw : insert o P ⊆ wide X.g X.T' X.M 1 {o} := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact IntegralBase.wide_place_subset X.g X.T' X.M (by norm_num) _ (mem_singleton_self _)
    · exact hP hy
  have hside : (0 : ℝ) < X.g.side := by exact_mod_cast hg.side_pos
  have hchain : (1 : ℝ) * X.M / X.g.side + 3 + (20 * X.M / X.g.side + 3) ≤
      22 * X.M / X.g.side + 3 := by
    field_simp
    linarith
  intro y hy
  obtain ⟨z,hz,hyz⟩ := mem_biUnion.mp hy
  exact IntegralBase.wide_chain X.g X.T' X.M hchain (hw hz)
    (mem_biUnion.mpr ⟨z,mem_singleton_self _,hyz⟩)

end SigmaModel.WindowRetained
