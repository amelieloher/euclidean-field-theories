module

public import SigmaModel.Proofs.Count.Approximation.Geometry
public import SigmaModel.Proofs.Exp.PolynomialTerms.Load
public import SigmaModel.Proofs.Step.ChangeBounds.Graph
public import SigmaModel.Proofs.Obs.Classes.PolyTerms
public import SigmaModel.Proofs.Tools.TorusDist.Distance
public import SigmaModel.Proofs.Step.Nominal.PathChord

/-! Graph geometry and short chords for the nominal polynomials (L2070, L2086). -/

public section

namespace SigmaModel.Nominal

open LocSiteSums

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

theorem graph_card_le {h : ℕ} (Y : Lattice) (d : Fin h → Site 0 0 × Site 0 0) :
    (Periods.plane.sites (R.graph Y d)).card ≤ 32 * polyRadius d := by
  have hb : (R.graph Y d).card ≤ 16 * polyRadius d :=
    Finset.card_image_le.trans (ExpPolynomialTerms.graph_card R.sym d _)
  classical
  let _ : DecidableEq Lattice := Classical.decEq Lattice
  unfold Periods.sites
  exact (Finset.card_union_le _ _).trans (by
    have ha := Finset.card_image_le (s := R.graph Y d) (f := Prod.fst)
    have ht := Finset.card_image_le (s := R.graph Y d) (f := Periods.plane.tip)
    omega)

theorem graph_dist_le {h : ℕ} (Y : Lattice) (d : Fin h → Site 0 0 × Site 0 0)
    {x : Lattice} (hx : x ∈ Periods.plane.sites (R.graph Y d)) :
    Periods.plane.graphDist x Y ≤ 32 * polyRadius d :=
  (CountApprox.connected_graphDist_lt_card _ (ChangeBoundsProof.graph_connected R Y d)
    hx (ChangeBoundsProof.graph_anchor R Y d)).le.trans (graph_card_le R Y d)

theorem graph_load_le {h : ℕ} (Y : Lattice) (d : Fin h → Site 0 0 × Site 0 0)
    {M : ℕ} (hM : 0 < M) :
    (Periods.plane.load M (Periods.plane.sites (R.graph Y d)) : ℝ) ≤
      1 + 64 * polyRadius d / M := by
  refine (ExpPolynomialTerms.fine_load_real Periods.plane
    (ChangeBoundsProof.graph_anchor R Y d) (ChangeBoundsProof.graph_connected R Y d)
    M hM).trans ?_
  have hc : ((Periods.plane.sites (R.graph Y d)).card : ℝ) ≤ 32 * polyRadius d := by
    exact_mod_cast graph_card_le R Y d
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg M)
  linarith

theorem graph_local {h : ℕ} (hh : 1 ≤ h) (hs : R.sym = Finset.univ ∨ R.sym = turnCodes)
    (Y : Lattice) (d : Fin h → Site 0 0 × Site 0 0) :
    DependsOn (fun V : Config Lattice n =>
      polyTermOn R.sym d (toPlane Y) (Periods.plane.extend V))
      (Periods.plane.sites (R.graph Y d) : Set Lattice) := by
  intro V W hVW
  apply (PolyTerms.proof n h R.sym d (toPlane Y) hh hs).1
  intro x hx
  exact hVW _ (LocScore.polyGraphSites_map _ _ hx)

private theorem chord_on_path {h : ℕ} (Y : Lattice) (d : Fin h → Site 0 0 × Site 0 0)
    (q : Config Lattice n) (u : ℝ)
    (hq : ∀ e ∈ R.graph Y d, ‖Periods.plane.diff q e‖ < 4 * u)
    (z : Site 0 0) (hz : pathBonds (toPlane Y) z ⊆ polyGraphOn R.sym d (toPlane Y)) :
    ‖(q (Y + toLattice z) : Amb n) - q Y‖ ≤ (stepNorm (toLattice z) : ℝ) * (4 * u) := by
  have hp : IsShort (4 * u) (pathBonds (toPlane Y) z) (Periods.plane.extend q) := by
    intro e he
    have he' : (toLattice e.1, e.2) ∈ R.graph Y d := Finset.mem_image_of_mem _ (hz he)
    have h := (hq _ he').le
    unfold bondDiff Periods.extend
    rw [planeTip_proj]
    exact h
  have h := poly_path_chord_le (Periods.plane.extend q) (toPlane Y) z hp
  simpa [Periods.extend, Periods.plane, toLattice_add, toLattice_toPlane] using h

theorem poly_chords {h : ℕ} (Y : Lattice) (d : Fin h → Site 0 0 × Site 0 0)
    (q : Config Lattice n) {u : ℝ} (hu : 0 ≤ u)
    (hq : ∀ e ∈ R.graph Y d, ‖Periods.plane.diff q e‖ < 4 * u) :
    (∀ i : Fin 2, ‖(q (Y + unitStep i) : Amb n) - q Y‖ ≤ 4 * u ∧
      ‖(q (Y - unitStep i) : Amb n) - q Y‖ ≤ 4 * u) ∧
    ∀ γ ∈ R.sym, ∀ i : Fin h,
      ‖(q (Y + toLattice (sqMap γ (d i).1)) : Amb n) - q Y‖ ≤
        4 * u * polyRadius d ∧
      ‖(q (Y + toLattice (sqMap γ (d i).2)) : Amb n) - q Y‖ ≤
        4 * u * polyRadius d := by
  refine ⟨?_, ?_⟩
  · intro i
    have hp : pathBonds (toPlane Y) (step 0 0 i) ⊆ polyGraphOn R.sym d (toPlane Y) :=
      fun e he => Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_left _ he⟩)
    have hm : pathBonds (toPlane Y) (-step 0 0 i) ⊆ polyGraphOn R.sym d (toPlane Y) :=
      fun e he => Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_right _ he⟩)
    have hs : stepNorm (toLattice (step 0 0 i)) = 1 ∧
        stepNorm (toLattice (-step 0 0 i)) = 1 := by fin_cases i <;> decide
    have ht : toLattice (-step 0 0 i) = -unitStep i := by
      fin_cases i <;> ext j <;> fin_cases j <;> decide
    have h₁ := chord_on_path R Y d q u hq _ hp
    have h₂ := chord_on_path R Y d q u hq _ hm
    rw [hs.1, Nat.cast_one, one_mul, toLattice_step] at h₁
    rw [hs.2, Nat.cast_one, one_mul, ht, ← sub_eq_add_neg] at h₂
    exact ⟨h₁, h₂⟩
  · intro γ hγ i
    have hp : pathBonds (toPlane Y) (sqMap γ (d i).1) ∪
        pathBonds (toPlane Y) (sqMap γ (d i).2) ⊆ polyGraphOn R.sym d (toPlane Y) :=
      fun e he => Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨γ, hγ, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he⟩⟩)
    have hsum := Finset.single_le_sum
      (f := fun j => stepNorm (toLattice (d j).1) + stepNorm (toLattice (d j).2))
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have h₁ : stepNorm (toLattice (sqMap γ (d i).1)) ≤ polyRadius d := by
      rw [Tools.stepNorm_sqMap, polyRadius]
      omega
    have h₂ : stepNorm (toLattice (sqMap γ (d i).2)) ≤ polyRadius d := by
      rw [Tools.stepNorm_sqMap, polyRadius]
      omega
    constructor
    · refine (chord_on_path R Y d q u hq _ (Finset.subset_union_left.trans hp)).trans ?_
      have h : (stepNorm (toLattice (sqMap γ (d i).1)) : ℝ) ≤ polyRadius d := by
        exact_mod_cast h₁
      nlinarith only [mul_le_mul_of_nonneg_right h hu]
    · refine (chord_on_path R Y d q u hq _ (Finset.subset_union_right.trans hp)).trans ?_
      have h : (stepNorm (toLattice (sqMap γ (d i).2)) : ℝ) ≤ polyRadius d := by
        exact_mod_cast h₂
      nlinarith only [mul_le_mul_of_nonneg_right h hu]

end SigmaModel.Nominal
