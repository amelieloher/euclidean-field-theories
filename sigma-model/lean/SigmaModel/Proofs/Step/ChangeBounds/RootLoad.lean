module

public import SigmaModel.Defs.Step.Over
public import SigmaModel.Proofs.Step.ChangeBounds.Star
public import SigmaModel.Proofs.Obs.Loads.LoadUnion
public import SigmaModel.Proofs.Exp.PolynomialTerms.Load
public import SigmaModel.Proofs.Tools.Place.Place

/-! Loads of the kinetic changes: the ball and the symmetrized graph, L2070–L2079. -/

public section

namespace SigmaModel.ChangeBudget

open Classical ObsLoads LocSiteSums ExpPolynomialTerms

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

@[expose] noncomputable def energyKey (R : Restoration 𝕜 n) (Y : Lattice)
    (l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice) : Finset Lattice :=
  Periods.plane.ball R.M Y ∪ Periods.plane.sites (R.squareGraph Y l.2.1 l.2.2)

private theorem anchor_near (e : EdgeOf Lattice) (Y : Lattice)
    (he : coarseEndWeight Periods.plane e Y ≠ 0) :
    stepNorm (e.1 - Y) ≤ 1 := by
  have h : e.1 = Y ∨ Periods.plane.tip e = Y := by
    by_contra! h
    apply he
    simp [coarseEndWeight, h.1, h.2]
  rcases h with h | h
  · rw [h, sub_self, stepNorm_zero]
    omega
  · change e.1 + unitStep e.2 = Y at h
    rw [← h, show e.1 - (e.1 + unitStep e.2) = -unitStep e.2 by abel,
      stepNorm_neg, stepNorm_unit]

private theorem edge_radius (e f : EdgeOf Lattice) (Y : Lattice)
    (he : coarseEndWeight Periods.plane e Y ≠ 0) :
    ((stepNorm (f.1 - Y) + stepNorm (f.1 + unitStep f.2 - Y) : ℕ) : ℝ) ≤
      4 * euclNorm (e.1 - f.1) + 3 := by
  have h₁ := stepNorm_add_le (f.1 - e.1) (e.1 - Y)
  rw [sub_add_sub_cancel] at h₁
  have h₂ := stepNorm_add_le (f.1 - Y) (unitStep f.2)
  rw [stepNorm_unit, show f.1 - Y + unitStep f.2 = f.1 + unitStep f.2 - Y by abel] at h₂
  have h₃ := norm_le_two_eucl (f.1 - e.1)
  rw [← ObsTorus.euclNorm_neg (f.1 - e.1), neg_sub] at h₃
  have h₄ := anchor_near e Y he
  push_cast
  have h₁' : (stepNorm (f.1 - Y) : ℝ) ≤ stepNorm (f.1 - e.1) + stepNorm (e.1 - Y) := by
    exact_mod_cast h₁
  have h₂' : (stepNorm (f.1 + unitStep f.2 - Y) : ℝ) ≤ stepNorm (f.1 - Y) + 1 := by
    exact_mod_cast h₂
  have h₄' : (stepNorm (e.1 - Y) : ℝ) ≤ 1 := by exact_mod_cast h₄
  linarith

private theorem squareRadius (Y : Lattice) (e f h : EdgeOf Lattice)
    (he : coarseEndWeight Periods.plane e Y ≠ 0) :
    (polyRadius ![(toPlane (f.1 - Y), toPlane (f.1 + unitStep f.2 - Y)),
        (toPlane (h.1 - Y), toPlane (h.1 + unitStep h.2 - Y))] : ℝ) ≤
      8 + 4 * (euclNorm (e.1 - f.1) + euclNorm (e.1 - h.1)) := by
  simp only [polyRadius, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    toLattice_toPlane, Nat.cast_add, Nat.cast_ofNat]
  have hf := edge_radius e f Y he
  have hh := edge_radius e h Y he
  push_cast at hf hh
  linarith

private theorem ball_near (M : ℕ) (Y z : Lattice) (hz : z ∈ Periods.plane.ball M Y) :
    Periods.plane.graphDist Y z ≤ 2 * M := by
  have h : z ∈ planeBall Y M := by simpa [Periods.ball, Periods.plane] using hz
  have hl := (Tools.mem_plane_ball Y z M).mp h
  have hd := graphDist_le (T := Periods.plane) (x := Y) (y := z) (z := z - Y) rfl
  have hb := norm_le_two_eucl (z - Y)
  exact_mod_cast (Nat.cast_le.mpr hd).trans (hb.trans (mul_le_mul_of_nonneg_left hl (by norm_num)))

private theorem widen_ball_load :
    ∃ U : ℝ, 0 < U ∧ ∀ (M : ℕ) (Y : Lattice) (S : Finset Lattice),
      1 ≤ M → Y ∈ S →
      (Periods.plane.load M (Periods.plane.ball M Y ∪ S) : ℝ) ≤
        U * Periods.plane.load M S := by
  obtain ⟨U, hU, hu⟩ := LoadUnion.proof 2
  refine ⟨U, hU, ?_⟩
  intro M Y S hM hY
  have hconn : Bg.Polymer.connected (fun _ : Unit => S) Finset.univ := by
    let _ : Nonempty {u : Unit // u ∈ (Finset.univ : Finset Unit)} :=
      ⟨⟨(), Finset.mem_univ _⟩⟩
    unfold Bg.Polymer.connected
    refine ⟨fun a b => ?_⟩
    have h : a = b := Subtype.ext (Subsingleton.elim _ _)
    subst b
    exact SimpleGraph.Reachable.rfl
  have h := hu Lattice Unit Periods.plane M (fun _ => S) Finset.univ
    (Periods.plane.ball M Y ∪ S) hM hconn (fun z hz => by
      refine ⟨(), Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hz with hz | hz
      · exact ⟨Y, hY, ball_near M Y z hz⟩
      · exact ⟨z, hz, by simp [graphDist_self]⟩)
  simpa using h

private theorem square_graph_load (X : StepData) (D : BulkPart 𝕜 n) (e v : Amb n)
    (hf : IsFrame e v) (Y : Lattice) (l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice)
    (hM : 1 ≤ X.M') (he : coarseEndWeight Periods.plane l.1 Y ≠ 0) :
    let S := Periods.plane.sites ((X.restoration D hf).squareGraph Y l.2.1 l.2.2)
    Y ∈ S ∧ (Periods.plane.load X.M' S : ℝ) ≤
      1 + 64 * (8 + 4 * (euclNorm (l.1.1-l.2.1.1) +
        euclNorm (l.1.1-l.2.2.1))) / X.M' := by
  let R := X.restoration D hf
  let Xp := X.onPlane D
  let r : Fin 2 → Site 0 0 × Site 0 0 :=
    ![(toPlane (l.2.1.1 - Y), toPlane (l.2.1.1 + unitStep l.2.1.2 - Y)),
      (toPlane (l.2.2.1 - Y), toPlane (l.2.2.1 + unitStep l.2.2.2 - Y))]
  let S := Periods.plane.sites (R.squareGraph Y l.2.1 l.2.2)
  have hlift : Periods.plane.lift Y = Y := Periods.plane.proj_lift Y
  have hgraph : Xp.polyEdges r Y = R.squareGraph Y l.2.1 l.2.2 := by
    simp only [Xp, StepOn.polyEdges, StepData.onPlane, StepData.onTorus,
      R, Restoration.squareGraph, Restoration.graph, StepData.restoration, hlift,
      Periods.projEdge, r]
    ext x
    simp only [Finset.mem_image]
    rfl
  have hY : Y ∈ S := by
    have h := anchor_mem Xp r Y
    change Y ∈ Periods.plane.sites (Xp.polyEdges r Y) at h
    simpa only [S, hgraph] using h
  have hconn : Periods.plane.Connected S := by
    have h := poly_sites_conn Xp r Y
    change Periods.plane.Connected (Periods.plane.sites (Xp.polyEdges r Y)) at h
    simpa only [S, hgraph] using h
  have hc : S.card ≤ 32 * polyRadius r := by
    have h := poly_sites_card Xp r Y
    change (Periods.plane.sites (Xp.polyEdges r Y)).card ≤ _ at h
    simpa only [S, hgraph] using h
  have hload := fine_load_real Periods.plane hY hconn X.M' hM
  have hrad := squareRadius Y l.1 l.2.1 l.2.2 he
  have hcard : (S.card : ℝ) ≤ 32 * polyRadius r := by exact_mod_cast hc
  change (polyRadius r : ℝ) ≤ _ at hrad
  refine ⟨hY, hload.trans ?_⟩
  calc
    (1 : ℝ) + 2 * (S.card : ℝ) / X.M' ≤ 1 + 64 * (polyRadius r : ℝ) / X.M' := by
      apply add_le_add (le_refl (1 : ℝ))
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      linarith
    _ ≤ _ := by gcongr

/-- For large M the load increases only linearly in the two root displacements divided by M. -/
theorem root_load_exists :
    ∃ C : ℝ, 0 < C ∧ ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ)
      (X : StepData) (D : BulkPart 𝕜 n) (e v : Amb n)
      (hf : IsFrame e v) (Y : Lattice) (l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice),
      1 ≤ X.M' → coarseEndWeight Periods.plane l.1 Y ≠ 0 →
      (Periods.plane.load X.M' (energyKey (X.restoration D hf) Y l) : ℝ) ≤
      C * (1 + (euclNorm (l.1.1-l.2.1.1) + euclNorm (l.1.1-l.2.2.1)) / X.M') := by
  obtain ⟨U, hU, hu⟩ := widen_ball_load
  refine ⟨1024 * U, by positivity, ?_⟩
  intro 𝕜 _ n X D e v hf Y l hM he
  obtain ⟨hY, hload⟩ := square_graph_load X D e v hf Y l hM he
  have hUnion := hu X.M' Y _ hM hY
  refine hUnion.trans ((mul_le_mul_of_nonneg_left hload hU.le).trans ?_)
  let d := euclNorm (l.1.1-l.2.1.1) + euclNorm (l.1.1-l.2.2.1)
  change U * (1 + 64 * (8 + 4 * d) / X.M') ≤ 1024 * U * (1 + d / X.M')
  have hM' : (1 : ℝ) ≤ X.M' := by exact_mod_cast hM
  have hdiv := div_le_self (by norm_num : (0 : ℝ) ≤ 512) hM'
  have hd0 : 0 ≤ d / X.M' := by
    exact div_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
  rw [show 64 * (8 + 4 * d) / (X.M' : ℝ) =
    512 / X.M' + 256 * (d / X.M') by ring]
  have h := mul_le_mul_of_nonneg_left (show 1 + 512 / (X.M' : ℝ) +
    256 * (d / X.M') ≤ 1024 * (1 + d / X.M') by linarith) hU.le
  convert h using 1 <;> ring

end SigmaModel.ChangeBudget
