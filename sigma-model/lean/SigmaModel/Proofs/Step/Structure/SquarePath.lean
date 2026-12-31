module

public import SigmaModel.Proofs.Exp.SquareSymmetry.Geometry
public import SigmaModel.Proofs.Step.Symmetry.Square
public import SigmaModel.Proofs.Step.ChangeBounds.Graph

/-! Square images of the retained coordinate paths (L1072, L2097–L2106). -/

public section

namespace SigmaModel.StepRestoration

open Classical LocSiteSums ExpSquareSymmetry

/-- The lattice version of a pair of coordinate paths. -/
private noncomputable def latticePath (Y : Lattice) (d : Site 0 0) : Finset (EdgeOf Lattice) :=
  (pathBonds (toPlane Y) d).image fun e => (toLattice e.1, e.2)

private theorem path_eq (Y : Lattice) (d : Site 0 0) :
    latticePath Y d =
      ((Finset.Ico (min 0 (toLattice d 0)) (max 0 (toLattice d 0)) ×ˢ
        {0, toLattice d 1}).image fun s => (Y + ![s.1,s.2], (0 : Fin 2))) ∪
      (({0, toLattice d 0} ×ˢ
        Finset.Ico (min 0 (toLattice d 1)) (max 0 (toLattice d 1))).image fun s =>
          (Y + ![s.1,s.2], (1 : Fin 2))) := by
  unfold latticePath pathBonds
  rw [Finset.image_union, Finset.image_image, Finset.image_image]
  congr 1 <;> apply Finset.image_congr <;> intro s hs <;>
    simp only [Function.comp_apply, toLattice_add, toLattice_toPlane] <;> rfl

/-- The two coordinate paths consist of the four sides of the displacement rectangle. -/
private theorem path_mem (Y : Lattice) (d : Site 0 0) (e : EdgeOf Lattice) :
    e ∈ latticePath Y d ↔
      min 0 (toLattice d e.2) ≤ e.1 e.2 - Y e.2 ∧
      e.1 e.2 - Y e.2 < max 0 (toLattice d e.2) ∧
      (e.1 (1 - e.2) - Y (1 - e.2) = 0 ∨
        e.1 (1 - e.2) - Y (1 - e.2) = toLattice d (1 - e.2)) := by
  rw [path_eq]
  rcases e with ⟨x,i⟩
  fin_cases i <;>
    simp [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_Ico,
      Prod.exists, Prod.mk.injEq]
  all_goals
    constructor
    · rintro ⟨a,b,⟨ha,hb⟩,he⟩
      have h₀ := congrFun he 0
      have h₁ := congrFun he 1
      change Y 0 + a = x 0 at h₀
      change Y 1 + b = x 1 at h₁
      omega
    · rintro ⟨h₀,h₁,h₂⟩
      refine ⟨x 0 - Y 0, x 1 - Y 1, ?_, ?_⟩
      · exact ⟨by omega, by omega⟩
      · funext j
        fin_cases j
        · change Y 0 + (x 0 - Y 0) = x 0
          omega
        · change Y 1 + (x 1 - Y 1) = x 1
          omega

private theorem path_square (γ : Bool × Bool × Bool) (Y : Lattice) (d : Site 0 0) :
    latticePath (symMap γ Y) (sqMap γ d) = (latticePath Y d).image (symEdge γ) := by
  ext e
  obtain ⟨f, rfl⟩ := (coarseBond γ).surjective e
  have he : symEdge γ f ∈ (latticePath Y d).image (symEdge γ) ↔
      f ∈ latticePath Y d := by
    have hi : Function.Injective (symEdge γ) := (coarseBond γ).injective
    simp [Finset.mem_image, hi.eq_iff]
  change symEdge γ f ∈ latticePath (symMap γ Y) (sqMap γ d) ↔
    symEdge γ f ∈ (latticePath Y d).image (symEdge γ)
  rw [he, path_mem, path_mem, ← symMap_toLattice]
  rcases γ with ⟨a,b,c⟩
  rcases f with ⟨x,i⟩
  fin_cases i <;> cases a <;> cases b <;> cases c <;>
    simp [sym_edge_formula, direction, reversed, sym_coord, Periods.tip, Periods.step,
      Periods.plane, Pi.add_apply, unitStep] <;> omega

theorem star_square {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    (R : Restoration 𝕜 n) (γ : Bool × Bool × Bool) (Y : Lattice) :
    R.star (symMap γ Y) = (R.star Y).image (symEdge γ) := by
  ext e
  obtain ⟨f, rfl⟩ := (coarseBond γ).surjective e
  change symEdge γ f ∈ R.star (symMap γ Y) ↔
    symEdge γ f ∈ (R.star Y).image (symEdge γ)
  have hi : Function.Injective (symEdge γ) := (coarseBond γ).injective
  have he : symEdge γ f ∈ (R.star Y).image (symEdge γ) ↔ f ∈ R.star Y := by
    simp [Finset.mem_image, hi.eq_iff]
  rw [he, ChangeBoundsProof.star_mem, ChangeBoundsProof.star_mem]
  have hsite : Function.Injective (symMap γ) := (coarseSite γ).injective
  obtain h | h := coarse_endpoints γ f
  · rw [h.1,h.2]
    simp only [hsite.eq_iff]
  · rw [h.1,h.2]
    simp only [hsite.eq_iff, or_comm]

private theorem graph_paths {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)
    (Y : Lattice) {k : ℕ} (d : Fin k → Site 0 0 × Site 0 0) :
    R.graph Y d =
      (R.sym.biUnion fun g => Finset.univ.biUnion fun i =>
        latticePath Y (sqMap g (d i).1) ∪ latticePath Y (sqMap g (d i).2)) ∪ R.star Y := by
  unfold Restoration.graph Restoration.star polyGraphOn latticePath
  simp only [Finset.image_union, Finset.biUnion_image]
  congr 1
  unfold Restoration.graph polyGraphOn
  simp only [Finset.univ_eq_empty, Finset.biUnion_empty, Finset.image_union,
    Finset.biUnion_image]
  have h : R.sym.biUnion (fun _ => (∅ : Finset (EdgeOf Lattice))) = ∅ := by ext; simp
  simp only [Finset.image_empty, h, Finset.empty_union]

/-- Every allowed square symmetry carries the graph of a fixed displacement list. -/
theorem graph_square {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)
    (hs : R.sym = Finset.univ ∨ R.sym = turnCodes) (γ : Bool × Bool × Bool)
    (hg : γ ∈ R.sym) (Y : Lattice) {k : ℕ} (d : Fin k → Site 0 0 × Site 0 0) :
    R.graph (symMap γ Y) d = (R.graph Y d).image (symEdge γ) := by
  rw [graph_paths, graph_paths, Finset.image_union, ← star_square]
  congr 1
  simp only [Finset.biUnion_image, Finset.image_union, ← path_square, StepSymmetry.sqMap_comp]
  conv_lhs => rw [← StepSymmetry.image_composeCode hs hg, Finset.image_biUnion]

end SigmaModel.StepRestoration
