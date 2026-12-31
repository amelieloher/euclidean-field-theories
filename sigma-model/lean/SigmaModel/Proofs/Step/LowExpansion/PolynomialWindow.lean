module

public import SigmaModel.Proofs.Step.LowExpansion.PolySupport
public import SigmaModel.Proofs.Step.LowExpansion.MatrixWindow
public import SigmaModel.Proofs.Step.WindowRetained.Cutoffs

/-! Old polynomial readout in the retained window, including the compensating square
(L2040, L2057–L2060). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical ExpCentreMean LocSiteSums LocNear

variable {n : ℕ} {X₀ : StepData} {Y : Lattice} {B : Finset Lattice} {V : Config Lattice n}
local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "I" => X₀.shortIn n

variable (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ)
  (D : SampleContext (X₀ := X₀) (B := B) (Y := Y) (V := V) Z)
local notation "st" => StepOn.calmState (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B V Z
local notation "R" => matrixBlocks X₀ Y
variable (h : FormalInput.PathValues (X₀.shortIn n) (readLegs X₀ Y V (B := B) Z) X₀.eps)

theorem plane_poly_edges {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0) (x : Lattice) :
    (X).polyEdges r x = (polyGraphOn X₀.sym r (toPlane x)).image
      (fun e => (toLattice e.1,e.2)) := by
  unfold StepOn.polyEdges
  ext e
  simp only [Finset.mem_image]
  rfl

include D in
theorem poly_retained_short {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0) (x : Lattice)
    (hx : (I).parent x = Y)
    (hY : wide X₀.g Periods.plane X₀.M 21 {Y} ⊆ Periods.plane.ball X₀.M' Y)
    (hM : 400 ≤ X₀.M) (hr : polyLength r ≤ X₀.M/1000) :
    blocksOf (X).g (X).T (X).T' ((X).T.sites ((X).polyEdges r x)) ⊆ R := by
  intro o ho
  simp only [blocksOf,Finset.mem_image] at ho
  obtain ⟨y,hy,rfl⟩ := ho
  apply retained_parent Z D x y hx hY
  rw [plane_poly_edges] at hy
  have hh := poly_site_dist r X₀.sym (toPlane x) hy
  rw [toLattice_toPlane] at hh
  have hm : (400:ℝ) ≤ X₀.M := by exact_mod_cast hM
  exact hh.trans (by
    change 4+4*polyLength r ≤ (X₀.M:ℝ)/20
    linarith)

include D h in
theorem poly_retained_read {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0) (x : Lattice)
    (hr : blocksOf (X).g (X).T (X).T' ((X).T.sites ((X).polyEdges r x)) ⊆ R) :
    polyTermOn X₀.sym r (toPlane x) (Periods.plane.extend (st).q) =
      FormalInput.pathPoly I (readLegs X₀ Y V (B := B) Z) x r X₀.eps := by
  have he := polyTerm_read_of_sites r X₀.sym (toPlane x) (st).q (endpointFine (X₀ := X₀)
      (B := B) Z h)
    (fun y hy => by
      have hm : (I).parent y ∈ R := by
        apply hr
        simp only [blocksOf,Finset.mem_image]
        exact ⟨y,by rwa [plane_poly_edges],rfl⟩
      have hW := (IntegralBase.wide_mono (X).g (X).T' (X).M
        (show (1:ℝ) ≤ 20 by norm_num) (Finset.Subset.refl _)).trans
        (Finset.mem_filter.mp hm).2
      exact sample_context_sample Z D h y hW)
  rw [he]
  have ht (v : Site 0 0) :
      tangAt (Periods.plane.extend (endpointFine (X₀ := X₀) (B := B) Z h)) (toPlane x)
          (toPlane x + v) =
        FormalInput.pathRelative I (readLegs X₀ Y V (B := B) Z) x v X₀.eps := by
    unfold tangAt FormalInput.pathRelative Periods.extend endpointFine
    simp only [toLattice_add,toLattice_toPlane]
    rfl
  unfold polyTermOn FormalInput.pathPoly
  simp only [ht,smul_eq_mul]
  have hsq : unitSquare (Periods.plane.extend (endpointFine (X₀ := X₀) (B := B) Z h)) (toPlane x) =
      FormalInput.pathSquare I (readLegs X₀ Y V (B := B) Z) x X₀.eps := by
    unfold unitSquare FormalInput.pathSquare
    simp only [sub_eq_add_neg,ht,real_inner_self_eq_norm_sq,smul_eq_mul]
    ring
  rw [hsq,div_eq_mul_inv,show (I).sym = X₀.sym from rfl]
  ring

theorem poly_retained_mask {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0) (x : Lattice)
    (hr : blocksOf (X).g (X).T (X).T' ((X).T.sites ((X).polyEdges r x)) ⊆ R)
    (hu : 0 < X₀.u)
    (hshort : ∀ o ∈ R, ∀ e : EdgeOf Lattice,
      endWeight (X).g (X).T (X).T' e o ≠ 0 → ‖(X).T.diff (st).q e‖ ≤ X₀.u/2) :
    (X).graphMask st ((X).polyEdges r x) = 1 := by
  apply WindowRetained.graphMask_one_of_short X st _ hu rfl
  intro e he
  have hm : (I).parent e.1 ∈ R := by
    apply hr
    simp only [blocksOf,Finset.mem_image]
    refine ⟨e.1,?_,rfl⟩
    simp only [Periods.sites,Finset.mem_union,Finset.mem_image]
    exact Or.inl ⟨e,he,rfl⟩
  apply hshort _ hm e
  unfold endWeight
  simp only [show (X).T.blockOf (X).g (X).T' e.1 = (I).parent e.1 from rfl,ite_true]
  split <;> norm_num

include D in
theorem poly_retained_finite (k : ℕ) (x : Lattice)
    (hsym : (false,false,false) ∈ X₀.sym) :
    {r : Fin k → Site 0 0 × Site 0 0 |
      blocksOf (X).g (X).T (X).T' ((X).T.sites ((X).polyEdges r x)) ⊆ R}.Finite := by
  obtain ⟨A,hA⟩ := D.gridRegular
  let F := ((X).sites R).image (fun y => toPlane (y-x))
  refine (Set.Finite.pi' (fun _ : Fin k => F.finite_toSet.prod F.finite_toSet)).subset ?_
  intro r hr i
  have hr' : blocksOf (X).g (X).T (X).T' ((X).T.sites ((X).polyEdges r x)) ⊆ R := hr
  have hread (d : Site 0 0) (hd : pathBonds (toPlane x) d ⊆
      polyGraphOn X₀.sym r (toPlane x)) : d ∈ F := by
    have hy : x+toLattice d ∈ (X).T.sites ((X).polyEdges r x) := by
      rw [plane_poly_edges,← toLattice_toPlane x,← toLattice_add]
      rcases path_endpoint (toPlane x) d with he | ⟨e,he,hed⟩
      · rw [he]
        exact poly_anchor_site r X₀.sym _
      · rcases hed with heq | heq
        · rw [heq]
          simp only [Periods.sites,Finset.mem_union,Finset.mem_image]
          exact Or.inl ⟨(toLattice e.1,e.2),⟨e,hd he,rfl⟩,rfl⟩
        · rw [heq]
          simp only [Periods.sites,Finset.mem_union,Finset.mem_image]
          exact Or.inr ⟨(toLattice e.1,e.2),⟨e,hd he,rfl⟩,by
            simp [Bond.tip,Periods.tip,Periods.step,toLattice_add]
            change unitStep e.2 = toLattice (step 0 0 e.2)
            exact (toLattice_step e.2).symm⟩
    have hp : (I).parent (x+toLattice d) ∈ R := by
      apply hr'
      simp only [blocksOf,Finset.mem_image]
      exact ⟨_,hy,rfl⟩
    refine Finset.mem_image.mpr ⟨x+toLattice d,
      (Tools.step_mem_sites_iff X hA.lawful (FormalContraction.plane_coarse (X).g) R _).mpr hp,?_⟩
    rw [add_sub_cancel_left]
    rcases d with ⟨a,b⟩
    rfl
  have hpaths : pathBonds (toPlane x) (r i).1 ∪ pathBonds (toPlane x) (r i).2 ⊆
      polyGraphOn X₀.sym r (toPlane x) := by
    intro e he
    apply Finset.mem_union_left
    refine Finset.mem_biUnion.mpr ⟨(false,false,false),hsym,?_⟩
    refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,?_⟩
    simpa [sqMap] using he
  exact ⟨hread _ (fun e he => hpaths (Finset.mem_union_left _ he)),
    hread _ (fun e he => hpaths (Finset.mem_union_right _ he))⟩

end SigmaModel.LowExpansionAux
