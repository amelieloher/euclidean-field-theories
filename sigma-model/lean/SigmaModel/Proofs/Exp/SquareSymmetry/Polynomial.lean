module

public import SigmaModel.Proofs.Exp.SquareSymmetry.StateKernels
public import SigmaModel.Proofs.Exp.SquareSymmetry.Paths

/-! Symmetrized polynomial values and retained graphs (L1063–L1072, L1467, L1752). -/

@[expose] public section

open scoped Matrix Classical
namespace SigmaModel.ExpSquareSymmetry

open StepSymmetry LocSiteSums RestoreExponentProof
open ExpTranslation (PlaneStep)

theorem toPlane_toLattice' (r : Site 0 0) : toPlane (toLattice r) = r := by
  obtain ⟨x,y⟩ := r
  rfl

theorem toLattice_sym (h : Code) (r : Site 0 0) :
    toLattice (sqMap h r) = symMap h (toLattice r) := by
  rw [symMap,toPlane_toLattice']

theorem toLattice_neg' (r : Site 0 0) : toLattice (-r) = -toLattice r := by
  have h : toLattice r + toLattice (-r) = 0 := by
    rw [← toLattice_add,add_neg_cancel]
    ext i
    fin_cases i <;> simp [toLattice,coordInt]
  calc
    toLattice (-r) = (toLattice r + toLattice (-r)) - toLattice r := by abel
    _ = -toLattice r := by rw [h,zero_sub]

theorem toLattice_sub' (r s : Site 0 0) : toLattice (r-s) = toLattice r - toLattice s := by
  simp only [sub_eq_add_neg,toLattice_add,toLattice_neg']

theorem symSite_add (g : StepGrid) (h : Code) (x y : Lattice) :
    g.symSite h (x + y) = g.symSite h x + symMap h y := by
  change symMap h (x+y) + centreShift g h = symMap h x + centreShift g h + symMap h y
  rw [sym_add]
  abel

theorem pathEdges_of_bonds (x : Lattice) (r : Site 0 0) :
    (pathBonds (toPlane x) r).image pathEdgeEquiv.symm =
      pathEdges x (x + toLattice r) := by
  unfold pathEdges
  rw [add_sub_cancel_left,toPlane_toLattice',Finset.map_eq_image]
  ext e
  simp only [Finset.mem_image,Equiv.toEmbedding_apply]

theorem unitPaths_mem (x : Lattice) (e : EdgeOf Lattice) :
    e ∈ (Finset.univ.biUnion fun i : Fin 2 =>
      pathEdges x (x + unitStep i) ∪ pathEdges x (x - unitStep i)) ↔
      e.1 = x ∨ Periods.plane.tip e = x := by
  rw [Finset.mem_biUnion]
  simp only [Finset.mem_univ,true_and,Finset.mem_union,pathEdges_unit_pos,pathEdges_unit_neg,
    Finset.mem_singleton]
  constructor
  · rintro ⟨i,rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (sub_add_cancel x (unitStep i))
  · rintro (he | he)
    · exact ⟨e.2,Or.inl (Prod.ext he rfl)⟩
    · exact ⟨e.2,Or.inr (Prod.ext (eq_sub_of_add_eq he) rfl)⟩

theorem unitPaths_sym (g : StepGrid) (h : Code) (x : Lattice) :
    (Finset.univ.biUnion fun i : Fin 2 =>
      pathEdges (g.symSite h x) (g.symSite h x + unitStep i) ∪
        pathEdges (g.symSite h x) (g.symSite h x - unitStep i)) =
    (Finset.univ.biUnion fun i : Fin 2 =>
      pathEdges x (x + unitStep i) ∪ pathEdges x (x - unitStep i)).map
        (fineBond g h).toEmbedding := by
  have hi : Function.Injective (g.symSite h) := (fineSite g h).injective
  ext e
  obtain ⟨e,rfl⟩ := (fineBond g h).surjective e
  rw [Finset.mem_map_equiv,Equiv.symm_apply_apply]
  change g.symBond h e ∈ _ ↔ _
  rw [unitPaths_mem,unitPaths_mem]
  rcases fine_endpoints g h e with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
    simp [ha,hb,hi.eq_iff,or_comm]

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {D : StepData}
  {F : TermFamily 𝕜 n Lattice} {K : WeightFamily 𝕜 n Lattice} {h : Code}
  (J : SquareData D h) (s : StepState n Lattice Lattice)
include J

local notation "X" => PlaneStep D F K
local notation "s'" => pushState D.g h s
local notation "b" => fineBond D.g h

omit J in
theorem polyEdges_paths {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0) (x : Lattice) :
    (X).polyEdges r x =
      (D.sym.biUnion fun g => Finset.univ.biUnion fun i =>
        pathEdges x (x + toLattice (sqMap g (r i).1)) ∪
        pathEdges x (x + toLattice (sqMap g (r i).2))) ∪
      (Finset.univ.biUnion fun i : Fin 2 =>
        pathEdges x (x + unitStep i) ∪ pathEdges x (x - unitStep i)) := by
  classical
  have hn (i : Fin 2) : toLattice (-step 0 0 i) = -unitStep i := by
    rw [toLattice_neg',toLattice_step]
  have he : (X).polyEdges r x = (polyGraphOn D.sym r (toPlane x)).image pathEdgeEquiv.symm := by
    unfold StepOn.polyEdges
    ext e
    simp only [Finset.mem_image]
    rfl
  rw [he]
  have hp (i : Fin 2) : pathEdges x (x + unitStep i) =
      (pathBonds (toPlane x) (step 0 0 i)).image pathEdgeEquiv.symm := by
    rw [pathEdges_of_bonds,toLattice_step]
  have hm (i : Fin 2) : pathEdges x (x - unitStep i) =
      (pathBonds (toPlane x) (-step 0 0 i)).image pathEdgeEquiv.symm := by
    rw [pathEdges_of_bonds,hn,sub_eq_add_neg]
  simp only [hp,hm,← pathEdges_of_bonds]
  ext e
  simp only [polyGraphOn,Finset.mem_image,Finset.mem_union,Finset.mem_biUnion,
    Finset.mem_univ,true_and]
  constructor
  · rintro ⟨f,(⟨g,hg,i,hf | hf⟩ | ⟨i,hf | hf⟩),rfl⟩
    · exact Or.inl ⟨g,hg,i,Or.inl ⟨f,hf,rfl⟩⟩
    · exact Or.inl ⟨g,hg,i,Or.inr ⟨f,hf,rfl⟩⟩
    · exact Or.inr ⟨i,Or.inl ⟨f,hf,rfl⟩⟩
    · exact Or.inr ⟨i,Or.inr ⟨f,hf,rfl⟩⟩
  · rintro (⟨g,hg,i,⟨f,hf,rfl⟩ | ⟨f,hf,rfl⟩⟩ | ⟨i,⟨f,hf,rfl⟩ | ⟨f,hf,rfl⟩⟩)
    · exact ⟨f,Or.inl ⟨g,hg,i,Or.inl hf⟩,rfl⟩
    · exact ⟨f,Or.inl ⟨g,hg,i,Or.inr hf⟩,rfl⟩
    · exact ⟨f,Or.inr ⟨i,Or.inl hf⟩,rfl⟩
    · exact ⟨f,Or.inr ⟨i,Or.inr hf⟩,rfl⟩

theorem polyEdges_sym {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0) (x : Lattice) :
    (X).polyEdges r (D.g.symSite h x) = ((X).polyEdges r x).map (b).toEmbedding := by
  classical
  rw [polyEdges_paths,polyEdges_paths,Finset.map_union,← unitPaths_sym D.g h]
  congr 1
  have hi := image_composeCode J.sym J.member
  nth_rw 1 [← hi]
  ext e
  simp only [Finset.mem_biUnion,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_union,
    Finset.mem_map]
  constructor
  · rintro ⟨g,⟨a,ha,rfl⟩,i,hp | hp⟩
    · rw [← sqMap_comp,toLattice_sym,← symSite_add,pathEdges_sym] at hp
      obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp hp
      exact ⟨f,⟨a,ha,i,Or.inl hf⟩,rfl⟩
    · rw [← sqMap_comp,toLattice_sym,← symSite_add,pathEdges_sym] at hp
      obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp hp
      exact ⟨f,⟨a,ha,i,Or.inr hf⟩,rfl⟩
  · rintro ⟨f,⟨g,hg,i,hp | hp⟩,rfl⟩
    · refine ⟨_,⟨g,hg,rfl⟩,i,Or.inl ?_⟩
      rw [← sqMap_comp,toLattice_sym,← symSite_add,pathEdges_sym]
      exact Finset.mem_map.mpr ⟨f,hp,rfl⟩
    · refine ⟨_,⟨g,hg,rfl⟩,i,Or.inr ?_⟩
      rw [← sqMap_comp,toLattice_sym,← symSite_add,pathEdges_sym]
      exact Finset.mem_map.mpr ⟨f,hp,rfl⟩

omit J in
theorem unitSquare_sym (x : Lattice) :
    unitSquare (Periods.plane.extend (s').q) (toPlane (D.g.symSite h x)) =
      unitSquare (Periods.plane.extend s.q) (toPlane x) := by
  unfold unitSquare
  simp only [tangAt,Periods.extend,Periods.plane,AddMonoidHom.id_apply,
    toLattice_add,toLattice_step,show ∀ y : Lattice, toLattice (toPlane y) = y from
      toLattice_toPlane,stateq]
  have hu (i : Fin 2) : toLattice (toPlane (D.g.symSite h x) - step 0 0 i) =
      D.g.symSite h x - unitStep i := by
    rw [toLattice_sub',toLattice_toPlane,toLattice_step]
  have hu' (i : Fin 2) : toLattice (toPlane x - step 0 0 i) = x - unitStep i := by
    rw [toLattice_sub',toLattice_toPlane,toLattice_step]
  simp only [hu,hu']
  have he (z : Lattice) :
      (s').q (D.g.symSite h x + symMap h z) = s.q (x + z) := by
    rw [← symSite_add,stateq]
  have hn (i : Fin 2) :
      symMap h (-unitStep i) = -(symMap h (unitStep i)) := by
    ext j
    simp only [sym_coord,Pi.neg_apply]
    split_ifs <;> simp
  have hp₀ := he (unitStep 0)
  have hp₁ := he (unitStep 1)
  have hm₀ := he (-unitStep 0)
  have hm₁ := he (-unitStep 1)
  rw [hn] at hm₀ hm₁
  simp only [Fin.sum_univ_two,sub_eq_add_neg]
  obtain ⟨a,d,c⟩ := h
  cases a <;> cases d <;> cases c <;>
    simp [sym_step,direction,reversed] at hp₀ hp₁ hm₀ hm₁ <;>
    simp only [hp₀,hp₁,hm₀,hm₁] <;> ring

theorem polyTerm_sym {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0) (x : Lattice) :
    polyTermOn D.sym r (toPlane (D.g.symSite h x)) (Periods.plane.extend (s').q) =
      polyTermOn D.sym r (toPlane x) (Periods.plane.extend s.q) := by
  unfold polyTermOn
  rw [unitSquare_sym s]
  congr 1
  congr 1
  nth_rw 1 [← image_composeCode J.sym J.member]
  rw [Finset.sum_image (fun _ _ _ _ he => composeCode_injective h he)]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.prod_congr rfl
  intro i _
  simp only [tangAt,Periods.extend,Periods.plane,AddMonoidHom.id_apply,toLattice_toPlane,
    toLattice_add,← sqMap_comp,toLattice_sym,← symSite_add,stateq]

end SigmaModel.ExpSquareSymmetry





