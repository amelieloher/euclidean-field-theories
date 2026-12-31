module

public import SigmaModel.Proofs.Exp.SquareSymmetry.Region

/-! Covariance of retained coordinate paths in WeightSquareSymmetry (L1048, L1072, L1752). -/

@[expose] public section

namespace SigmaModel.ExpSquareSymmetry

open Classical

theorem pathSites_mem (x y z : Lattice) :
    y ∈ pathSites x z ↔
      (x 0 ≤ y 0 ∨ z 0 ≤ y 0) ∧ (y 0 ≤ x 0 ∨ y 0 ≤ z 0) ∧
      (x 1 ≤ y 1 ∨ z 1 ≤ y 1) ∧ (y 1 ≤ x 1 ∨ y 1 ≤ z 1) ∧
      (y 0 = x 0 ∨ y 0 = z 0 ∨ y 1 = x 1 ∨ y 1 = z 1) := by
  simp only [pathSites,Finset.mem_filter,Finset.mem_Icc,Pi.le_def,Pi.inf_apply,Pi.sup_apply,
    Fin.forall_fin_two,min_le_iff,le_max_iff]
  tauto

private theorem mem_path_diagonal (b c : Bool) (x y z : Lattice) :
    symMap (false,b,c) y ∈ pathSites (symMap (false,b,c) x) (symMap (false,b,c) z) ↔
      y ∈ pathSites x z := by
  rw [pathSites_mem,pathSites_mem]
  cases b <;> cases c <;> simp [sym_coord] <;> omega

private theorem mem_path_exchange (b c : Bool) (x y z : Lattice) :
    symMap (true,b,c) y ∈ pathSites (symMap (true,b,c) x) (symMap (true,b,c) z) ↔
      y ∈ pathSites x z := by
  rw [pathSites_mem,pathSites_mem]
  cases b <;> cases c <;> simp [sym_coord] <;> omega

theorem coarse_pathSites_sym (h : Bool × Bool × Bool) (x z : Lattice) :
    pathSites (symMap h x) (symMap h z) = (pathSites x z).map (coarseSite h).toEmbedding := by
  ext y
  obtain ⟨y,rfl⟩ := (coarseSite h).surjective y
  rw [Finset.mem_map_equiv,Equiv.symm_apply_apply]
  change symMap h y ∈ _ ↔ _
  obtain ⟨a,b,c⟩ := h
  cases a
  · exact mem_path_diagonal b c x y z
  · exact mem_path_exchange b c x y z

theorem pathSites_sym (g : StepGrid) (h : Bool × Bool × Bool) (x z : Lattice) :
    pathSites (g.symSite h x) (g.symSite h z) =
      (pathSites x z).map (fineSite g h).toEmbedding := by
  ext y
  obtain ⟨y,rfl⟩ := (fineSite g h).surjective y
  rw [Finset.mem_map_equiv,Equiv.symm_apply_apply]
  change g.symSite h y ∈ _ ↔ _
  have hq : symMap h y ∈ pathSites (symMap h x) (symMap h z) ↔
      y ∈ pathSites x z := by
    rw [coarse_pathSites_sym]
    change coarseSite h y ∈ _ ↔ _
    simp
  rw [← hq, pathSites_mem,pathSites_mem]
  simp only [StepGrid.symSite,add_le_add_iff_right,add_right_cancel_iff]

theorem bondPathSites_sym (g : StepGrid) (h : Bool × Bool × Bool) (e f : EdgeOf Lattice) :
    bondPathSites (g.symBond h e) (g.symBond h f) =
      (bondPathSites e f).map (fineSite g h).toEmbedding := by
  unfold bondPathSites
  change pathSites (g.symBond h e).1 (g.symBond h f).1 ∪
      pathSites (g.symBond h e).1 (Periods.plane.tip (g.symBond h f)) ∪
      pathSites (Periods.plane.tip (g.symBond h e)) (g.symBond h f).1 ∪
      pathSites (Periods.plane.tip (g.symBond h e)) (Periods.plane.tip (g.symBond h f)) =
    (pathSites e.1 f.1 ∪ pathSites e.1 (Periods.plane.tip f) ∪
      pathSites (Periods.plane.tip e) f.1 ∪
      pathSites (Periods.plane.tip e) (Periods.plane.tip f)).map (fineSite g h).toEmbedding
  rcases fine_endpoints g h e with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
    rcases fine_endpoints g h f with ⟨hc,hd⟩ | ⟨hc,hd⟩ <;>
    simp only [ha,hb,hc,hd,pathSites_sym,Finset.map_union] <;>
    ac_rfl

theorem coarse_bondPathSites_sym (h : Bool × Bool × Bool) (e f : EdgeOf Lattice) :
    bondPathSites (symEdge h e) (symEdge h f) =
      (bondPathSites e f).map (coarseSite h).toEmbedding := by
  unfold bondPathSites
  change pathSites (symEdge h e).1 (symEdge h f).1 ∪
      pathSites (symEdge h e).1 (Periods.plane.tip (symEdge h f)) ∪
      pathSites (Periods.plane.tip (symEdge h e)) (symEdge h f).1 ∪
      pathSites (Periods.plane.tip (symEdge h e)) (Periods.plane.tip (symEdge h f)) =
    (pathSites e.1 f.1 ∪ pathSites e.1 (Periods.plane.tip f) ∪
      pathSites (Periods.plane.tip e) f.1 ∪
      pathSites (Periods.plane.tip e) (Periods.plane.tip f)).map (coarseSite h).toEmbedding
  rcases coarse_endpoints h e with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
    rcases coarse_endpoints h f with ⟨hc,hd⟩ | ⟨hc,hd⟩ <;>
    simp only [ha,hb,hc,hd,coarse_pathSites_sym,Finset.map_union] <;>
    ac_rfl

def pathEdgeEquiv : EdgeOf Lattice ≃ Bond 0 where
  toFun e := (toPlane e.1,e.2)
  invFun e := (toLattice e.1,e.2)
  left_inv e := by
    apply Prod.ext
    · ext i
      fin_cases i <;> rfl
    · rfl
  right_inv e := by obtain ⟨⟨x,y⟩,i⟩ := e; rfl

noncomputable def pathEdges (x z : Lattice) : Finset (EdgeOf Lattice) :=
  (pathBonds (toPlane x) (toPlane (z - x))).map pathEdgeEquiv.symm.toEmbedding

theorem pathEdges_mem (x z : Lattice) (e : EdgeOf Lattice) :
    e ∈ pathEdges x z ↔
      (min (x e.2) (z e.2) ≤ e.1 e.2 ∧ e.1 e.2 < max (x e.2) (z e.2)) ∧
      (e.1 (1 - e.2) = x (1 - e.2) ∨ e.1 (1 - e.2) = z (1 - e.2)) := by
  obtain ⟨y,i⟩ := e
  have he : (y,i) ∈ pathEdges x z ↔
      pathEdgeEquiv (y,i) ∈ pathBonds (toPlane x) (toPlane (z-x)) := by
    unfold pathEdges
    exact Finset.mem_map_equiv
  rw [he]
  fin_cases i
  · change pathEdgeEquiv (y,0) ∈ pathBonds (toPlane x) (toPlane (z-x)) ↔
      (min (x 0) (z 0) ≤ y 0 ∧ y 0 < max (x 0) (z 0)) ∧ (y 1 = x 1 ∨ y 1 = z 1)
    have hs :
        pathEdgeEquiv (y,0) ∈ pathBonds (toPlane x) (toPlane (z-x)) ↔
        ∃ a b : ℤ, (min 0 (z 0 - x 0) ≤ a ∧ a < max 0 (z 0 - x 0)) ∧
          (b = 0 ∨ b = z 1 - x 1) ∧ x 0 + a = y 0 ∧ x 1 + b = y 1 := by
      simp only [pathEdgeEquiv,Equiv.coe_fn_mk,pathBonds,Finset.mem_union,Finset.mem_image,
        Finset.mem_product,Finset.mem_Ico,Finset.mem_insert,Prod.exists,
        Prod.mk.injEq,toPlane,coordInt,Pi.sub_apply]
      change
        ((∃ a b : ℤ, ((min 0 (z 0 - x 0) ≤ a ∧ a < max 0 (z 0 - x 0)) ∧
          (b = 0 ∨ b ∈ ({z 1 - x 1} : Finset ℤ))) ∧
          (x 0 + a, x 1 + b) = (y 0, y 1) ∧ True) ∨
        ∃ a b : ℤ, ((a = 0 ∨ a ∈ ({z 0 - x 0} : Finset ℤ)) ∧
          min 0 (z 1 - x 1) ≤ b ∧ b < max 0 (z 1 - x 1)) ∧
          (x 0 + a, x 1 + b) = (y 0, y 1) ∧ (1 : Fin 2) = 0) ↔ _
      simp [and_assoc]
    rw [hs]
    constructor
    · rintro ⟨a,b,ha,hb,hx,hy⟩
      omega
    · intro hy
      exact ⟨y 0 - x 0,y 1 - x 1,by omega,by omega,by omega,by omega⟩
  · change pathEdgeEquiv (y,1) ∈ pathBonds (toPlane x) (toPlane (z-x)) ↔
      (min (x 1) (z 1) ≤ y 1 ∧ y 1 < max (x 1) (z 1)) ∧ (y 0 = x 0 ∨ y 0 = z 0)
    have hs :
        pathEdgeEquiv (y,1) ∈ pathBonds (toPlane x) (toPlane (z-x)) ↔
        ∃ a b : ℤ, (a = 0 ∨ a = z 0 - x 0) ∧
          (min 0 (z 1 - x 1) ≤ b ∧ b < max 0 (z 1 - x 1)) ∧
          x 0 + a = y 0 ∧ x 1 + b = y 1 := by
      simp only [pathEdgeEquiv,Equiv.coe_fn_mk,pathBonds,Finset.mem_union,Finset.mem_image,
        Finset.mem_product,Finset.mem_Ico,Finset.mem_insert,Prod.exists,
        Prod.mk.injEq,toPlane,coordInt,Pi.sub_apply]
      change
        ((∃ a b : ℤ, ((min 0 (z 0 - x 0) ≤ a ∧ a < max 0 (z 0 - x 0)) ∧
          (b = 0 ∨ b ∈ ({z 1 - x 1} : Finset ℤ))) ∧
          (x 0 + a, x 1 + b) = (y 0, y 1) ∧ (0 : Fin 2) = 1) ∨
        ∃ a b : ℤ, ((a = 0 ∨ a ∈ ({z 0 - x 0} : Finset ℤ)) ∧
          min 0 (z 1 - x 1) ≤ b ∧ b < max 0 (z 1 - x 1)) ∧
          (x 0 + a, x 1 + b) = (y 0, y 1) ∧ True) ↔ _
      simp [and_assoc]
    rw [hs]
    constructor
    · rintro ⟨a,b,ha,hb,hx,hy⟩
      omega
    · intro hy
      exact ⟨y 0 - x 0,y 1 - x 1,by omega,by omega,by omega,by omega⟩

theorem pathEdges_places (x z : Lattice) (e : EdgeOf Lattice) :
    e ∈ pathEdges x z ↔ edgePlace e ∈ pathSites (2 • x) (2 • z) := by
  rw [pathEdges_mem,pathSites_mem]
  obtain ⟨y,i⟩ := e
  fin_cases i <;>
    simp [edgePlace,unitStep,min_le_iff,lt_max_iff] <;> omega

private theorem mem_path_affine (h : Bool × Bool × Bool) (a x y z : Lattice) :
    symMap h y + a ∈ pathSites (symMap h x + a) (symMap h z + a) ↔
      y ∈ pathSites x z := by
  have hq : symMap h y ∈ pathSites (symMap h x) (symMap h z) ↔ y ∈ pathSites x z := by
    rw [coarse_pathSites_sym]
    change coarseSite h y ∈ _ ↔ _
    simp
  rw [← hq,pathSites_mem,pathSites_mem]
  simp only [Pi.add_apply,add_le_add_iff_right,add_right_cancel_iff]

theorem pathEdges_sym (g : StepGrid) (h : Bool × Bool × Bool) (x z : Lattice) :
    pathEdges (g.symSite h x) (g.symSite h z) =
      (pathEdges x z).map (fineBond g h).toEmbedding := by
  ext e
  obtain ⟨e,rfl⟩ := (fineBond g h).surjective e
  rw [Finset.mem_map_equiv,Equiv.symm_apply_apply]
  change g.symBond h e ∈ _ ↔ _
  rw [pathEdges_places,pathEdges_places,fine_edgePlace_sym]
  have hq (y : Lattice) : 2 • g.symSite h y = placeMap g h (2 • y) :=
    sitePlace_sym g h y
  rw [hq x,hq z]
  exact mem_path_affine h (2 • centreShift g h) (2 • x) (edgePlace e) (2 • z)

theorem pathEdges_unit_pos (x : Lattice) (i : Fin 2) :
    pathEdges x (x + unitStep i) = { (x,i) } := by
  ext e
  obtain ⟨y,j⟩ := e
  rw [pathEdges_mem,Finset.mem_singleton]
  fin_cases i <;> fin_cases j <;>
    simp [unitStep,Prod.ext_iff] <;>
    constructor <;> intro he
  all_goals
    first
    | subst y; simp
    | funext k; fin_cases k <;> simp <;> omega

theorem pathEdges_unit_neg (x : Lattice) (i : Fin 2) :
    pathEdges x (x - unitStep i) = { (x - unitStep i,i) } := by
  ext e
  obtain ⟨y,j⟩ := e
  rw [pathEdges_mem,Finset.mem_singleton]
  fin_cases i <;> fin_cases j <;>
    simp [unitStep,Prod.ext_iff] <;>
    constructor <;> intro he
  all_goals
    first
    | subst y; simp
    | funext k; fin_cases k <;> simp <;> omega

end SigmaModel.ExpSquareSymmetry








