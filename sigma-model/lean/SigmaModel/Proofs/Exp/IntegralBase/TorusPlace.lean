module

public import SigmaModel.Statements.Exp.Weights
public import SigmaModel.Proofs.Obs.Loads.Distance

/-! Distances between the stencils used at fixed physical spins in SelectionIntegralBase, L1501. -/

public section

namespace SigmaModel.IntegralBase

open scoped Matrix

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (T : Periods G)

/-- A lift gives an upper bound for the distance of two torus places. -/
theorem torus_place_le (a b p : Lattice) (hp : T.proj p = 0) :
    T.placeDist a b ≤ euclNorm (a - b + 2 • p) / 2 := by
  unfold Periods.placeDist
  have hb : BddBelow (Set.range fun p : {p : Lattice // T.proj p = 0} =>
      euclNorm (a - b + 2 • (p : Lattice)) / 2) :=
    ⟨0, fun y hy => by obtain ⟨q, rfl⟩ := hy; exact by unfold euclNorm; positivity⟩
  exact ciInf_le hb ⟨p,hp⟩

theorem torus_place_symm (a b : Lattice) : T.placeDist a b = T.placeDist b a := by
  let _ : Nonempty {p : Lattice // T.proj p = 0} := ⟨⟨0,map_zero _⟩⟩
  have h (a b : Lattice) : T.placeDist a b ≤ T.placeDist b a := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨p, hp⟩ := exists_lt_of_ciInf_lt
      (f := fun p : {p : Lattice // T.proj p = 0} => euclNorm (b - a + 2 • (p : Lattice))/2)
      (show T.placeDist b a < T.placeDist b a + ε by linarith)
    have h := torus_place_le T a b (-p.val) (by simp [p.property])
    rw [show a - b + 2 • (-p.val) = -(b-a+2 • p.val) by abel, ObsLoads.euclNorm_neg] at h
    exact h.trans hp.le
  exact le_antisymm (h a b) (h b a)

theorem torus_place_triangle (a b c : Lattice) :
    T.placeDist a c ≤ T.placeDist a b + T.placeDist b c := by
  let _ : Nonempty {p : Lattice // T.proj p = 0} := ⟨⟨0,map_zero _⟩⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨p, hp⟩ := exists_lt_of_ciInf_lt (f := fun p : {p : Lattice // T.proj p = 0} =>
    euclNorm (a - b + 2 • (p : Lattice))/2)
    (show T.placeDist a b < T.placeDist a b + ε/2 by linarith)
  obtain ⟨q, hq⟩ := exists_lt_of_ciInf_lt (f := fun p : {p : Lattice // T.proj p = 0} =>
    euclNorm (b - c + 2 • (p : Lattice))/2)
    (show T.placeDist b c < T.placeDist b c + ε/2 by linarith)
  have h := torus_place_le T a c (p.val + q.val) (by simp [p.property,q.property])
  rw [show a - c + 2 • (p.val+q.val) = (a-b+2 • p.val)+(b-c+2 • q.val) by abel] at h
  linarith [ObsLoads.euclNorm_add_le (a-b+2 • p.val) (b-c+2 • q.val)]

theorem torus_place_shift (a b p q : Lattice) (hp : T.proj p = 0) (hq : T.proj q = 0) :
    T.placeDist a b ≤ placeDist (a + 2 • p) (b + 2 • q) := by
  have h := torus_place_le T a b (p-q) (by simp [hp,hq])
  unfold placeDist
  convert h using 2
  abel_nf

theorem torus_place_shift_eq (a b p q : Lattice) (hp : T.proj p = 0) (hq : T.proj q = 0) :
    T.placeDist (a+2 • p) (b+2 • q) = T.placeDist a b := by
  let _ : Nonempty {p : Lattice // T.proj p = 0} := ⟨⟨0,map_zero _⟩⟩
  have h (a b p q : Lattice) (hp : T.proj p = 0) (hq : T.proj q = 0) :
      T.placeDist (a+2 • p) (b+2 • q) ≤ T.placeDist a b := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨r, hr⟩ := exists_lt_of_ciInf_lt
      (f := fun p : {p : Lattice // T.proj p = 0} => euclNorm (a - b + 2 • (p : Lattice))/2)
      (show T.placeDist a b < T.placeDist a b + ε by linarith)
    have h := torus_place_le T (a+2 • p) (b+2 • q) (r.val-p+q)
      (by simp [hp,hq,r.property])
    rw [show a+2 • p-(b+2 • q)+2 • (r.val-p+q) = a-b+2 • r.val by abel] at h
    exact h.trans hr.le
  refine le_antisymm (h a b p q hp hq) ?_
  have h' := h (a+2 • p) (b+2 • q) (-p) (-q) (by simp [hp]) (by simp [hq])
  simpa [← smul_neg] using h'

theorem sitePlace_proj (z : Lattice) (a : Lattice) :
    T.placeDist (T.sitePlace (T.proj z)) a = T.placeDist (2 • z) a := by
  let p := z - T.lift (T.proj z)
  have hp : T.proj p = 0 := by simp [p,T.proj_lift]
  have h := torus_place_shift_eq T (T.sitePlace (T.proj z)) a p 0 hp (map_zero _)
  rw [show T.sitePlace (T.proj z)+2 • p = 2 • z by
    dsimp [Periods.sitePlace,p]; abel, nsmul_zero, add_zero] at h
  exact h.symm

theorem bondPlace_proj (e : EdgeOf Lattice) (a : Lattice) :
    T.placeDist (T.bondPlace (T.projEdge e)) a = T.placeDist (edgePlace e) a := by
  let p := e.1 - T.lift (T.proj e.1)
  have hp : T.proj p = 0 := by simp [p,T.proj_lift]
  have h := torus_place_shift_eq T (T.bondPlace (T.projEdge e)) a p 0 hp (map_zero _)
  rw [show T.bondPlace (T.projEdge e)+2 • p = edgePlace e by
    funext i
    simp [Periods.bondPlace, Periods.projEdge, edgePlace, p, two_mul]
    abel, nsmul_zero, add_zero] at h
  exact h.symm

theorem blockPlace_proj (g : StepGrid) (T' : Periods G') (hc : T.IsCoarse g T')
    (Y : Lattice) (a : Lattice) :
    T.placeDist (g.blockPlace (T'.lift (T'.proj Y))) a = T.placeDist (g.blockPlace Y) a := by
  let p := Y - T'.lift (T'.proj Y)
  have hp : T'.proj p = 0 := by simp [p,T'.proj_lift]
  have hp' : T.proj (g.mat *ᵥ p) = 0 := (hc _).mpr ⟨p,hp,rfl⟩
  have h := torus_place_shift_eq T (g.blockPlace (T'.lift (T'.proj Y))) a
    (g.mat *ᵥ p) 0 hp' (map_zero _)
  rw [show g.blockPlace (T'.lift (T'.proj Y))+2 • (g.mat *ᵥ p) = g.blockPlace Y by
    unfold StepGrid.blockPlace
    funext i
    simp [p, Matrix.mulVec_sub, two_mul]
    abel, nsmul_zero, add_zero] at h
  exact h.symm

theorem coarsePlace_proj (g : StepGrid) (T' : Periods G') (hc : T.IsCoarse g T')
    (e : EdgeOf Lattice) (a : Lattice) :
    T.placeDist (g.coarsePlace (T'.lift (T'.proj e.1),e.2)) a =
      T.placeDist (g.coarsePlace e) a := by
  let p := e.1 - T'.lift (T'.proj e.1)
  have hp : T'.proj p = 0 := by simp [p,T'.proj_lift]
  have hp' : T.proj (g.mat *ᵥ p) = 0 := (hc _).mpr ⟨p,hp,rfl⟩
  have h := torus_place_shift_eq T (g.coarsePlace (T'.lift (T'.proj e.1),e.2)) a
    (g.mat *ᵥ p) 0 hp' (map_zero _)
  rw [show g.coarsePlace (T'.lift (T'.proj e.1),e.2)+2 • (g.mat *ᵥ p) = g.coarsePlace e by
    unfold StepGrid.coarsePlace
    have he : edgePlace e = edgePlace (T'.lift (T'.proj e.1),e.2) + 2 • p := by
      funext i
      simp [edgePlace,p,two_mul]
      abel
    rw [he, Matrix.mulVec_add, Matrix.mulVec_smul]
    funext i
    simp [two_mul]
    abel, nsmul_zero, add_zero] at h
  exact h.symm

end SigmaModel.IntegralBase

