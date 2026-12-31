module

public import SigmaModel.Defs.Exp.Opened

/-! Plane relabeling of points, bonds and step labels (L1092–L1093, L1752). -/

@[expose] public section

namespace SigmaModel.OutputSymmetryTools

open Classical
open scoped Matrix

/-- Equivalence of positively oriented bonds under a translation. -/
def edgeShift (a : Lattice) : EdgeOf Lattice ≃ EdgeOf Lattice :=
  (Equiv.addRight a).prodCongr (Equiv.refl _)

/-- The inverse code for a signed permutation of the two axes. -/
def inverseCode (g : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (g.1, if g.1 then g.2.2 else g.2.1, if g.1 then g.2.1 else g.2.2)

theorem inverse_involutive (g : Bool × Bool × Bool) :
    inverseCode (inverseCode g) = g := by
  obtain ⟨a, b, c⟩ := g
  cases a <;> rfl

private theorem sym_coord (g : Bool × Bool × Bool) (x : Lattice) :
    symMap g x =
      ![(if g.2.1 then -1 else 1) * (if g.1 then x 1 else x 0),
        (if g.2.2 then -1 else 1) * if g.1 then x 0 else x 1] := by
  obtain ⟨a, b, c⟩ := g
  funext i
  fin_cases i <;> cases a <;> cases b <;> cases c <;>
    simp [symMap, toLattice, toPlane, sqMap, coordInt] <;> exact Int.cast_id

theorem sym_inverse (g : Bool × Bool × Bool) (x : Lattice) :
    symMap (inverseCode g) (symMap g x) = x := by
  obtain ⟨a, b, c⟩ := g
  ext i
  fin_cases i <;> cases a <;> cases b <;> cases c <;> simp [sym_coord, inverseCode]

private theorem edge_formula (g : Bool × Bool × Bool) (e : EdgeOf Lattice) :
    let i := if g.1 then 1 - e.2 else e.2
    symEdge g e = (if (if i = 0 then g.2.1 else g.2.2) then
      symMap g (Periods.plane.tip e) else symMap g e.1, i) := by
  obtain ⟨a, b, c⟩ := g
  obtain ⟨x, i⟩ := e
  fin_cases i <;> cases a <;> cases b <;> cases c <;> rfl

theorem edge_inverse (g : Bool × Bool × Bool) (e : EdgeOf Lattice) :
    symEdge (inverseCode g) (symEdge g e) = e := by
  obtain ⟨a, b, c⟩ := g
  obtain ⟨x, i⟩ := e
  fin_cases i <;> cases a <;> cases b <;> cases c <;>
    simp only [edge_formula, inverseCode] <;>
    simp [sym_coord, Periods.tip, Periods.plane, Periods.step, unitStep, Pi.add_apply] <;>
    ext j <;> fin_cases j <;> simp [Matrix.vecHead, Matrix.vecTail]

/-- A signed axis permutation of lattice points as an equivalence. -/
def squareSite (g : Bool × Bool × Bool) : Lattice ≃ Lattice :=
  ⟨symMap g, symMap (inverseCode g), sym_inverse g, fun x => by
    simpa only [inverse_involutive] using sym_inverse (inverseCode g) x⟩

/-- The corresponding equivalence of positive bonds, allowing reversal of endpoints. -/
def squareBond (g : Bool × Bool × Bool) : EdgeOf Lattice ≃ EdgeOf Lattice :=
  ⟨symEdge g, symEdge (inverseCode g), edge_inverse g, fun e => by
    simpa only [inverse_involutive] using edge_inverse (inverseCode g) e⟩

private theorem sym_add (g : Bool × Bool × Bool) (x y : Lattice) :
    symMap g (x + y) = symMap g x + symMap g y := by
  obtain ⟨a, b, c⟩ := g
  ext i
  fin_cases i <;> cases a <;> cases b <;> cases c <;> simp [sym_coord, Pi.add_apply, add_comm]

private theorem sym_step (g : Bool × Bool × Bool) (μ : Fin 2) :
    let i := if g.1 then 1 - μ else μ
    symMap g (unitStep μ) =
      if (if i = 0 then g.2.1 else g.2.2) then -unitStep i else unitStep i := by
  obtain ⟨a, b, c⟩ := g
  fin_cases μ <;> cases a <;> cases b <;> cases c <;>
    ext j <;> fin_cases j <;> simp [sym_coord, unitStep]

/-- A bond and its image have the corresponding unordered endpoints. -/
def Endpoints {G : Type} [AddCommGroup G] (T : Periods G)
    (v : G → G) (b : EdgeOf G → EdgeOf G) : Prop :=
  ∀ f, ((b f).1 = v f.1 ∧ T.tip (b f) = v (T.tip f)) ∨
    ((b f).1 = v (T.tip f) ∧ T.tip (b f) = v f.1)

theorem endpoints_shift (a : Lattice) :
    Endpoints Periods.plane (Equiv.addRight a) (edgeShift a) := by
  intro f
  exact Or.inl ⟨rfl, by simp [edgeShift, Periods.tip, add_right_comm]⟩

theorem endpoints_square (g : Bool × Bool × Bool) :
    Endpoints Periods.plane (squareSite g) (squareBond g) := by
  intro f
  let i := if g.1 then 1 - f.2 else f.2
  change ((symEdge g f).1 = symMap g f.1 ∧
      Periods.plane.tip (symEdge g f) = symMap g (Periods.plane.tip f)) ∨
    ((symEdge g f).1 = symMap g (Periods.plane.tip f) ∧
      Periods.plane.tip (symEdge g f) = symMap g f.1)
  have he : symEdge g f = (if (if i = 0 then g.2.1 else g.2.2) then
    symMap g (Periods.plane.tip f) else symMap g f.1, i) := edge_formula g f
  have hs : symMap g (unitStep f.2) =
      if (if i = 0 then g.2.1 else g.2.2) then -unitStep i else unitStep i :=
    sym_step g f.2
  by_cases h : (if i = 0 then g.2.1 else g.2.2) = true
  · rw [he, ite_eq_left h]
    right
    refine ⟨rfl, ?_⟩
    change symMap g (f.1 + unitStep f.2) + unitStep i = symMap g f.1
    rw [sym_add, hs, ite_eq_left h]
    abel
  · rw [he, ite_eq_right h]
    left
    refine ⟨rfl, ?_⟩
    change symMap g f.1 + unitStep i = symMap g (f.1 + unitStep f.2)
    rw [sym_add, hs, ite_eq_right h]

theorem bonds_map_of_endpoints {G : Type} [AddCommGroup G] {T : Periods G}
    {v : G ≃ G} {b : EdgeOf G ≃ EdgeOf G} (h : Endpoints T v b) (P : Finset G) :
    T.bondsIn (P.map v.toEmbedding) = (T.bondsIn P).map b.toEmbedding := by
  ext f
  obtain ⟨f, rfl⟩ := b.surjective f
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  simp only [Periods.bondsIn, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    and_true]
  rcases h f with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · simp [h₁, h₂]
  · simp [h₁, h₂, and_comm]

theorem diff_map_of_endpoints {G : Type} [AddCommGroup G] {T : Periods G}
    {v : G ≃ G} {b : EdgeOf G ≃ EdgeOf G} (h : Endpoints T v b)
    {n : ℕ} (V : Config G n) (f : EdgeOf G) :
    ‖T.diff V (b f)‖ = ‖T.diff (V ∘ v) f‖ := by
  unfold Periods.diff
  rcases h f with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · simp [h₁, h₂]
  · simp only [h₁, h₂, Function.comp_apply, norm_sub_rev]

theorem label_inverse {G G' : Type}
    (v : G ≃ G) (b : EdgeOf G ≃ EdgeOf G)
    (v' : G' ≃ G') (b' : EdgeOf G' ≃ EdgeOf G') (l : StepLabel G G') :
    StepLabel.map v.symm b.symm v'.symm b'.symm (StepLabel.map v b v' b' l) = l := by
  cases l with
  | old P J => simp [StepLabel.map, Finset.image_image, Function.comp_def]
  | term k o P r => simp [StepLabel.map, Finset.image_image, Function.comp_def]
  | prof a => cases a <;> simp [StepLabel.map]
  | _ => simp [StepLabel.map]

/-- Relabeling sites and bonds by equivalences induces an equivalence of step labels. -/
noncomputable def labelEquiv {G G' : Type}
    (v : G ≃ G) (b : EdgeOf G ≃ EdgeOf G)
    (v' : G' ≃ G') (b' : EdgeOf G' ≃ EdgeOf G') : StepLabel G G' ≃ StepLabel G G' where
  toFun := StepLabel.map v b v' b'
  invFun := StepLabel.map v.symm b.symm v'.symm b'.symm
  left_inv := label_inverse v b v' b'
  right_inv l := by simpa using label_inverse v.symm b.symm v'.symm b'.symm l

theorem labelEquiv_order {G G' : Type}
    (v : G ≃ G) (b : EdgeOf G ≃ EdgeOf G)
    (v' : G' ≃ G') (b' : EdgeOf G' ≃ EdgeOf G') (l : StepLabel G G') :
    (labelEquiv v b v' b' l).order = l.order := by
  cases l <;> rfl

theorem labelEquiv_outs {G G' : Type}
    (v : G ≃ G) (b : EdgeOf G ≃ EdgeOf G)
    (v' : G' ≃ G') (b' : EdgeOf G' ≃ EdgeOf G') (l : StepLabel G G') :
    (labelEquiv v b v' b' l).outs = l.outs.map b'.toEmbedding := by
  cases l <;> simp [labelEquiv, StepLabel.map, StepLabel.outs]

/-- The affine lattice offset of the symmetry about the centre of the block at zero. -/
def centreShift (g : StepGrid) (c : Bool × Bool × Bool) : Lattice :=
  fun μ => (g.twiceCentre μ - symMap c g.twiceCentre μ) / 2

end SigmaModel.OutputSymmetryTools

