module

public import SigmaModel.Proofs.Step.Symmetry.Action
public import SigmaModel.Proofs.Step.Symmetry.FoldMove
import SigmaModel.Proofs.Obs.TorusStep.TorusStep
import SigmaModel.Proofs.Obs.Fold.NormalEquations
import SigmaModel.Proofs.Exp.Failure.Geometry

/-!
# Directed edges under spatial symmetries (FormalSymmetry, L1093, L1934)
Covariance of gradient rows and origin weights.
-/

@[expose] public section

namespace SigmaModel.StepSymmetry

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- A spatial permutation on edges, with the endpoint order recorded by a Boolean. -/
structure EdgeMove (T : Periods G) (f : G ≃ G) where
  edge : EdgeOf G ≃ EdgeOf G
  reversed : EdgeOf G → Bool
  base : ∀ r, (edge r).1 = if reversed r then f (T.tip r) else f r.1
  tip : ∀ r, T.tip (edge r) = if reversed r then f r.1 else f (T.tip r)

namespace EdgeMove

variable {T : Periods G} {f : G ≃ G} (E : EdgeMove T f)

def sign (r : EdgeOf G) : ℝ := if E.reversed r then -1 else 1

theorem sign_sq (r : EdgeOf G) : E.sign r * E.sign r = 1 := by
  unfold sign
  split_ifs <;> norm_num

abbrev row : RowOf G ≃ RowOf G := Equiv.prodCongr (Equiv.refl (Fin 2)) E.edge

abbrev rowSign (r : RowOf G) : ℝ := E.sign r.2

theorem rowSign_sq (r : RowOf G) : E.rowSign r * E.rowSign r = 1 := E.sign_sq r.2

theorem grad_move : KernelMoved E.edge f E.sign (fun _ => 1) (gradKer T.step) := by
  classical
  intro r x
  unfold gradKer
  change ((if f x = T.tip (E.edge r) then 1 else 0) -
      if f x = (E.edge r).1 then 1 else 0) =
      E.sign r * 1 * ((if x = T.tip r then 1 else 0) - if x = r.1 then 1 else 0)
  rw [E.base, E.tip]
  unfold sign
  by_cases hr : E.reversed r = true <;> simp [hr]

theorem row_move {K : EdgeOf G → EdgeOf G → ℝ} {c₀ : ℝ}
    (hK : KernelMoved E.edge E.edge E.sign E.sign K) :
    KernelMoved E.row f E.rowSign (fun _ => 1) (rowKer T.step c₀ K) := by
  intro r x
  rcases r with ⟨i,r⟩
  change (if i = 0 then √c₀ * gradKer T.step (E.edge r) (f x)
      else kerMul K (gradKer T.step) (E.edge r) (f x)) =
    E.sign r * 1 * (if i = 0 then √c₀ * gradKer T.step r x
      else kerMul K (gradKer T.step) r x)
  split_ifs
  · rw [E.grad_move]
    ring
  · exact kernel_mul_move hK E.grad_move E.sign_sq r x

theorem endWeight_move {T' : Periods G'} {g : StepGrid} {f' : G' ≃ G'}
    (hp : ∀ x, T.blockOf g T' (f x) = f' (T.blockOf g T' x))
    (Y : G') (r : EdgeOf G) : endWeight g T T' (E.edge r) (f' Y) = endWeight g T T' r Y := by
  classical
  unfold endWeight
  rw [E.base, E.tip]
  by_cases hr : E.reversed r = true <;> simp [hr, hp, add_comm]

theorem coarseWeight_move (Y : G) (r : EdgeOf G) :
    coarseEndWeight T (E.edge r) (f Y) = coarseEndWeight T r Y := by
  classical
  unfold coarseEndWeight
  rw [E.base, E.tip]
  by_cases hr : E.reversed r = true <;> simp [hr, add_comm]

def shift (T : Periods G) (z : G) : EdgeMove T (Equiv.addRight z) where
  edge := edgeShift z
  reversed := fun _ => false
  base _ := rfl
  tip r := by
    change r.1 + z + T.step r.2 = r.1 + T.step r.2 + z
    abel

end EdgeMove

open scoped Matrix

theorem adapted_cov_shift {𝒞 : StepClass} {g : StepGrid} {O : StepOps Lattice Lattice}
    {sym : Finset (Bool × Bool × Bool)} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    {ε ε' : EdgeCoef} (h : O.IsAdapted 𝒞 g sym κ C ε ε') (x y z : Lattice) :
    O.cov (x + g.mat *ᵥ z) (y + g.mat *ᵥ z) = O.cov x y := by
  rw [h.regular.step.1]
  exact ObsFold.cov_translate h.regular.grid h.regular.form h.regular.cov z x y

theorem adapted_fold_exact {𝒞 : StepClass} {g : StepGrid} {O : StepOps Lattice Lattice}
    {sym : Finset (Bool × Bool × Bool)} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    {ε ε' : EdgeCoef} (h : O.IsAdapted 𝒞 g sym κ C ε ε') (T : Periods G) (T' : Periods G')
    (hc : T.IsCoarse g T') : (O.fold T T').IsExact T.step T'.step 𝒞.c₀ := by
  obtain ⟨a, K, ha, hC⟩ := h.regular.cov.decay
  exact (TorusStep.proof O g 𝒞.c₀ 𝒞.c 𝒞.B a K G G' T T' h.valid.c_pos ha
    h.regular.grid.lawful h.regular.step.2.2.1 h.regular.exact h.regular.bounded
    h.regular.covariant ⟨C, ε, ε', h.regular.step, hC, fun x y z =>
      ObsFold.cov_translate h.regular.grid h.regular.form h.regular.cov z x y⟩ hc).1

theorem parent_shift {g : StepGrid} (T : Periods G) (T' : Periods G')
    (hg : g.IsLawful) (hc : T.IsCoarse g T') (z : Lattice) (x : G) :
    T.blockOf g T' (x + T.proj (g.mat *ᵥ z)) = T.blockOf g T' x + T'.proj z := by
  rw [← T.proj_lift x, ← map_add, ExpFailure.blockOf_project hg hc,
    hg.index_add, map_add, ExpFailure.blockOf_project hg hc]

theorem face_shift (T' : Periods G') (z Y o : G') :
    cornerWeight T' (Y + z) (o + z) = cornerWeight T' Y o := by
  classical
  unfold cornerWeight
  have h1 (x : G') : (Y + z + x = o + z) ↔ Y + x = o := by
    rw [add_right_comm Y z x, add_right_cancel_iff]
  have h2 : (Y + z + T'.step 0 + T'.step 1 = o + z) ↔
      Y + T'.step 0 + T'.step 1 = o := by
    rw [add_right_comm Y z, add_right_comm (Y + T'.step 0) z, add_right_cancel_iff]
  simp only [h1, h2, add_right_cancel_iff]

noncomputable def translationAction {𝒞 : StepClass} {g : StepGrid}
    {O : StepOps Lattice Lattice} {sym : Finset (Bool × Bool × Bool)}
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ} {ε ε' : EdgeCoef}
    (h : O.IsAdapted 𝒞 g sym κ C ε ε') (n : ℕ) (a : PolyCoef)
    (T : Periods G) (T' : Periods G') (hc : T.IsCoarse g T') (z : Lattice) :
    SpatialAction (formalInput n 𝒞.c₀ sym g O a T T') := by
  let I := formalInput n 𝒞.c₀ sym g O a T T'
  let xz := T.proj (g.mat *ᵥ z)
  let Yz := T'.proj z
  let E := EdgeMove.shift T xz
  let E' := EdgeMove.shift T' Yz
  have hg := h.regular.grid.lawful
  have hp (x : G) : I.parent (x + xz) = I.parent x + Yz := parent_shift T T' hg hc z x
  have hR : KernelMoved E.edge E.edge E.sign E.sign I.ops.root := by
    intro e f
    simpa only [I, formalInput, E, xz, EdgeMove.shift, EdgeMove.sign, Bool.false_eq_true,
      ite_false, one_mul]
      using root_fold_shift T T' hg hc h.regular.step.2.2.2.1 z e f
  have hR' : KernelMoved E'.edge E'.edge E'.sign E'.sign I.ops.root' := by
    intro e f
    simpa only [I, formalInput, E', Yz, EdgeMove.shift, EdgeMove.sign, Bool.false_eq_true,
      ite_false, one_mul]
      using root'_fold_shift T T' h.regular.step.2.2.2.2 z e f
  have hrow : KernelMoved E.row (Equiv.addRight xz) E.rowSign (fun _ => 1) I.rows :=
    E.row_move hR
  have hrow' : KernelMoved E'.row (Equiv.addRight Yz) E'.rowSign (fun _ => 1) I.rows' :=
    E'.row_move hR'
  refine {
    fine := Equiv.addRight xz
    coarse := Equiv.addRight Yz
    rows := E.row
    rows' := E'.row
    faces := Equiv.addRight Yz
    sign := E.rowSign
    sign' := E'.rowSign
    signFace := fun _ => 1
    sign_sq := E.rowSign_sq
    sign'_sq := E'.rowSign_sq
    signFace_sq := fun _ => one_mul _
    parent := hp
    cov := ?_
    avg := ?_
    row := hrow
    row' := hrow'
    isoM := ?_
    isoN := ?_
    fineWeight := ?_
    coarseWeight := ?_
    faceWeight := ?_
    disp := id
    disp_move := ?_
    unitSum := fun _ => rfl
    symSum := fun _ _ => rfl }
  · intro x y
    change I.ops.cov (x + xz) (y + xz) = 1 * 1 * I.ops.cov x y
    rw [one_mul, one_mul]
    exact cov_fold_shift T T' hg hc (adapted_cov_shift h) z x y
  · intro Y x
    change I.ops.avg (Y + Yz) (x + xz) = 1 * 1 * I.ops.avg Y x
    rw [one_mul, one_mul]
    exact avg_fold_shift T T' hg hc h.regular.step.2.2.1 z Y x
  · intro r f
    cases r with
    | inl r =>
      simpa only [formalInput, Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl, E, E',
        xz, Yz, EdgeMove.row,
        EdgeMove.shift, EdgeMove.rowSign, EdgeMove.sign, Bool.false_eq_true, ite_false,
        one_mul] using isoM_fine_fold_shift T T' hg hc h.regular.covariant z r f
    | inr Y =>
      have hex := adapted_fold_exact h T T' hc
      change I.ops.isoM (.inr (Y + Yz)) (E'.row f) = 1 * E'.rowSign f * I.ops.isoM (.inr Y) f
      change (O.fold T T').isoM (.inr (Y + Yz)) (E'.row f) =
        1 * E'.rowSign f * (O.fold T T').isoM (.inr Y) f
      rw [hex.isoM_coarse, hex.isoM_coarse, one_mul]
      exact (hrow' f Y).trans (by rw [mul_one]; rfl)
  · intro r f
    have he := isoN_fold_shift T T' h.regular.covariant z r f
    cases r <;>
      simpa only [formalInput, Sum.elim_inl, Sum.elim_inr, E', Yz, EdgeMove.row, EdgeMove.shift,
        EdgeMove.rowSign, EdgeMove.sign, Bool.false_eq_true, ite_false, one_mul] using he
  · intro Y r
    exact E.endWeight_move (T' := T') (g := g) (f' := Equiv.addRight Yz)
      (fun x => hp x) Y r.2
  · intro Y r
    exact E'.coarseWeight_move Y r.2
  · intro Y Z
    exact face_shift T' Yz Z Y
  · intro o r
    change (o + T.proj (toLattice r)) + xz = o + xz + T.proj (toLattice r)
    abel

end SigmaModel.StepSymmetry
