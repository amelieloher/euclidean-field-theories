module

public import SigmaModel.Proofs.Obs.TorusStep.Ingredients
public import SigmaModel.Proofs.Step.Symmetry.Vector
import SigmaModel.Proofs.Obs.Fold.NormalEquations

/-!
# Folding translation-covariant kernels for FormalSymmetry (L1047–L1055, L1093)
Translations of the representatives may differ by periods. Reindex the whole fibre.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel.StepSymmetry

open ObsTorus ObsTorus.PeriodQuotient

/-- Translation of the plane representatives and of the quotient indices. -/
structure QuotientShift {Γ X Y : Type} [AddGroup Γ] (P : PeriodQuotient Γ X Y)
    (v : Γ → Lattice) where
  plane : Lattice → X ≃ X
  torus : Lattice → Y ≃ Y
  period : ∀ γ x, P.shift γ x = plane (v γ) x
  proj : ∀ z x, P.proj (plane z x) = torus z (P.proj x)

namespace QuotientShift

variable {Γ X Y U V : Type} [AddGroup Γ] {v : Γ → Lattice}
  {P : PeriodQuotient Γ X Y} {Q : PeriodQuotient Γ U V}

def rightTag (S : QuotientShift P v) (J : Type) : QuotientShift (P.rightTag J) v where
  plane z := Equiv.prodCongr (S.plane z) (Equiv.refl J)
  torus z := Equiv.prodCongr (S.torus z) (Equiv.refl J)
  period γ x := Prod.ext (S.period γ x.1) rfl
  proj z x := Prod.ext (S.proj z x.1) rfl

def leftTag (S : QuotientShift P v) (J : Type) : QuotientShift (P.leftTag J) v where
  plane z := Equiv.prodCongr (Equiv.refl J) (S.plane z)
  torus z := Equiv.prodCongr (Equiv.refl J) (S.torus z)
  period γ x := Prod.ext rfl (S.period γ x.2)
  proj z x := Prod.ext rfl (S.proj z x.2)

def sum (S : QuotientShift P v) (R : QuotientShift Q v) : QuotientShift (P.sum Q) v where
  plane z := Equiv.sumCongr (S.plane z) (R.plane z)
  torus z := Equiv.sumCongr (S.torus z) (R.torus z)
  period γ x := by cases x with
    | inl x => exact congrArg Sum.inl (S.period γ x)
    | inr x => exact congrArg Sum.inr (R.period γ x)
  proj z x := by cases x with
    | inl x => exact congrArg Sum.inl (S.proj z x)
    | inr x => exact congrArg Sum.inr (R.proj z x)

/-- Folding preserves a simultaneous translation of both arguments. -/
theorem fold_shift (S : QuotientShift P v) (R : QuotientShift Q v)
    (K : X → U → ℝ) (h : ∀ z x y, K (S.plane z x) (R.plane z y) = K x y)
    (z : Lattice) (x : Y) (y : V) :
    P.fold Q K (S.torus z x) (R.torus z y) = P.fold Q K x y := by
  have hp : P.proj (S.plane z (P.lift x)) = P.proj (P.lift (S.torus z x)) := by
    rw [S.proj, P.proj_lift, P.proj_lift]
  obtain ⟨γ, hγ⟩ := (P.orbit _ _).mp hp
  let e := (R.plane z).trans (R.plane (v γ))
  have he (u : U) : Q.proj (e u) = R.torus z (Q.proj u) := by
    change Q.proj (R.plane (v γ) (R.plane z u)) = _
    rw [← R.period, Q.proj_shift, R.proj]
  let E : {u : U // Q.proj u = y} ≃ {u : U // Q.proj u = R.torus z y} :=
    { toFun u := ⟨e u, by rw [he, u.property]⟩
      invFun u := ⟨e.symm u, by
        apply (R.torus z).injective
        rw [← he, e.apply_symm_apply, u.property]⟩
      left_inv u := Subtype.ext (e.symm_apply_apply u)
      right_inv u := Subtype.ext (e.apply_symm_apply u) }
  unfold PeriodQuotient.fold foldKernel
  rw [← E.tsum_eq]
  apply tsum_congr
  intro u
  rw [← hγ, S.period]
  change K (S.plane (v γ) (S.plane z (P.lift x)))
    (R.plane (v γ) (R.plane z u.val)) = _
  rw [h, h]

end QuotientShift

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

def fineShift (T : Periods G) (T' : Periods G') {g : StepGrid}
    (hg : g.IsLawful) (hc : T.IsCoarse g T') :
    QuotientShift (fineSites T T' hg hc) Subtype.val where
  plane z := Equiv.addRight (g.mat *ᵥ z)
  torus z := Equiv.addRight (T.proj (g.mat *ᵥ z))
  period _γ _x := add_comm _ _
  proj _z x := map_add T.proj x _

def coarseShift (T' : Periods G') : QuotientShift (coarseSites T') Subtype.val where
  plane z := Equiv.addRight z
  torus z := Equiv.addRight (T'.proj z)
  period _γ _x := add_comm _ _
  proj _z x := map_add T'.proj x _

/-- Shift the base point of an edge or row. -/
abbrev edgeShift {A : Type} [AddCommGroup A] (z : A) : EdgeOf A ≃ EdgeOf A :=
  Equiv.prodCongr (Equiv.addRight z) (Equiv.refl (Fin 2))

abbrev rowShift {A : Type} [AddCommGroup A] (z : A) : RowOf A ≃ RowOf A :=
  Equiv.prodCongr (Equiv.refl (Fin 2)) (edgeShift z)

private theorem root_shift (ε : EdgeCoef) (z : Lattice) (e f : EdgeOf Lattice) :
    edgeKer ε (edgeShift z e) (edgeShift z f) = edgeKer ε e f := by
  rcases e with ⟨x,i⟩
  rcases f with ⟨y,j⟩
  change ε (y + z - (x + z)) i j = ε (y - x) i j
  rw [add_sub_add_right_eq_sub]

theorem cov_fold_shift (T : Periods G) (T' : Periods G') {g : StepGrid}
    (hg : g.IsLawful) (hc : T.IsCoarse g T') {O : StepOps Lattice Lattice}
    (h : ∀ x y z, O.cov (x + g.mat *ᵥ z) (y + g.mat *ᵥ z) = O.cov x y)
    (z : Lattice) (x y : G) :
    (O.fold T T').cov (x + T.proj (g.mat *ᵥ z)) (y + T.proj (g.mat *ᵥ z)) =
      (O.fold T T').cov x y :=
  (fineShift T T' hg hc).fold_shift (fineShift T T' hg hc) O.cov
    (fun z x y => h x y z) z x y

theorem avg_fold_shift (T : Periods G) (T' : Periods G') {g : StepGrid}
    (hg : g.IsLawful) (hc : T.IsCoarse g T') {O : StepOps Lattice Lattice}
    (h : O.avg = g.avg) (z : Lattice) (Y : G') (x : G) :
    (O.fold T T').avg (Y + T'.proj z) (x + T.proj (g.mat *ᵥ z)) = (O.fold T T').avg Y x :=
  (coarseShift T').fold_shift (fineShift T T' hg hc) O.avg
    (fun z Y x => by rw [h]; exact ObsFold.avg_translate g z Y x) z Y x

theorem root_fold_shift (T : Periods G) (T' : Periods G') {g : StepGrid}
    (hg : g.IsLawful) (hc : T.IsCoarse g T') {O : StepOps Lattice Lattice}
    {ε : EdgeCoef} (h : O.root = edgeKer ε) (z : Lattice) (e f : EdgeOf G) :
    (O.fold T T').root (edgeShift (T.proj (g.mat *ᵥ z)) e)
      (edgeShift (T.proj (g.mat *ᵥ z)) f) = (O.fold T T').root e f :=
  ((fineShift T T' hg hc).rightTag (Fin 2)).fold_shift
    ((fineShift T T' hg hc).rightTag (Fin 2)) O.root
    (fun z e f => by rw [h]; exact root_shift ε (g.mat *ᵥ z) e f) z e f

theorem root'_fold_shift (T : Periods G) (T' : Periods G') {O : StepOps Lattice Lattice}
    {ε' : EdgeCoef} (h : O.root' = edgeKer ε') (z : Lattice) (e f : EdgeOf G') :
    (O.fold T T').root' (edgeShift (T'.proj z) e) (edgeShift (T'.proj z) f) =
      (O.fold T T').root' e f :=
  ((coarseShift T').rightTag (Fin 2)).fold_shift
    ((coarseShift T').rightTag (Fin 2)) O.root'
    (fun z e f => by rw [h]; exact root_shift ε' z e f) z e f

theorem isoM_fine_fold_shift (T : Periods G) (T' : Periods G') {g : StepGrid}
    (hg : g.IsLawful) (hc : T.IsCoarse g T') {O : StepOps Lattice Lattice}
    (h : O.IsCovariant g) (z : Lattice) (e : RowOf G) (f : RowOf G') :
    (O.fold T T').isoM (.inl (rowShift (T.proj (g.mat *ᵥ z)) e))
      (rowShift (T'.proj z) f) = (O.fold T T').isoM (.inl e) f :=
  (((fineShift T T' hg hc).rightTag (Fin 2)).leftTag (Fin 2)).fold_shift
    (((coarseShift T').rightTag (Fin 2)).leftTag (Fin 2)) (fun e f => O.isoM (.inl e) f)
    (fun z e f => h.isoM_shift z e.1 e.2.1 e.2.2 f) z e f

theorem isoN_fold_shift (T : Periods G) (T' : Periods G') {g : StepGrid}
    {O : StepOps Lattice Lattice} (h : O.IsCovariant g) (z : Lattice)
    (e : RowOf G' ⊕ G') (f : RowOf G') :
    (O.fold T T').isoN ((Equiv.sumCongr (rowShift (T'.proj z))
      (Equiv.addRight (T'.proj z))) e) (rowShift (T'.proj z) f) = (O.fold T T').isoN e f :=
  ((((coarseShift T').rightTag (Fin 2)).leftTag (Fin 2)).sum (coarseShift T')).fold_shift
    (((coarseShift T').rightTag (Fin 2)).leftTag (Fin 2)) O.isoN
    (fun z e f => by cases e with
      | inl e => exact h.isoN_shift z e f
      | inr Y => exact h.isoN_shift' z Y f) z e f

end SigmaModel.StepSymmetry
