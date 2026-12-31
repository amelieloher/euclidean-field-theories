module

public import SigmaModel.Proofs.Step.LowExpansion.FieldTerms

/-! Taylor realization of each old polynomial template, including compensation (L1917, L2038). -/

@[expose] public section

namespace SigmaModel.LowExpansionAux

namespace TaylorRealization

variable {X X' : Type} {n r : ℕ} {φ : Leg X X' → Amb n}

/-- Finite products preserve the scalar Taylor realization. -/
theorem prod {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ) (F : ι → Formal X X')
    (h : ∀ i ∈ S, TaylorRealization φ r (f i) (F i)) :
    TaylorRealization φ r (∏ i ∈ S, f i) (∏ i ∈ S, F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (one (φ := φ) (r := r))
  | insert i S hi ih =>
    simpa only [Finset.prod_insert hi] using
      (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end TaylorRealization

namespace FormalInput

variable {X X' : Type} [AddCommGroup X] [AddCommGroup X'] {n : ℕ}
  (I : SigmaModel.FormalInput X X') (φ : Leg X X' → Amb n)

noncomputable def pathRelative (o : X) (r : Site 0 0) (t : ℝ) : Amb n :=
  SigmaModel.tang (pathFineSpin I φ o t)
    (pathFineSpin I φ (o + I.fine.proj (toLattice r)) t)

noncomputable def pathSquare (o : X) (t : ℝ) : ℝ :=
  (1 / 4 : ℝ) • ∑ i : Fin 2,
    (inner ℝ (pathRelative I φ o (step 0 0 i) t) (pathRelative I φ o (step 0 0 i) t) +
      inner ℝ (pathRelative I φ o (-step 0 0 i) t) (pathRelative I φ o (-step 0 0 i) t))

noncomputable def pathPoly (o : X) {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) (t : ℝ) : ℝ :=
  ((I.sym.card : ℝ)⁻¹) • (∑ γ ∈ I.sym, ∏ i,
    inner ℝ (pathRelative I φ o (sqMap γ (r i).1) t)
      (pathRelative I φ o (sqMap γ (r i).2) t)) -
    if h = 1 then (∑ i, dispInner (r i).1 (r i).2) • pathSquare I φ o t else 0

variable (hS : FiniteFieldStencils I) (hM : FieldMass I)
  (he : inner ℝ (φ Leg.pole) (φ Leg.pole) = 1)
  (ht : ∀ y, inner ℝ (φ Leg.pole) (φ (Leg.out y)) = 0)

include hS hM he ht in
theorem relative_taylor (o : X) (r : Site 0 0) :
    VectorRealization φ 7 (pathRelative I φ o r) (I.relative o r) :=
  (fineSpin_taylor I φ hS hM he ht o).tang
    (fineSpin_taylor I φ hS hM he ht (o + I.fine.proj (toLattice r))) he ht

include hS hM he ht in
theorem square_taylor (o : X) :
    TaylorRealization φ 7 (pathSquare I φ o) (I.square o) := by
  have hp (i : Fin 2) := relative_taylor I φ hS hM he ht o (step 0 0 i)
  have hm (i : Fin 2) := relative_taylor I φ hS hM he ht o (-step 0 0 i)
  have hsum := TaylorRealization.sum Finset.univ _ _
    (fun i _ => ((hp i).dot (hp i) he ht).add ((hm i).dot (hm i) he ht))
  have h := hsum.smul (1 / 4)
  convert h using 1
  · funext t
    simp only [pathSquare, Finset.sum_apply, Pi.add_apply]
  · rfl

include hS hM he ht in
theorem poly_taylor (o : X) {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) :
    TaylorRealization φ 7 (pathPoly I φ o r) (I.polyAt o r) := by
  classical
  have hprod (γ : Bool × Bool × Bool) :=
    TaylorRealization.prod Finset.univ _ _ (fun i _ =>
      (relative_taylor I φ hS hM he ht o (sqMap γ (r i).1)).dot
        (relative_taylor I φ hS hM he ht o (sqMap γ (r i).2)) he ht)
  have hsum := (TaylorRealization.sum I.sym _ _ (fun γ _ => hprod γ)).smul
    ((I.sym.card : ℝ)⁻¹)
  have hcomp : TaylorRealization φ 7
      (fun t => if h = 1 then (∑ i, dispInner (r i).1 (r i).2) • pathSquare I φ o t else 0)
      (if h = 1 then (∑ i, dispInner (r i).1 (r i).2) • I.square o else 0) := by
    by_cases hh : h = 1
    · simpa only [hh, ite_true] using
        (square_taylor I φ hS hM he ht o).smul (∑ i, dispInner (r i).1 (r i).2)
    · rw [ite_eq_right hh]
      have he : (fun t : ℝ => if h = 1 then (∑ i, dispInner (r i).1 (r i).2) •
          pathSquare I φ o t else 0) = 0 := by funext t; simp [hh]
      rw [he]
      exact TaylorRealization.zero
  have h := hsum.sub hcomp
  convert h using 1
  · funext t
    simp only [pathPoly, Finset.sum_apply, Finset.prod_apply, Pi.sub_apply]
  · rfl

end FormalInput

end SigmaModel.LowExpansionAux

