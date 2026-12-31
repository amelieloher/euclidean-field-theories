module

public import Phi44.Statements.S12.ChainRule

/-!
# The gradients of the conditioned increment, row by row

The iterated chain rule gives the arrays of Step 3 (paper line 4252).
-/

open Filter MeasureTheory
open scoped Topology

namespace Phi44.Proofs.Average

private theorem linkUp_row (C : ObservationChain) (J : C.LinkFamily)
    {κ : Type} (e d : ℕ) (h : e + d ≤ C.M + 1)
    (U : TorusField (C.extSide e) → κ → TorusSite (C.extSide e) → ℂ) (x : κ) :
    ∀ q y, C.linkUp J e d h (fun p (_ : Unit) u => U p x u) q () y =
      C.linkUp J e d h U q x y := by
  induction d with
  | zero => intro q y; rfl
  | succ d ih =>
    intro q y
    rw [ObservationChain.linkUp, ObservationChain.linkUp]
    unfold ObservationChain.linkStepExt
    simp_rw [ih (by omega)]

private theorem transport_row (C : ObservationChain) {l n : ℕ} (h : l = n)
    (F : TorusField (C.extSide l) → ℂ)
    (U : TorusField (C.extSide l) → TorusSite (C.extSide l) → ℂ)
    (hF : IsWeakGrad (C.extLaw l) F U) (hU : ∀ φ y, classicalGrad F φ y = U φ y) :
    IsWeakGrad (C.extLaw n) (fun φ => F (castField (congrArg C.extSide h.symm) φ))
      (fun φ y => U (castField (congrArg C.extSide h.symm) φ) (castSite (congrArg C.extSide h.symm) y)) ∧
    ∀ φ y, classicalGrad (fun ψ => F (castField (congrArg C.extSide h.symm) ψ)) φ y =
      U (castField (congrArg C.extSide h.symm) φ) (castSite (congrArg C.extSide h.symm) y) := by
  subst n
  exact ⟨hF, hU⟩

/-- Applying the chain rule to a row of the increment identifies
the derivative with the corresponding row of the transferred Hessian. -/
public theorem conditioned_row_gradient (C : ObservationChain) (J : C.LinkFamily)
    (n : ℕ) (hn : n ≤ C.M) {κ : Type} (x : κ)
    (v : TorusField (C.extSide 0) → κ → ℂ)
    (U : TorusField (C.extSide 0) → κ → TorusSite (C.extSide 0) → ℂ)
    (h : 0 + (n + 1) ≤ C.M + 1)
    (hw : IsWeakGrad (C.extLaw (0 + (n + 1))) (C.condExpUp 0 (n + 1) h (fun p => v p x))
      (fun p y => C.linkUp J 0 (n + 1) h (fun q (_ : Unit) u => U q x u) p () y))
    (hclass : ∀ φ y, classicalGrad (C.condExpUp 0 (n + 1) h (fun p => v p x)) φ y =
      C.linkUp J 0 (n + 1) h (fun q (_ : Unit) u => U q x u) φ () y) :
    let a := fun (φ : TorusField (C.side n)) (y : TorusSite (C.side n)) =>
      C.linkUp J 0 (n + 1) h U (castField (C.extSide_spins n).symm φ) x (castSite (C.extSide_spins n).symm y)
    IsWeakGrad (C.extLaw (n + 1)) (fun φ => C.spinsToField n hn v φ x) a ∧
    ∀ φ y, classicalGrad (fun ψ => C.spinsToField n hn v ψ x) φ y = a φ y := by
  let F := C.condExpUp 0 (n + 1) h (fun p => v p x)
  let V := fun φ y => C.linkUp J 0 (n + 1) h U φ x y
  have hh (φ : TorusField (C.extSide (0 + (n + 1)))) (y : TorusSite (C.extSide (0 + (n + 1)))) :
      C.linkUp J 0 (n + 1) h (fun p (_ : Unit) u => U p x u) φ () y = V φ y :=
    linkUp_row C J 0 (n + 1) h U x φ y
  have he := funext (fun φ => funext (hh φ))
  have hw' : IsWeakGrad (C.extLaw (0 + (n + 1))) F V := he ▸ hw
  have hc' (φ : TorusField (C.extSide (0 + (n + 1)))) (y : TorusSite (C.extSide (0 + (n + 1)))) :
      classicalGrad F φ y = V φ y := (hclass φ y).trans (hh φ y)
  exact transport_row C (Nat.zero_add (n + 1)) F V hw' hc'

end Phi44.Proofs.Average
