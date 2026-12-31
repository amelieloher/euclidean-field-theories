module

public import Phi44.Defs.S12.Setup

/-!
# Backward conditioning through an intermediate observation

The reverse conditional expectations in Step 1, lines 5252–5256,
compose by the defining recursion of the observation chain.
-/

open MeasureTheory

namespace Phi44.Proofs.TwoGrad

private theorem condExpUp_succ_cast (C : ObservationChain)
    {e d n : ℕ} (he : e + d = n) (hn : n ≤ C.M)
    (F : TorusField (C.extSide e) → ℂ) (φ : TorusField (C.extSide (n + 1))) :
    C.condExpUp e (d + 1) (by omega) F
        (castField (congrArg C.extSide (congrArg (· + 1) he.symm)) φ) =
      ∫ ψ, C.condExpUp e d (by omega) F (castField (congrArg C.extSide he.symm) ψ)
        ∂C.stepLaw n hn φ := by
  subst n
  rw [ObservationChain.condExpUp]
  rfl

/-- Composition of reverse expectations in their recursive kernel representation. -/
public theorem condExpUp_split (C : ObservationChain) (e d q : ℕ)
    (h : e + d + q ≤ C.M + 1) (F : TorusField (C.extSide e) → ℂ)
    (φ : TorusField (C.extSide (e + d + q))) :
    C.condExpUp e (d + q) (by omega) F
        (castField (congrArg C.extSide (Nat.add_assoc e d q)) φ) =
      C.condExpUp (e + d) q h (C.condExpUp e d (by omega) F) φ := by
  induction q with
  | zero => rfl
  | succ q ih =>
    calc
      _ = ∫ ψ, C.condExpUp e (d + q) (by omega) F
          (castField (congrArg C.extSide (Nat.add_assoc e d q)) ψ)
            ∂C.stepLaw (e + d + q) (by omega) φ :=
        condExpUp_succ_cast C (Nat.add_assoc e d q).symm (by omega) F φ
      _ = ∫ ψ, C.condExpUp (e + d) q (by omega) (C.condExpUp e d (by omega) F) ψ
            ∂C.stepLaw (e + d + q) (by omega) φ :=
        integral_congr_ae (Filter.Eventually.of_forall (ih (by omega)))
      _ = _ := congrFun (ObservationChain.condExpUp.eq_def C (e + d) (q + 1) h
        (C.condExpUp e d (by omega) F)).symm φ

private theorem castField_trans {n m k : ℕ} (h : n = m) (h' : m = k) (x : TorusField n) :
    castField h' (castField h x) = castField (h.trans h') x := by
  cases h
  cases h'
  rfl

private theorem condExpUp_transport_start (C : ObservationChain) {e e' : ℕ}
    (h : e = e') (d : ℕ) (hd : e' + d ≤ C.M + 1)
    (F : TorusField (C.extSide e) → ℂ) (φ : TorusField (C.extSide (e' + d))) :
    C.condExpUp e' d hd (fun ψ => F (castField (congrArg C.extSide h.symm) ψ)) φ =
      C.condExpUp e d (by omega) F
        (castField (congrArg C.extSide (congrArg (· + d) h.symm)) φ) := by
  subst e'
  rfl

/-- The first conditional expectation in (e.difference) can be taken
from the spins to level (i) and then to level (i+d+1). -/
public theorem spinsTo_split (C : ObservationChain) (i d : ℕ)
    (h : i + 1 + d ≤ C.M) (F : TorusField (C.side 0) → ℂ) :
    C.spinsTo (i + 1 + d) h F =
      C.condExpUp (i + 1) (d + 1) (by omega) (C.spinsTo i (by omega) F) := by
  funext φ
  unfold ObservationChain.spinsTo
  have ht := condExpUp_transport_start C (Nat.zero_add (i + 1)) (d + 1) (by omega)
    (C.condExpUp 0 (i + 1) (by omega) F) φ
  rw [show (fun ψ => C.condExpUp 0 (i + 1) _ F
      (castField (C.extSide_spins i).symm ψ)) =
      (fun ψ => C.condExpUp 0 (i + 1) _ F
        (castField (congrArg C.extSide (Nat.zero_add (i + 1)).symm) ψ)) from rfl, ht]
  have hs := condExpUp_split C 0 (i + 1) (d + 1) (by omega) F
    (castField (congrArg C.extSide (congrArg (· + (d + 1)) (Nat.zero_add (i + 1)).symm)) φ)
  exact (congrArg (C.condExpUp 0 (i + 1 + (d + 1)) (by omega) F)
    (castField_trans
      (congrArg C.extSide (congrArg (· + (d + 1)) (Nat.zero_add (i + 1)).symm))
      (congrArg C.extSide (Nat.add_assoc 0 (i + 1) (d + 1))) φ).symm).trans hs

end Phi44.Proofs.TwoGrad
