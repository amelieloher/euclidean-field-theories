module

public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S1314.TwoGrad.ConditionalSquared
import Phi44.Proofs.S1314.TwoGrad.BackwardNorm

/-!
# The backward tower on the native spin observation types

The extended spin level is zero. This lemma transports the
Markov composition to the native types of the earlier and
later level observations in Step 2.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.TwoGrad

private theorem cast_field_trans {L L' L'' : ℕ} (h : L = L') (h' : L' = L'') (φ : TorusField L) :
    castField h' (castField h φ) = castField (h.trans h') φ := by
  subst L' L''
  rfl

private theorem condSqUp_cast_start (C : ObservationChain) {e e' : ℕ} (h : e = e') (q : ℕ)
    (hq : e' + q ≤ C.M + 1) (F : TorusField (C.extSide e) → ℝ≥0∞)
    (φ : TorusField (C.extSide (e' + q))) :
    C.condSqUp e' q hq (fun ψ => F (castField (congrArg C.extSide h.symm) ψ)) φ =
      C.condSqUp e q (by omega) F (castField (congrArg C.extSide (congrArg (· + q) h.symm)) φ) := by
  subst e'
  rfl

/-- Continuation of the reverse lower integral from the spins,
through level (i), to level (i+1+d). -/
public theorem spin_condSqUp_split (C : ObservationChain) (i d : ℕ)
    (hj : i + 1 + d ≤ C.M) (F : TorusField (C.side 0) → ℝ≥0∞)
    (φ : TorusField (C.side (i + 1 + d))) :
    C.condSqUp (i + 1) (d + 1) (by omega)
        (fun ψ => C.condSqUp 0 (i + 1) (by omega) F (castField (C.extSide_spins i).symm ψ)) φ =
      C.condSqUp 0 (i + 1 + d + 1) (by omega) F (castField (C.extSide_spins (i + 1 + d)).symm φ) := by
  let e := Nat.zero_add (i + 1)
  have he := condSqUp_cast_start C e (d + 1) (by omega) (C.condSqUp 0 (i + 1) (by omega) F) φ
  have hs := condSqUp_split C 0 (i + 1) (d + 1) (by omega) F
    (castField (congrArg C.extSide (congrArg (· + (d + 1)) e.symm)) φ)
  refine he.trans (hs.symm.trans ?_)
  let h₁ := congrArg C.extSide (congrArg (· + (d + 1)) e.symm)
  let h₂ := congrArg C.extSide (Nat.add_assoc 0 (i + 1) (d + 1))
  have hφ : castField h₂ (castField h₁ φ) = castField (C.extSide_spins (i + 1 + d)).symm φ :=
    cast_field_trans h₁ h₂ φ
  exact congrArg (C.condSqUp 0 (i + 1 + (d + 1)) (by omega) F) hφ

/-- Almost-everywhere measurability survives transport of the
observation index. -/
public theorem cast_observation_aemeasurable (C : ObservationChain) {e e' : ℕ} (h : e = e')
    (F : TorusField (C.extSide e) → ℝ≥0∞) (hF : AEMeasurable F (C.extLaw e)) :
    AEMeasurable (fun ψ => F (castField (congrArg C.extSide h.symm) ψ)) (C.extLaw e') := by
  subst e'
  exact hF

end Phi44.Proofs.TwoGrad
