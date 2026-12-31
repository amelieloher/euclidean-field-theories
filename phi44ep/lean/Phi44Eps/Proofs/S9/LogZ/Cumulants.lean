module

public import Phi44Eps.Statements.S9.Forms
import Phi44Eps.Proofs.Foundations.LogLaplace.Reindex
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Families of directions, and joint cumulants with one or two more entries

Paper `paper/phi44eps.tex`, lines 201, 2799 and 3171. The forms of `log Z_R` are cumulants of families indexed by `Fin l`, and a new direction is the last one (`Fin.snoc`). The general facts on cumulants add
an index `none` to an arbitrary index type. The lemmas of this file translate.

* `logZDeriv_snoc`, `logZDeriv_subfamilySnoc`: one more entry.
* `fieldPairing_eq_linearSum`, `isLocal_fieldPairing`: directions with finite support.
-/

public section

open Finset MeasureTheory

namespace Phi44Eps.Proofs.LogZ

/-- One more direction, as an index `none`. -/
theorem logZDeriv_snoc {X : Type*} (μ : Measure (X → ℝ)) {l : ℕ} (q : Fin l → X → ℝ) (r : X → ℝ) :
    logZDeriv μ (Fin.snoc (α := fun _ => X → ℝ) q r) = jointCumulant μ fun o : Option (Fin l) => o.elim (fieldPairing r) fun i => fieldPairing (q i) := by
  rw [logZDeriv, ← LogLaplace.jointCumulant_equiv μ (finSuccEquivLast (n := l)).symm]
  congr 1
  funext o φ
  rcases o with _ | i
  · simp
  · simp

/-- The directions `q_i`, `i ∈ I`, and one more, as an index `none`. -/
theorem logZDeriv_subfamilySnoc (μ : Measure Field) {l : ℕ} (q : Fin l → Field) (I : Finset (Fin l)) (r : Field) :
    logZDeriv μ (subfamilySnoc q I r) = jointCumulant μ fun o : Option I => o.elim (fieldPairing r) fun i => fieldPairing (q i) := by
  rw [subfamilySnoc, logZDeriv_snoc, ← LogLaplace.jointCumulant_equiv μ (Equiv.optionCongr (I.orderIsoOfFin rfl).toEquiv)]
  congr 1
  funext o φ
  rcases o with _ | i
  · rfl
  · rfl

theorem fieldPairing_eq_linearSum {X : Type*} {s : Finset X} {k : X → ℝ} (hk : ∀ x, x ∉ s → k x = 0) (φ : X → ℝ) : fieldPairing k φ = linearSum s k φ :=
  tsum_eq_sum fun x hx => by rw [hk x hx, zero_mul]

theorem fieldPairing_single {X : Type*} [DecidableEq X] (x : X) (φ : X → ℝ) : fieldPairing (Pi.single x 1) φ = φ x := by
  rw [fieldPairing_eq_linearSum (s := {x}) fun y hy => Pi.single_eq_of_ne (by simpa using hy) _]
  simp [linearSum]

theorem fieldPairing_eq_support {q : Field} (hq : q.support.Finite) : fieldPairing q = linearSum hq.toFinset q :=
  funext fun φ => fieldPairing_eq_linearSum (fun x hx => by simpa using hx) φ

end Phi44Eps.Proofs.LogZ
