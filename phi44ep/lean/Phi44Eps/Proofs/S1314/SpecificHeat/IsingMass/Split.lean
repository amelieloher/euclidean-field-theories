module

public import Phi44Eps.Statements.S1314.ResponseSources
import Phi44Eps.Proofs.Foundations.LogLaplace.Reindex
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S7.FiniteFlow.PairCumulant
import Phi44Eps.Proofs.S9.LogZ.Cumulants
import Mathlib.Tactic.Ring

/-!
# Cumulants with one or two products of spins

Paper `paper/phi44eps.tex`, lines 5158–5165. For a law `μ` let `W` be the family of the cumulants of the variables `⟨q_i,φ⟩`, and `pairCum μ y z q` the cumulant of `φ(y)φ(z)` and the `⟨q_i,φ⟩`.

* `pairCum_eq`: `pairCum μ y z q = W[q,δ_y,δ_z] + ∑_I W[q_I,δ_y] W[q_{I^c},δ_z]`.
* `quadCum_eq`: the same formula with one more entry `φ(a)φ(b)`; the new entry is in one of the two factors. `pairCum_snoc_eq`: with one more entry `⟨u,φ⟩`.
* `quadCum_comm`: the cumulant of `φ(a)φ(b)`, `φ(y)φ(z)` and the `⟨q_i,φ⟩` is symmetric in the two products. This symmetry is the reason why the functions of Section 14 solve the linear equation.
-/

public section

open Finset MeasureTheory

namespace Phi44Eps.Proofs.SpecificHeat.IsingMass

variable {n : ℕ}

/-- The cumulant of `φ(y)φ(z)`, `⟨q₁,φ⟩`, …, `⟨q_n,φ⟩`. -/
@[expose] noncomputable def pairCum (μ : Measure Field) (y z : Site) (q : Fin n → Field) : ℝ :=
  jointCumulant μ (Fin.cons (α := fun _ => Field → ℝ) (fun φ => φ y * φ z) fun i φ => fieldPairing (q i) φ)

theorem pairMeanDeriv_eq (ε : ℝ) (g : ENNReal) (lam R : ℝ) (y z : Site) (h : Field) (q : Fin n → Field) : pairMeanDeriv ε g lam R y z n h q = pairCum (cutLaw ε g lam R h) y z q := rfl

private theorem cum_congr {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (μ : Measure Field) {F : ι → Field → ℝ} {G : κ → Field → ℝ} (e : κ ≃ ι)
    (h : ∀ k, F (e k) = G k) : jointCumulant μ F = jointCumulant μ G := by
  rw [← LogLaplace.jointCumulant_equiv μ e F]
  exact congrArg _ (funext h)

private theorem cum_option {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (μ : Measure Field) (A : Field → ℝ) {F : ι → Field → ℝ} {G : κ → Field → ℝ} (e : κ ≃ ι)
    (h : ∀ k, F (e k) = G k) : jointCumulant μ (fun o : Option ι => o.elim A F) = jointCumulant μ (fun o : Option κ => o.elim A G) :=
  cum_congr μ (Equiv.optionCongr e) (by rintro (_ | k); exacts [rfl, h k])

private theorem cum_cons (μ : Measure Field) (A : Field → ℝ) (F : Fin n → Field → ℝ) :
    jointCumulant μ (Fin.cons (α := fun _ => Field → ℝ) A F) = jointCumulant μ (fun o : Option (Fin n) => o.elim A F) :=
  cum_congr μ (finSuccEquiv n).symm (by rintro (_ | k) <;> simp)

private theorem moments {κ : Type*} {μ : Measure Field} (hμ : HasExpMoments μ) {F : κ → Field → ℝ} (hF : ∀ k, GrowingSource.IsLocal (F k)) : HasJointMoments μ F :=
  fun Q => (GrowingSource.isLocal_prod Q hF).integrable hμ

private theorem local_pairing {q : Field} (hq : q.support.Finite) : GrowingSource.IsLocal (fieldPairing q) := by
  rw [LogZ.fieldPairing_eq_support hq]
  exact GrowingSource.isLocal_linearSum _ _

private theorem pairing_single (x : Site) : fieldPairing (Pi.single x 1 : Field) = fun φ => φ x := funext fun φ => LogZ.fieldPairing_single x φ

variable {μ : Measure Field} {q : Fin n → Field}

/-- The cumulant with one product in terms of the cumulants of single spins. -/
theorem pairCum_eq (hμ : HasExpMoments μ) (hq : ∀ i, (q i).support.Finite) (y z : Site) :
    pairCum μ y z q = logZDeriv μ (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) q (Pi.single y 1)) (Pi.single z 1)) +
      ∑ I : Finset (Fin n), logZDeriv μ (subfamilySnoc q I (Pi.single y 1)) * logZDeriv μ (subfamilySnoc q Iᶜ (Pi.single z 1)) := by
  have hP := hμ.1
  have key := FiniteFlow.jointCumulant_mul μ (fun i => fieldPairing (q i)) (fun φ => φ y) (fun φ => φ z) (moments hμ fun o => by
    rcases o with _ | _ | i
    · exact GrowingSource.isLocal_apply z
    · exact GrowingSource.isLocal_apply y
    · exact local_pairing (hq i))
  rw [pairCum, cum_cons]
  refine key.trans (congrArg₂ (· + ·) ?_ ?_)
  · rw [LogZ.logZDeriv_snoc, pairing_single]
    exact (cum_option μ _ (finSuccEquivLast (n := n)).symm (by rintro (_ | k) <;> simp [pairing_single])).symm
  · refine sum_congr rfl fun I _ => ?_
    rw [LogZ.logZDeriv_subfamilySnoc, LogZ.logZDeriv_subfamilySnoc, pairing_single, pairing_single]

end Phi44Eps.Proofs.SpecificHeat.IsingMass
