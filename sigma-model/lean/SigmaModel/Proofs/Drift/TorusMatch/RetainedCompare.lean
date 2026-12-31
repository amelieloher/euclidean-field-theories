module

public import SigmaModel.Proofs.Drift.TorusMatch.WindowEval
public import SigmaModel.Proofs.Drift.TorusMatch.CutSample
public import SigmaModel.Proofs.Drift.TorusMatch.WindowGeometry
import all SigmaModel.Proofs.Drift.TorusMatch.PeriodicFields
import all SigmaModel.Proofs.Drift.TorusMatch.WindowGeometry

/-!
# Comparing the retained deterministic evaluations, L2231–L2240

Clip the quotient field to the projected window and pull it back.
The exact folded numerator gives its evaluation on the plane.
Removing the extra lifts outside the plane window costs an
exponentially small coefficient tail.
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical ObsTorus ObsTorus.PeriodQuotient
open FormalBoundsEstimates StepEvaluation

/-- The Gram loss from retaining only the plane leg window bounds the
difference of the two retained sample polynomials. -/
theorem window_term_compare {Γ X Y : Type} [AddGroup Γ]
    [AddCommGroup X] [AddCommGroup Y]
    {I : FormalInput Lattice Lattice} {J : FormalInput X Y}
    {P : PeriodQuotient Γ Lattice X} {Q : PeriodQuotient Γ Lattice Y}
    (hP : P.proj = J.fine.proj) (hQ : Q.proj = J.coarse.proj)
    (W : Finset (Leg Lattice Lattice)) (hp : Leg.pole ∈ W)
    (z : Lattice) (j : ℕ) {d D : ℕ} {q R N M : ℝ}
    (hq : 0 ≤ q) (hM : 1 ≤ M)
    (hN : (I.term j z).NormLe (anchorWeight I.grid I.fine I.coarse q z) N)
    (hD : LetterDegree D (I.term j z))
    (hw : ∀ a ∉ W, R ≤ legDistance I z a)
    (hEq : ∀ φ : Leg X Y → Amb d, inner ℝ (φ Leg.pole) (φ Leg.pole) = 1 →
      (∀ y, inner ℝ (φ Leg.pole) (φ (Leg.out y)) = 0) →
      (J.term j (Q.proj z)).eval φ = (I.term j z).eval (pullLegs P Q φ))
    (φ : Leg X Y → Amb d) (he : inner ℝ (φ Leg.pole) (φ Leg.pole) = 1)
    (ht : ∀ y, inner ℝ (φ Leg.pole) (φ (Leg.out y)) = 0)
    (hφ : ∀ a, ‖φ a‖ ≤ M) :
    |((J.term j (Q.proj z)).inWindow (W.image (projectLeg J.fine J.coarse))).eval φ -
        ((I.term j z).inWindow W).eval (pullLegs P Q φ)| ≤
      Real.exp (-(q/2)*R) * N * M^(2*D) := by
  let W' := W.image (projectLeg J.fine J.coarse)
  let ψ : Leg X Y → Amb d := fun a => if a ∈ W' then φ a else 0
  have hp' : Leg.pole ∈ W' := Finset.mem_image.mpr ⟨.pole,hp,rfl⟩
  have he' : inner ℝ (ψ Leg.pole) (ψ Leg.pole) = 1 := by
    simpa [ψ,hp'] using he
  have ht' (y : Y) : inner ℝ (ψ Leg.pole) (ψ (Leg.out y)) = 0 := by
    by_cases hy : Leg.out y ∈ W' <;> simp [ψ,hp',hy,ht]
  have hψ' (a : Leg X Y) : ‖ψ a‖ ≤ M := by
    unfold ψ
    split_ifs
    · exact hφ a
    · rw [norm_zero]
      exact zero_le_one.trans hM
  have hψ (a : Leg Lattice Lattice) : ‖pullLegs P Q ψ a‖ ≤ M := by
    cases a with
    | pole => exact hψ' .pole
    | out y => exact hψ' (.out (Q.proj y))
    | noise x => exact hψ' (.noise (P.proj x))
  have hmap (a : Leg Lattice Lattice) :
      pullLegs P Q ψ a = ψ (projectLeg J.fine J.coarse a) := by
    cases a <;> simp [pullLegs, projectLeg,hP,hQ]
  have hmap' (a : Leg Lattice Lattice) :
      pullLegs P Q φ a = φ (projectLeg J.fine J.coarse a) := by
    cases a <;> simp [pullLegs, projectLeg,hP,hQ]
  have hc : ∀ a ∈ W, pullLegs P Q ψ a = pullLegs P Q φ a := by
    intro a ha
    rw [hmap, hmap']
    exact ite_eq_left (Finset.mem_image.mpr ⟨a,ha,rfl⟩)
  change |((J.term j (Q.proj z)).inWindow W').eval φ -
    ((I.term j z).inWindow W).eval (pullLegs P Q φ)| ≤ _
  rw [window_eval]
  change |(J.term j (Q.proj z)).eval ψ -
    ((I.term j z).inWindow W).eval (pullLegs P Q φ)| ≤ _
  rw [hEq ψ he' ht', ← window_eval_congr _ _ _ _ hc]
  exact window_eval_error I z hq hM hN hD W hw (pullLegs P Q ψ) hψ

end SigmaModel.DriftTorusMatch
