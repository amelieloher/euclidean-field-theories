module

public import SigmaModel.Defs.Mob.Waves

/-!
# Conditional residuals and exterior bounds

p.mob.residual (L5353–L5379), e.mob.matrix (L5373–L5377).
Finite radii reuse `FormCalc.boxPair`. The infinite-radius residual is the
projection orthogonal to the range of the two-form adjoint.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

noncomputable section

/-- A finite radius `some h` or the limiting radius `none`. The second component is
the penalized two-form at a finite radius, and zero at the limiting radius. -/
def mobResidualPair {R n : ℕ} (β : ℝ) (Q : Finset (Site R R))
    (η : Config (Site R R) n) (A : Matrix (Fin n) (Fin n) ℝ) (h : Option ℝ) :
    WithLp 2 (FormCalc.FormSp ℝ (condLaw β Q η) 1 × FormCalc.FormSp ℝ (condLaw β Q η) 2) :=
  let U := FormCalc.rotArr (fun _ => (1 : ℝ)) (fun _ => A)
  match h with
  | some r => FormCalc.boxPair β r Q U η
  | none =>
    let G := FormCalc.extGraph ℝ (condLaw β Q η) (fun _ => 1) 1
    let E := (Gᗮ.map (WithLp.fstL 2 ℝ _ _).toLinearMap)ᗮ
    letI : CompleteSpace E := (Submodule.isClosed_orthogonal _).completeSpace_coe
    letI : E.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace E
    WithLp.toLp 2 ((E.orthogonalProjectionOnto (FormCalc.boxCls β Q U η) :
      FormCalc.FormSp ℝ (condLaw β Q η) 1), 0)

/-- The ambient direction read using the subtype of the actual square. -/
def mobBoxDirection {R n L : ℕ} [NeZero L] (ρ : ℝ → ℝ) (c : ℝ) (B : ℕ → ℝ)
    (j : ℕ) (a : Site R R) (q : square a (L ^ j) → Amb n) : Amb n :=
  mobDirection (L := L) ρ c B j fun x =>
    if h : mobSite a x ∈ square a (L ^ j) then q ⟨mobSite a x, h⟩ else 0

/-- The gradient `t_j |Q| D_Q((Ae') · y_Q)` in the conditional law. -/
def mobResidualTrial {R n L : ℕ} [NeZero L] (ρ : ℝ → ℝ) (c : ℝ) (B : ℕ → ℝ)
    (β : ℝ) (j : ℕ) (a : Site R R) (η : Config (Site R R) n)
    (A : Matrix (Fin n) (Fin n) ℝ) : FormCalc.FormSp ℝ (condLaw β (square a (L ^ j)) η) 1 :=
  let Q := square a (L ^ j)
  let v := Matrix.toEuclideanLin A (mobRightDir a (L ^ j) η)
  let F := fun q : Q → Amb n => inner ℝ v (mobBoxDirection (L := L) ρ c B j a q)
  (B j / β * (Q.card : ℝ)) • FormCalc.cls (condLaw β Q η)
    (fun q I => fderiv ℝ F (ambient q) (FormCalc.frame q (I 0)))

/-- An exterior measurable majorant, with a finite moment bound under the microscopic law.
The pointwise envelope holds almost surely on that law and can be used for exterior-dependent
choices of all variables quantified in its predicate. -/
def MobExteriorBound {R n : ℕ} [NeZero R] (β : ℝ) (Q : Finset (Site R R))
    (p bound : ℝ) (P : Config (Site R R) n → ℝ → Prop) : Prop :=
  ∃ E : Config (Site R R) n → ℝ, Measurable E ∧
    (∀ η η', Set.EqOn η η' (Q : Set (Site R R))ᶜ → E η = E η') ∧
    eLpNorm E (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal bound ∧
    ∀ᵐ η ∂torusLaw β R R n, 0 ≤ E η ∧ P η (E η)

end

end SigmaModel
