module

public import SigmaModel.Proofs.Spin.Contraction.OutputChart
public import SigmaModel.Proofs.Spin.Contraction.WindowRows

/-!
# The lifted output field of the auxiliary chart

L3293 and L3439. At the central block the pulled output spin is the
specified centre of the lifted window. Its coordinate and velocity
weights are exactly those in the centred-row estimates.
-/

public section

namespace SigmaModel.SpinContraction

open Bg
open scoped Matrix

/-- The centered lift of the auxiliary output at zero is zero. -/
theorem aux_lift_zero (L r : ℕ) [NeZero L] : ((spinAux L r).per 1).lift 0 = 0 := by
  simp [spinAux, Periods.square]

/-- The readout of a lifted output window, with its membership proof. -/
@[expose] noncomputable def liftedOutputLabel {L r : ℕ} [NeZero L] (O : Lattice)
    {S' : Finset Lattice}
    (hS : ∀ y : (spinAux L r).Grp 1, O + ((spinAux L r).per 1).lift y ∈ S') :
    (spinAux L r).Grp 1 → S' :=
  fun y => ⟨O + ((spinAux L r).per 1).lift y, hS y⟩

theorem liftedOutputLabel_zero {L r : ℕ} [NeZero L] (O : Lattice) {S' : Finset Lattice}
    (Y : S') (hY : Y.1 = O)
    (hS : ∀ y : (spinAux L r).Grp 1, O + ((spinAux L r).per 1).lift y ∈ S') :
    liftedOutputLabel O hS 0 = Y := by
  apply Subtype.ext
  change O + ((spinAux L r).per 1).lift 0 = Y.1
  rw [aux_lift_zero, add_zero, hY]

/-- When the output labels fit, the predictor reads the actual lifted output. -/
theorem predictOn_eq_lifted {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    (g : StepGrid) (o : Lattice) {S S' : Finset Lattice} (Y : S')
    (hS : ∀ y : (spinAux L r).Grp 1, g.index o + ((spinAux L r).per 1).lift y ∈ S')
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (S → Amb n) → E) (V : Config S' n) :
    D.predictOn g o Y f V = D.predict g
      (fun q => f (fun x => q (inputLabel g o x.1))) (V ∘ liftedOutputLabel (g.index o) hS) := by
  unfold SpinAuxiliary.predictOn
  dsimp only [inputLabel]
  congr 1
  funext y
  change (if h : g.index o + ((spinAux L r).per 1).lift y ∈ S'
    then V ⟨_, h⟩ else V Y) = V (liftedOutputLabel (g.index o) hS y)
  rw [dite_eq_left (hS y)]
  rfl

/-- The lifted chart coordinates obey the size and velocity weights on the output window. -/
theorem liftedOutput_weights {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    (O : Lattice) {S' : Finset Lattice} (Y : S') (hY : Y.1 = O)
    (hS : ∀ y : (spinAux L r).Grp 1, O + ((spinAux L r).per 1).lift y ∈ S')
    (V : Config S' n) (b J : ℝ) (hb : 0 < spinNoise b) (hJ : 0 < J)
    (hg : 0 < spinNoise D.b) (u : S' → Amb n) (hu : SpinVelocity Y b V u) :
    let X := spinAux L r
    let p := liftedOutputLabel O hS
    let v := V ∘ p
    let h := fun y => (spinNoise D.b)⁻¹ • spinProj (V Y : Amb n) (u (p y))
    (∀ y, ‖D.coords v y‖ ≤ J * ((spinSize Y b J V).toReal - 1) *
        (spinNoise b / spinNoise D.b) * euclNorm ((X.per 1).lift y) ^ 2) ∧
      ∀ y, ‖h y‖ ≤ (spinNoise b / spinNoise D.b) * euclNorm ((X.per 1).lift y) ^ 2 := by
  intro X p v h
  have he : v 0 = V Y := congrArg V (liftedOutputLabel_zero O Y hY hS)
  have hdist (y : X.Grp 1) : euclNorm ((p y).1 - Y.1) = euclNorm ((X.per 1).lift y) := by
    change euclNorm (O + ((X.per 1).lift y) - Y.1) = _
    rw [hY, add_sub_cancel_left]
  constructor
  · intro y
    unfold SpinAuxiliary.coords SpinAuxiliary.pole
    rw [he]
    exact (output_coords_size Y V hg hb hJ (p y)).trans_eq (by rw [hdist])
  · intro y
    exact (output_projection_velocity Y b hg V u hu (p y)).trans_eq (by rw [hdist])

end SigmaModel.SpinContraction
