module

public import SigmaModel.Proofs.Drift.OneStep.ActionIntegral
public import SigmaModel.Proofs.Drift.OneStep.Diagonal
import SigmaModel.Proofs.Drift.PlaneMap.FiniteSmooth

/-!
# The fourth and sixth derivatives on a compatible block quotient

The diagonal identities at L2385 and L2396 specialize to the block
average, with the needed smoothness and moment integrability.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftMapOneStepBounds

private theorem blockMatrix_row_sum {J X Y : Type} [Fintype J] [Fintype X] [DecidableEq X]
    (weight : J → ℝ) (site : Y → J → X) (y : Y) :
    (∑ x : X, ∑ j : J, if site y j = x then weight j else 0) = ∑ j, weight j := by
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

private theorem multilinear_sub {d m : ℕ} {X : Type} {T T' : DriftTensor d X m}
    (hT : ∀ I, ∃ A : (Amb d) [×m]→L[ℝ] ℝ, ∀ w, T I w = A w)
    (hT' : ∀ I, ∃ A : (Amb d) [×m]→L[ℝ] ℝ, ∀ w, T' I w = A w) :
    ∀ I, ∃ A : (Amb d) [×m]→L[ℝ] ℝ, ∀ w, (T - T') I w = A w := by
  intro I
  obtain ⟨A, hA⟩ := hT I
  obtain ⟨B, hB⟩ := hT' I
  exact ⟨A - B, fun w => by simp only [Pi.sub_apply, hA, hB,
    sub_apply]⟩

/-- At a common scalar precision, the change of the fourth output is its
quartic difference passed through the prediction. -/
theorem block_quartic_sub {d : ℕ} {J X Y : Type}
    [Fintype J] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (weight : J → ℝ) (hw : ∑ j, weight j = 1) (site : Y → J → X)
    (T T' : DriftTensors d X) (hK : T.K = T'.K)
    (hF : ∀ I, ∃ A : (Amb d) [×4]→L[ℝ] ℝ, ∀ w, T.F I w = A w)
    (hF' : ∀ I, ∃ A : (Amb d) [×4]→L[ℝ] ℝ, ∀ w, T'.F I w = A w)
    (hG : ∀ I, ∃ A : (Amb d) [×6]→L[ℝ] ℝ, ∀ w, T.G I w = A w)
    (hG' : ∀ I, ∃ A : (Amb d) [×6]→L[ℝ] ℝ, ∀ w, T'.G I w = A w)
    (hSym : ∀ I w (p : Equiv.Perm (Fin 4)),
      (T.F - T'.F) (I ∘ p) (w ∘ p) = (T.F - T'.F) I w) :
    let Q : Matrix Y X ℝ := fun y x => ∑ j, if site y j = x then weight j else 0
    let C := (Matrix.of T.K + Qᵀ * Q)⁻¹
    (driftFiniteCorrections Q T 4).1 - (driftFiniteCorrections Q T' 4).1 =
      driftTensorPrediction (C * Qᵀ) (T.F - T'.F) := by
  let Q : Matrix Y X ℝ := fun y x => ∑ j, if site y j = x then weight j else 0
  let C := (Matrix.of T.K + Qᵀ * Q)⁻¹
  have hQ (y : Y) : (∑ x, Q y x) ≠ 0 := by
    rw [blockMatrix_row_sum weight site y, hw]
    exact one_ne_zero
  have hInt v := (block_action_integrable weight hw site T hF hG C v).1
  have hInt' v := (block_action_integrable weight hw site T' hF' hG' C v).1
  have hf : ContDiffAt ℝ 4 (fun v => (driftGaussianTerms Q T C v).1) 0 :=
    (DriftPlaneMap.gaussian_terms_smooth Q T C hQ hF hG).1.contDiffAt
  have hg : ContDiffAt ℝ 4 (fun v => (driftGaussianTerms Q T' C v).1) 0 :=
    (DriftPlaneMap.gaussian_terms_smooth Q T' C hQ hF' hG').1.contDiffAt
  funext I w
  change (driftFiniteCorrections Q T 4).1 I w - (driftFiniteCorrections Q T' 4).1 I w =
    driftTensorPrediction (C * Qᵀ) (T.F - T'.F) I w
  simp only [driftFiniteCorrections, ← hK]
  exact quartic_correction_diagonal Q T T' C (multilinear_sub hF hF') hSym
    hf hg hInt hInt' I w

/-- At a common scalar precision and quartic input, the change of the sixth
output is its sextic difference passed through the prediction. -/
theorem block_sextic_sub {d : ℕ} {J X Y : Type}
    [Fintype J] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (weight : J → ℝ) (hw : ∑ j, weight j = 1) (site : Y → J → X)
    (T T' : DriftTensors d X) (hK : T.K = T'.K) (hFfix : T.F = T'.F)
    (hF : ∀ I, ∃ A : (Amb d) [×4]→L[ℝ] ℝ, ∀ w, T.F I w = A w)
    (hF' : ∀ I, ∃ A : (Amb d) [×4]→L[ℝ] ℝ, ∀ w, T'.F I w = A w)
    (hG : ∀ I, ∃ A : (Amb d) [×6]→L[ℝ] ℝ, ∀ w, T.G I w = A w)
    (hG' : ∀ I, ∃ A : (Amb d) [×6]→L[ℝ] ℝ, ∀ w, T'.G I w = A w)
    (hSym : ∀ I w (p : Equiv.Perm (Fin 6)),
      (T.G - T'.G) (I ∘ p) (w ∘ p) = (T.G - T'.G) I w) :
    let Q : Matrix Y X ℝ := fun y x => ∑ j, if site y j = x then weight j else 0
    let C := (Matrix.of T.K + Qᵀ * Q)⁻¹
    (driftFiniteCorrections Q T 6).2 - (driftFiniteCorrections Q T' 6).2 =
      driftTensorPrediction (C * Qᵀ) (T.G - T'.G) := by
  let Q : Matrix Y X ℝ := fun y x => ∑ j, if site y j = x then weight j else 0
  let C := (Matrix.of T.K + Qᵀ * Q)⁻¹
  have hQ (y : Y) : (∑ x, Q y x) ≠ 0 := by
    rw [blockMatrix_row_sum weight site y, hw]
    exact one_ne_zero
  have hInt v := (block_action_integrable weight hw site T hF hG C v).2
  have hInt' v := (block_action_integrable weight hw site T' hF' hG' C v).2
  have hf : ContDiffAt ℝ 6 (fun v => (driftGaussianTerms Q T C v).2) 0 :=
    (DriftPlaneMap.gaussian_terms_smooth Q T C hQ hF hG).2.contDiffAt
  have hg : ContDiffAt ℝ 6 (fun v => (driftGaussianTerms Q T' C v).2) 0 :=
    (DriftPlaneMap.gaussian_terms_smooth Q T' C hQ hF' hG').2.contDiffAt
  funext I w
  change (driftFiniteCorrections Q T 6).2 I w - (driftFiniteCorrections Q T' 6).2 I w =
    driftTensorPrediction (C * Qᵀ) (T.G - T'.G) I w
  simp only [driftFiniteCorrections, ← hK]
  exact sextic_correction_diagonal Q T T' C hFfix (multilinear_sub hG hG') hSym
    hf hg hInt hInt' I w

end SigmaModel.DriftMapOneStepBounds
