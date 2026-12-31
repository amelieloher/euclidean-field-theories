module

public import Phi44.Defs.S7b.TransportedForm
import Phi44.Proofs.S7b.Shift.Coercive

/-!
# Existence of the transported form

The recursion is equation (e.transport), paper lines 1544–1547.
-/

open MeasureTheory
open scoped Matrix

namespace Phi44.Proofs

private noncomputable def transportedRecursion {b N : ℕ} [NeZero b] [NeZero N]
    (H : ChainEnergy b N) (J : ChainTransfer b N) : ℕ → ChainForm b N
  | 0 => fun _ _ => 1
  | k + 1 => fun d φ' => Matrix.of fun y y' =>
      ((b : ℝ) ^ 2)⁻¹ *
        ∫ φ : TorusField (b * chainSide b N d),
          ((J d φ' φ)ᵀ * transportedRecursion H J k (d + 1) φ * J d φ' φ) y y'
            ∂conditionalLaw b (H (d + 1)) φ'

/-- The transfer matrices and backward recursion give the form in (e.transport). -/
public theorem transportedFormExists_of (h1 : TransferMatrix.ExistsUnique.Stmt)
    (h2 : TransportedForm.Regular.Stmt) : TransportedForm.Exists.Stmt := by
  classical
  intro b N _ _ n H c hc hH
  have hex (d : ℕ) (hd : d < n) (φ' : TorusField (chainSide b N d)) :
      ∃ Jd, IsTransfer b (H (d + 1)) φ' Jd := by
    have hW := shift_conditional_bounded (b := b) (hH d hd).1 φ'
    obtain ⟨_, Jd, hJd, _⟩ :=
      h1 (TorusSite (b * chainSide b N d)) (TorusSite (chainSide b N d))
        (conditionalPotential b (H (d + 1)) φ') c hc hW.hasPolyHigherDerivs
        ((hH d hd).2 φ') (blockAvg b (chainSide b N d))ᵀ
    exact ⟨Jd, hJd⟩
  let J : ChainTransfer b N := fun d φ' =>
    if hd : d < n then Classical.choose (hex d hd φ') else 0
  have hJ : IsChainTransfer n H J := by
    intro d hd φ'
    simpa only [J, dite_eq_left hd] using Classical.choose_spec (hex d hd φ')
  let Q : ChainForm b N := fun d => transportedRecursion H J (n - d) d
  have hQ : IsTransportedForm n H J Q := by
    constructor
    · intro φ
      simp only [Q, Nat.sub_self, transportedRecursion]
    · intro d hd φ' y y'
      have hdepth : n - d = (n - (d + 1)) + 1 := by omega
      change transportedRecursion H J (n - d) d φ' y y' = _
      rw [hdepth]
      rfl
  exact ⟨(h2 b N n H J Q c hc hH hJ hQ).1, J, Q, hJ, hQ⟩

end Phi44.Proofs
