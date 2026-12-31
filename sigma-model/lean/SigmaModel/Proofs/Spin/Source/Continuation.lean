module

public import SigmaModel.Proofs.Spin.Contraction.RealizedContinuation

/-!
# Continuation of the contraction source
L3428 and L3472–L3500. The actual auxiliary predictor and the restored
output row give an equivariant differentiable continuation of the defect
for any deterministic scalar amplitude.
-/

public section

namespace SigmaModel.SpinSource

open Bg SpinContraction

/-- The selected harmonic input has a smooth equivariant prediction on the lifted window. -/
theorem linear_predictOn_continuation {L r n l : ℕ} [NeZero L]
    (D : SpinAuxiliary L r n) {K : StepRules} {i : ℕ} {A : ℕ → ℝ}
    {Fc : FormClass} {c C : ℝ} {κ : Lattice → ℝ} {O : StepOps Lattice Lattice}
    {C₀ : Lattice → Lattice → ℝ} {ε ε' : EdgeCoef} {d : ℕ} {A₀ : ℝ}
    (hD : D.IsRealization K i A Fc c C κ O C₀ ε ε' d A₀)
    (hn : 2 ≤ n) (hb : 0 < D.b) (hσ : 0 < D.σ)
    (hclip : |spinNoise D.b| * (2 * D.σ ^ 20) ≤ 1 / 2)
    (e : Sph n) (o : Lattice) {S S' : Finset Lattice} (Y : S')
    (p : S → ℝ) :
    ∃ Q : (S' → Amb n) → Tensor n l, SpinCOne Q ∧ SpinEquivariant Q ∧
      ∀ V : Config S' n, Q (ambientConfig V) =
        D.predictOn (K.grid i) o Y (spinLinear l p) V := by
  let f := spinLinear (n := n) l p
  have hf : ContDiff ℝ 1 f := spinLinear_smooth hn p
  have heq := spinLinear_equivariant (l := l) hn p
  have hf' : SpinCOne f := ⟨Set.univ, isOpen_univ, hf.contDiffOn, fun _ => Set.mem_univ _⟩
  obtain ⟨Q, hQ, hread⟩ := predictOn_continuation D hD hn hb e hσ
    (hclip.trans_lt (by norm_num)) o Y f hf'
  obtain ⟨U, hU, hUa⟩ := realized_action_continuation D hD
  have hrot (R : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config ((spinAux L r).Grp 0) n) :
      D.action (rotConfig R q) = D.action q := realized_action_rotate D hD R q
  have hQeq := lifted_prediction_equivariant D (K.grid i) A hn hD.1.grid hb hσ hclip
    U hU hUa hrot o Y f hf heq Q hread
  exact ⟨Q, hQ, hQeq, hread⟩

/-- Subtracting the selected output harmonic preserves the continuation and symmetry. -/
theorem source_continuation {S : Finset Lattice} {n l : ℕ} (hn : 2 ≤ n)
    (Q : (S → Amb n) → Tensor n l) (hQ : SpinCOne Q) (heq : SpinEquivariant Q)
    (p : S → ℝ) (a b : ℝ) :
    let E := fun v => Q v - a • spinLinear l p v
    SpinTestNear b E ∧ SpinEquivariant E := by
  intro E
  have hG := spinLinear_smooth (l := l) hn p
  have hGeq := spinLinear_equivariant (l := l) hn p
  obtain ⟨W, hW, hWQ, hmem⟩ := hQ
  constructor
  · refine ⟨W, hW, ?_, fun V _ => hmem V⟩
    exact hWQ.sub (hG.contDiffOn.const_smul a)
  · constructor
    · intro V
      exact (symTraceless n l).sub_mem (heq.1 V)
        ((symTraceless n l).smul_mem a (hGeq.1 V))
    · intro R V
      change Q (ambientConfig (rotConfig R V)) -
          a • spinLinear l p (ambientConfig (rotConfig R V)) =
        tensorRot R (Q (ambientConfig V) - a • spinLinear l p (ambientConfig V))
      rw [heq.2 R V, hGeq.2 R V]
      change _ = tensorRotationIsometry R
        (Q (ambientConfig V) - a • spinLinear l p (ambientConfig V))
      rw [map_sub, map_smul]
      rfl
end SigmaModel.SpinSource
