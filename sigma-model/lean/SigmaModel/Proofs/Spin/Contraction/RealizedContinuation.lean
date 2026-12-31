module

public import SigmaModel.Proofs.Spin.Contraction.Centering
public import SigmaModel.Proofs.Spin.Contraction.PredictorContinuation
public import SigmaModel.Proofs.Spin.Contraction.PredictionEquivariance

/-!
# The actual continuation in the contraction lemma

L3422–L3426 and L3343. Construct the ambient raw prediction from the
realized auxiliary law, remove the alignment harmonic, and use the
multiplier-seven-halves to multiplier-four cutoff.
-/

public section

namespace SigmaModel.SpinContraction

open Bg

/-- The realized predictor gives the required centered equivariant continuation.
The same amplitude is used in both the prediction identity and the subtraction. -/
theorem realized_centered_continuation {L r n l : ℕ} [NeZero L]
    (D : SpinAuxiliary L r n) {K : StepRules} {i : ℕ} {A : ℕ → ℝ}
    {Fc : FormClass} {c C : ℝ} {κ : Lattice → ℝ} {O : StepOps Lattice Lattice}
    {C₀ : Lattice → Lattice → ℝ} {ε ε' : EdgeCoef} {d : ℕ} {A₀ : ℝ}
    (hD : D.IsRealization K i A Fc c C κ O C₀ ε ε' d A₀)
    (hn : 2 ≤ n) (hb : 0 < D.b) (hσ : 0 < D.σ)
    (hclip : |spinNoise D.b| * (2 * D.σ ^ 20) ≤ 1 / 2)
    (e : Sph n) (o : Lattice) {S S' : Finset Lattice} (Y : S')
    (b' J : ℝ) (hb' : 1 < b') (p : S' → ℝ)
    (f : (S → Amb n) → Tensor n l) (hf : ContDiff ℝ 1 f) (heq : SpinEquivariant f) :
    ∃ Q : (S' → Amb n) → Tensor n l,
      SpinCOne Q ∧ SpinEquivariant Q ∧
      (∀ V : Config S' n, Q (ambientConfig V) = D.predictOn (K.grid i) o Y f V) ∧
      let a := inner ℝ (harmonic l (e : Amb n)) (Q (fun _ => e))
      let G := spinLinear (n := n) l p
      let raw := fun v => Q v - a • G v
      ∃ f' : (S' → Amb n) → Tensor n l,
        (∀ e' : Sph n, Q (fun _ => e') = a • harmonic l e') ∧
        SpinTestNear b' f' ∧ SpinEquivariant f' ∧
        (∀ V : Config S' n, spinGood b' 3 V → f' (ambientConfig V) = raw (ambientConfig V)) ∧
        spinSemi Y b' J 6 f' = spinSemi Y b' J 6 raw ∧
        spinSemi Y b' J 10 (spinParallel Y f') = spinSemi Y b' J 10 (spinParallel Y raw) := by
  have hf' : SpinCOne f := ⟨Set.univ, isOpen_univ, hf.contDiffOn, fun _ => Set.mem_univ _⟩
  obtain ⟨Q, hQ, hread⟩ := predictOn_continuation D hD hn hb e hσ
    (hclip.trans_lt (by norm_num)) o Y f hf'
  obtain ⟨U, hU, hUa⟩ := realized_action_continuation D hD
  have hrot (R : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config ((spinAux L r).Grp 0) n) :
      D.action (rotConfig R q) = D.action q := realized_action_rotate D hD R q
  have hQeq := lifted_prediction_equivariant D (K.grid i) A hn hD.1.grid hb hσ hclip
    U hU hUa hrot o Y f hf heq Q hread
  exact ⟨Q, hQ, hQeq, hread, centered_continuation hn hb' Y J p e Q hQ hQeq⟩

end SigmaModel.SpinContraction
