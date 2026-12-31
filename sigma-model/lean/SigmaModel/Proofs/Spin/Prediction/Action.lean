module

public import SigmaModel.Proofs.Spin.Prediction.Scales
public import SigmaModel.Proofs.Spin.Smoothing.Action

/-!
# The common action family
L3254–L3285 and L3522. Smoothing at inverse order M+5 gives the same remainder
at every endpoint, period, and moment.
-/

public section

namespace SigmaModel.SpinPredictionBounds

open MeasureTheory Bg
open scoped NNReal ENNReal

theorem select_action {n L N : ℕ} [NeZero L] {K : StepRules} {A H P Dlog M₀ β M : ℝ}
    {b B : ℕ → ℝ} {κ : ℕ → Lattice → ℝ}
    (hs : LocChordScales (⟨L,H,P,Dlog,N⟩ : StepScales n) L P Dlog H M₀ β b B)
    (hM₀ : 0 ≤ M₀) (Pper b₀ A₀ : ℝ) (d : ℕ) (Cscore : ℝ≥0 → ℝ)
    (hlarge : 2 * M₀ + 4 ≤ b₀)
    (hchoose : ∀ i ≤ N, b₀ ≤ B i →
        ∀ σ : ℝ, 1 + Real.log (b i) / 2 ≤ σ → σ ≤ 2 * (1 + Real.log (b i)) →
        ∃ R : (spinActionPatch σ 0 → Amb n) → ℝ, ContDiff ℝ (⊤ : ℕ∞) R ∧
          (∀ q : Config (spinActionPatch σ 0) n, ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n,
            R (ambientConfig (rotConfig g q)) = R (ambientConfig q)) ∧
          (∀ (w : LocWord (spinActionPatch σ 0) n) (q : Config (spinActionPatch σ 0) n),
            w.IsUnit → w.length ≤ 6 →
            spinNoise (b i) ^ w.length * |rotWord w R (ambientConfig q)| ≤
              A₀ * spinNoise (b i) ^ 6 * σ ^ d) ∧
          ∀ (t w : ℕ → ℕ) [∀ k, NeZero (t k)] [∀ k, NeZero (w k)],
            let X := rectChain t w
            X.IsAdmitted K.grid (⟨L,H,P,Dlog,N⟩ : StepScales n) A i →
            LocMargin L N i (t 0) (w 0) (B i) Pper →
            ∀ p ≥ 1, SpinScoreLe K X β b i
              (fun x q => spinActionMain K i σ (b i) (κ i) x q +
                spinActionTranslate R x q) p (Cscore p * (b i) ^ (-M - 5))) :
    ∃ R : ∀ i, (spinActionPatch (1 + Real.log (B i)) 0 → Amb n) → ℝ,
      ∀ i ≤ N, b₀ ≤ B i → ContDiff ℝ (⊤ : ℕ∞) (R i) ∧
        (∀ q : Config (spinActionPatch (1 + Real.log (B i)) 0) n, ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n,
          R i (ambientConfig (rotConfig g q)) = R i (ambientConfig q)) ∧
        (∀ (v : LocWord (spinActionPatch (1 + Real.log (B i)) 0) n)
          (q : Config (spinActionPatch (1 + Real.log (B i)) 0) n), v.IsUnit → v.length ≤ 6 →
          spinNoise (b i) ^ v.length * |rotWord v (R i) (ambientConfig q)| ≤
            A₀ * spinNoise (b i) ^ 6 * (1 + Real.log (B i)) ^ d) ∧
        ∀ (t w : ℕ → ℕ) [∀ k, NeZero (t k)] [∀ k, NeZero (w k)],
          let X := rectChain t w
          X.IsAdmitted K.grid (⟨L,H,P,Dlog,N⟩ : StepScales n) A i →
          LocMargin L N i (t 0) (w 0) (B i) Pper →
          ∀ p ≥ 1, SpinScoreLe K X β b i
            (fun x q => spinActionMain K i (1 + Real.log (B i)) (b i) (κ i) x q +
              spinActionTranslate (R i) x q) p (Cscore p * (b i) ^ (-M - 5)) := by
  classical
  have h (i : ℕ) (hi : i ≤ N) (hBi : b₀ ≤ B i) :=
    log_comparison hM₀ (hlarge.trans hBi) (hs.2.2.2 i hi).2.2
  let R i := if hi : i ≤ N ∧ b₀ ≤ B i then
    Classical.choose (hchoose i hi.1 hi.2 (1 + Real.log (B i))
      (h i hi.1 hi.2).2.2.2.2.1 (h i hi.1 hi.2).2.2.2.2.2.1) else 0
  refine ⟨R, fun i hi hBi => ?_⟩
  simpa only [R, dite_eq_left (And.intro hi hBi)] using
    Classical.choose_spec (hchoose i hi hBi (1 + Real.log (B i))
      (h i hi hBi).2.2.2.2.1 (h i hi hBi).2.2.2.2.2.1)

end SigmaModel.SpinPredictionBounds

