module

public import SigmaModel.Proofs.Spin.Prediction.ScalarDefect

/-!
# Scalar transfer specialized to the radius-one prediction
L3317, L3537. The divergence theorem at radius one has the next
prediction window and the same folded local action.
-/

public section

namespace SigmaModel.SpinPredictionBounds

open Bg MeasureTheory
open scoped ENNReal NNReal

theorem divergence_at (hDiv : SpinDivergenceTransfer.Stmt)
    (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ) (hφ : IsBump φ)
    (Ag : ℕ → ℝ) (F : FormClass) (c₀ c Cst : ℝ) (hc : 0 < c) (hCst : 0 < Cst) :
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ), 0 < A →
      LocRegularRules K φ L Ag A σpoly →
    ∀ (P Dlog H M₀ : ℝ), 1000 ≤ P → 2 ≤ H → 0 < M₀ →
    ∀ (M D₀ : ℝ) (d : ℕ), 0 < M → 0 < D₀ →
    ∃ P₀ : ℝ, 0 < P₀ ∧ ∀ p : ℝ≥0, 1 ≤ p → ∃ Cd : ℝ, 0 < Cd ∧
    ∀ Pper ≥ P₀, ∃ b₀ : ℝ, 1 < b₀ ∧
    ∀ (N : ℕ) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (κ : ℕ → Lattice → ℝ) (G : ℕ → Lattice → Lattice → ℝ),
      let s : StepScales n := ⟨L,H,P,Dlog,N⟩
      SpinActionInput K s F κ σpoly A β b Y → (∀ k, IsForm F (κ k)) →
      IsFreeTower K.grid κ G → LocChordScales s L P Dlog H M₀ β b B →
      ∀ i : ℕ, i+1 ≤ N → b₀ ≤ B (i+1) →
      ∀ (t w : ℕ → ℕ) [∀ k, NeZero (t k)] [∀ k, NeZero (w k)],
      let X := rectChain t w
      X.IsAdmitted K.grid s A (i+1) →
      LocMargin L N (i+1) (t 0) (w 0) (B (i+1)) Pper →
      ∀ o : Lattice, ∀ (O : StepOps Lattice Lattice) (ε ε' : EdgeCoef),
        O.IsRegularStep (K.grid i) Ag F c₀ c Cst (κ i) (G i) ε ε' →
      let σ := 1 + Real.log (B i)
      ∀ (R : (spinActionPatch σ 0 → Amb n) → ℝ), ContDiff ℝ (⊤ : ℕ∞) R →
      (∀ (v : LocWord (spinActionPatch σ 0) n) (q : Config (spinActionPatch σ 0) n),
        v.IsUnit → v.length ≤ 6 → spinNoise (b i)^v.length *
          |rotWord v R (ambientConfig q)| ≤ D₀*spinNoise (b i)^6*σ^d) →
      SpinScoreLe K X β b i
        (fun x q => spinActionMain K i σ (b i) (κ i) x q + spinActionTranslate R x q)
        p ((b i)^(-M-4)) →
      ScalarTransferAt X K.grid b β (i := i) (spinWindow o (spinRadius 1 (b i)))
        (spinWindow ((K.grid i).index o) (spinOutputRadius 1 (b (i+1)))) o
        (spinLevelLaw L K i O (κ i) (b i) σ c₀ R 1) p Cd M := by
  classical
  obtain ⟨L₀,hL₀,hDiv⟩ := hDiv n hn φ hφ Ag F c₀ c Cst hc hCst
  refine ⟨L₀,hL₀,?_⟩
  intro L _ hL hdy K A σpoly hA hr P Dlog H M₀ hP hH hM₀ M D₀ d hM hD₀
  obtain ⟨_,P₀,_,hP₀,hDiv⟩ :=
    hDiv L hL hdy K A σpoly hA hr P Dlog H M₀ hP hH hM₀ M 1 D₀ d hM le_rfl hD₀
  refine ⟨P₀,hP₀,?_⟩
  intro p hp
  obtain ⟨Cd,hCd,hDiv⟩ := hDiv p hp
  refine ⟨Cd,hCd,?_⟩
  intro Pper hPper
  obtain ⟨b₀,J,hb₀,hDiv⟩ := hDiv Pper hPper
  refine ⟨b₀,hb₀,?_⟩
  intro N β b B Y κ G s hinput hform ht hs i hi hBi t w _ _ X had hmargin o O ε ε'
    hO σ R hR hjet hscore
  have hscalar := hDiv N β b B Y κ G hinput hform ht hs i hi hBi t w had hmargin
    o O ε ε' hO R hR hjet hscore
  intro f Mf m hMf hf hbound hderiv
  obtain ⟨hQ,err,_,herr,hweak,_⟩ := hscalar f Mf m hMf hf hbound hderiv
  exact ⟨hQ,err,herr,fun V => ⟨_,hweak V⟩⟩

end SigmaModel.SpinPredictionBounds
