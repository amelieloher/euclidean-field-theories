module

public import SigmaModel.Proofs.Mob.Radial.ScalarTransfer
public import SigmaModel.Statements.Spin.Divergence
public import SigmaModel.Proofs.Spin.Prediction.ScalarDefect

/-!
# Scalar transfer with the field retained
L5222–L5235. Unlike the conditional-mean application, the averaged
energy argument needs the same jointly measurable field at all outputs.
-/

public section

namespace SigmaModel.MobRadialBounds

open Bg MeasureTheory
open scoped ENNReal NNReal Matrix

/-- The radius-one specialization of the full scalar transfer. -/
@[expose] def ScalarTransferAtFull {n L i : ℕ} [NeZero L]
    (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)
    (S S' : Finset Lattice) (o : Lattice)
    (D : SpinAuxiliary L (spinRadius 1 (b i)) n)
    (p : ℝ≥0) (Cd c' M : ℝ) : Prop :=
  open Classical in
  ∀ (f : (S → Amb n) → ℝ) (Mf : ℝ) (m : S → ℝ),
    0 ≤ Mf → SpinCOne f →
    (∀ q : Config S n, |f (ambientConfig q)| ≤ Mf) →
    (∀ q : Config S n, ∀ y, 0 ≤ m y ∧ spinSiteDeriv f q y ≤ ENNReal.ofReal (m y)) →
    let X₀ := spinAux L (spinRadius 1 (b i))
    let f₁ := fun q : Config (X₀.Grp 0) n =>
      f (fun y => q ((X₀.per 0).proj (y.1 - (g i).mat *ᵥ (g i).index o)))
    let Q := fun V : Config (X.Grp (i+1)) n =>
      if spinGood (b (i+1)) 3 (spinRestrict (X.per (i+1)) S' V) then
        D.predict (g i) f₁ (SpinAuxiliary.pullOutput (X.per (i+1)) ((g i).index o) V)
      else 0
    StronglyMeasurable Q ∧
    ∃ (U : Config (X.Grp i) n × Config (X.Grp (i+1)) n → X.Grp i → Amb n)
      (err : Config (X.Grp i) n × Config (X.Grp (i+1)) n → ℝ),
      StronglyMeasurable U ∧
      SpinLpLe (X.spinJoint g b β i) p err (Cd * (b i)^(-M) *
        (Mf+sSup (insert 0 (Set.range m)))) ∧
      (∀ V, SpinWeakDivergence (X.locBelow g b β i V) (fun q => U (q,V))
        (fun q => f (ambientConfig (spinRestrict (X.per i) S q)) - Q V - err (q,V))) ∧
      ∀ q V x, (x ∉ (spinWindow o (6 * spinRadius 1 (b i))).image (X.per i).proj →
        U (q,V) x = 0) ∧
        ‖U (q,V) x‖ ≤ Cd * spinNoise (b i)^2 *
          ∑ y : S, Real.exp (-c' * (X.per i).dist x ((X.per i).proj y.1) / D.σ^6) *
            spinDecay ((X.per i).dist x ((X.per i).proj y.1)) * m y

theorem divergence_at_full (hDiv : SpinDivergenceTransfer.Stmt)
    (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ) (hφ : IsBump φ)
    (Ag : ℕ → ℝ) (F : FormClass) (c₀ c Cst : ℝ) (hc : 0 < c) (hCst : 0 < Cst) :
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ), 0 < A →
      LocRegularRules K φ L Ag A σpoly →
    ∀ (P Dlog H M₀ : ℝ), 1000 ≤ P → 2 ≤ H → 0 < M₀ →
    ∀ (M D₀ : ℝ) (d : ℕ), 0 < M → 0 < D₀ →
    ∃ P₀ : ℝ, 0 < P₀ ∧ ∀ p : ℝ≥0, 1 ≤ p → ∃ Cd c' : ℝ, 0 < Cd ∧ 0 < c' ∧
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
      ScalarTransferAtFull X K.grid b β (i := i) (spinWindow o (spinRadius 1 (b i)))
        (spinWindow ((K.grid i).index o) (spinOutputRadius 1 (b (i+1)))) o
        (spinLevelLaw L K i O (κ i) (b i) σ c₀ R 1) p Cd c' M := by
  classical
  obtain ⟨L₀,hL₀,hDiv⟩ := hDiv n hn φ hφ Ag F c₀ c Cst hc hCst
  refine ⟨L₀,hL₀,?_⟩
  intro L _ hL hdy K A σpoly hA hr P Dlog H M₀ hP hH hM₀ M D₀ d hM hD₀
  obtain ⟨c',P₀,hc',hP₀,hDiv⟩ :=
    hDiv L hL hdy K A σpoly hA hr P Dlog H M₀ hP hH hM₀ M 1 D₀ d hM le_rfl hD₀
  refine ⟨P₀,hP₀,?_⟩
  intro p hp
  obtain ⟨Cd,hCd,hDiv⟩ := hDiv p hp
  refine ⟨Cd,c',hCd,hc',?_⟩
  intro Pper hPper
  obtain ⟨b₀,J,hb₀,hDiv⟩ := hDiv Pper hPper
  refine ⟨b₀,hb₀,?_⟩
  intro N β b B Y κ G s hinput hform ht hs i hi hBi t w _ _ X had hmargin o O ε ε'
    hO σ R hR hjet hscore
  have hscalar := hDiv N β b B Y κ G hinput hform ht hs i hi hBi t w had hmargin
    o O ε ε' hO R hR hjet hscore
  intro f Mf m hMf hf hbound hderiv
  obtain ⟨hQ,err,hu,herr,hweak,hbound'⟩ := hscalar f Mf m hMf hf hbound hderiv
  refine ⟨hQ,_,err,hu,herr,hweak,?_⟩
  intro q V x
  refine ⟨?_,(hbound' q V x).2⟩
  intro hx
  apply (hbound' q V x).1
  intro hx'
  apply hx
  convert hx' using 1
  congr
  exact Subsingleton.elim _ _

end SigmaModel.MobRadialBounds
