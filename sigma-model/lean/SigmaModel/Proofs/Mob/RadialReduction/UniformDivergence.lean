module

public import SigmaModel.Proofs.Mob.RadialReduction.EnlargedTransfer
public import SigmaModel.Proofs.Mob.RadialReduction.FiniteUniformity

/-! L5194–L5210. Uniform enlarged-field bounds over the finite radius range. -/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory Bg
open scoped ENNReal NNReal

theorem divergence_at_finite_radii (hDiv : SpinDivergenceTransfer.Stmt)
    (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ) (hφ : IsBump φ)
    (Ag : ℕ → ℝ) (F : FormClass) (c₀ c Cst : ℝ) (hc : 0 < c) (hCst : 0 < Cst) :
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ), 0 < A →
      LocRegularRules K φ L Ag A σpoly →
    ∀ (P Dlog H M₀ : ℝ), 1000 ≤ P → 2 ≤ H → 0 < M₀ →
    ∀ (M D₀ : ℝ) (d amax : ℕ), 0 < M → 0 < D₀ →
    ∃ P₀ : ℝ, 0 < P₀ ∧ ∀ p : ℝ≥0, 1 ≤ p → ∃ Cd : ℝ, 0 < Cd ∧
    ∀ Pper ≥ P₀, ∃ b₀ : ℝ, 1 < b₀ ∧
    ∀ (N : ℕ) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (κ : ℕ → Lattice → ℝ) (G : ℕ → Lattice → Lattice → ℝ),
      let s : StepScales n := ⟨L,H,P,Dlog,N⟩
      SpinActionInput K s F κ σpoly A β b Y → (∀ k, IsForm F (κ k)) →
      IsFreeTower K.grid κ G → LocChordScales s L P Dlog H M₀ β b B →
      ∀ (a : ℕ), 1 ≤ a → a ≤ amax → ∀ i : ℕ, i+1 ≤ N → b₀ ≤ B (i+1) → 1 < B i → 0 < b i →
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
      RadiusFieldTransferAt X K.grid b β (i := i) (spinWindow o (spinRadius a (b i)))
        (spinWindow ((K.grid i).index o) (spinOutputRadius a (b (i+1)))) o
        (spinLevelLaw L K i O (κ i) (b i) σ c₀ R a) p Cd M := by
  classical
  obtain ⟨L₀,hL₀,hDiv⟩ := divergence_at_radius hDiv n hn φ hφ Ag F c₀ c Cst hc hCst
  refine ⟨L₀,hL₀,?_⟩
  intro L _ hL hdy K A σpoly hA hr P Dlog H M₀ hP hH hM₀ M D₀ d amax hM hD₀
  have Hdiv (a : Fin amax) := hDiv L hL hdy K A σpoly hA hr P Dlog H M₀ hP hH hM₀
    M (a.val+1) D₀ d hM (by linarith [Nat.cast_nonneg (α := ℝ) a.val]) hD₀
  choose P₀ hP₀ Hdiv using Hdiv
  obtain ⟨Pmin,hPmin,hPbound⟩ := finite_upper_bound P₀
  refine ⟨Pmin,hPmin,?_⟩
  intro p hp
  choose Cd hCd Hdiv using fun a => Hdiv a p hp
  obtain ⟨C,hC,hCbound⟩ := finite_upper_bound Cd
  refine ⟨C,hC,?_⟩
  intro Pper hPper
  choose b₀ hb₀ Hdiv using fun a => Hdiv a Pper ((hPbound a).trans hPper)
  obtain ⟨bmin,hbmin,hbBound⟩ := finite_upper_bound b₀
  refine ⟨max 2 bmin,(by norm_num : (1:ℝ) < 2).trans_le (le_max_left _ _),?_⟩
  intro N β b B Y κ G s hinput hform ht hs a ha ha' i hi hBi hBi' hbi
    t w _ _ X had hmargin o O ε ε' hO σ R hR hjet hscore
  let aidx : Fin amax := ⟨a-1,by omega⟩
  have haeq : (aidx.val:ℝ)+1 = (a:ℝ) := by
    dsimp [aidx]
    exact_mod_cast (show a-1+1 = a by omega)
  have h := Hdiv aidx N β b B Y κ G hinput hform ht hs i hi
    ((hbBound aidx).trans ((le_max_right _ _).trans hBi)) hBi' hbi t w had
    hmargin o O ε ε' hO R hR hjet hscore
  rw [haeq] at h
  exact h.mono hbi (hCbound aidx)

end SigmaModel.MobRadialReduction
