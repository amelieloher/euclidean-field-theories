module

public import SigmaModel.Proofs.Mob.RadialReduction.PrefixBounds

/-! L5186–L5191. The microscopic degree-one mean length estimate. -/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory
open scoped ENNReal NNReal

theorem zero_mean_closeness (hMean : SpinMeanCloseness.Stmt) :
    ∀ (n : ℕ), 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ F : FormClass, ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (σpoly : ℕ → ℕ → ℝ) (A P D H M₀ : ℝ), 0 < A →
    ∀ (p : ℝ≥0), 1 ≤ p →
    ∃ C P₀ : ℝ, 0 < C ∧ 0 < P₀ ∧ ∀ Pper ≥ P₀, ∃ b₀ : ℝ, 1 < b₀ ∧
    ∀ (N : ℕ) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (κ : ℕ → Lattice → ℝ) (G : ℕ → Lattice → Lattice → ℝ),
    let s : StepScales n := ⟨L,H,P,D,N⟩
    SpinMeanSetup φ K s A F σpoly β M₀ b B Y κ G →
    B 0 = β → ∀ i ≤ N, b₀ ≤ B i →
    ∀ (t w : ℕ) [NeZero t] [NeZero w],
      let X := rectChain (towerSide L t i) (towerSide L w i)
      X.IsAdmitted K.grid s A i →
      LocMargin L N i (towerSide L t i 0) (towerSide L w i 0) (B i) Pper →
      ∀ (y : Lattice) (bstar : ℝ), 0 < b i → 0 < bstar → bstar/2 ≤ b i →
        eLpNorm (fun q : X.LocHistory i n =>
          ‖spinMeanVector 0 (L^i) (mobAmplitude n β (B i)) X y none (q 0)‖-1)
          (p:ℝ≥0∞) (X.locHistoryLaw K.grid b β i) ≤ ENNReal.ofReal (2*C/bstar) := by
  intro n hn φ hφ F
  obtain ⟨L₀,hL₀,hMean⟩ := hMean n hn φ hφ F
  refine ⟨L₀,hL₀,?_⟩
  intro L _ hL hdy K σ A P D H M₀ hA p hp
  obtain ⟨C,P₀,hC,hP₀,hMean⟩ := hMean L hL hdy K σ A P D H M₀ hA 1 p le_rfl hp
  refine ⟨C,P₀,hC,hP₀,?_⟩
  intro Pper hPper
  obtain ⟨b₀,hb₀,hMean⟩ := hMean Pper hPper
  refine ⟨b₀,hb₀,?_⟩
  intro N β b B Y κ G s hsetup hB₀ i hi hBi t w _ _ X had hmargin y bstar hb hb₀ hcomp
  have hm := hMean N β b B Y κ G hsetup 0 i (by simpa only [Nat.zero_add] using hi)
    (by simpa only [Nat.zero_add] using hBi)
  have hlen := (hm t w (by simpa only [Nat.zero_add] using had)
    (by simpa only [Nat.zero_add] using hmargin)).2 y none
  let Q (k : ℕ) : Prop :=
    let X := rectChain (towerSide L t k) (towerSide L w k)
    SpinLpLe (X.locHistoryLaw K.grid b β k) p
      (fun q : X.LocHistory k n => ‖spinMeanHarmonic 1 0 (L^i)
        (spinAmplitude n 1 (B 0) (B k)) X y none (q 0)‖-1) (C*spinNoise (b k)^2)
  have hh : Q (0+i) := hlen
  rw [Nat.zero_add] at hh
  have hlen' : SpinLpLe (X.locHistoryLaw K.grid b β i) p
      (fun q : X.LocHistory i n => ‖spinMeanHarmonic 1 0 (L^i)
        (mobAmplitude n β (B i)) X y none (q 0)‖-1) (C*spinNoise (b i)^2) := by
    simpa only [Q,hB₀,mobAmplitude,X] using hh
  exact prefix_length_budget (D := L^i) X y (fun q : X.LocHistory i n => q 0)
    hb hb₀ hcomp hC.le hlen'

end SigmaModel.MobRadialReduction
