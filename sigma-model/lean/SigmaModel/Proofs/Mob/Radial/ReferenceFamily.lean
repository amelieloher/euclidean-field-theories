module

public import SigmaModel.Statements.Mob.Radial
public import SigmaModel.Statements.Spin.Setup

/-!
# The common degree-one prediction family
L5173–L5184. Extract the reference family from the prediction statement with
the same local actions and uniform pointwise constants. Adapted from the
earlier development.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.MobRadialBounds

noncomputable section

private theorem nu_lt {n : ℕ} (hn : 3 ≤ n) {M : ℝ} (hM : 2 < M) : 1 + spinNu n 1 < M + 3 := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have : harmonicExponent n 1 ≤ 4 := by
    unfold harmonicExponent
    rw [div_le_iff₀ (by linarith)]
    push_cast
    linarith
  unfold spinNu
  linarith

/-- e.mob.ref with the family of tests, all moments, no hypothesis left but the setup. -/
theorem reference_family (hP : SpinPrediction.Stmt) (hR : MobReference.Stmt) :
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ (Ag : ℕ → ℝ) (F : FormClass) (cg cs Cst : ℝ), 0 < cg → 0 < cs → 0 < Cst →
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σ : ℕ → ℕ → ℝ), 0 < A → LocRegularRules K φ L Ag A σ →
    ∀ (κ : ℕ → Lattice → ℝ) (C₀ : ℕ → Lattice → Lattice → ℝ)
      (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
    ∀ P D M₀ : ℝ, 1000 ≤ P → 0 < M₀ →
    ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ M : ℝ, 2 < M →
    ∃ (A' A₀ : ℝ) (K' d : ℕ) (Cscore Cmom : ℝ≥0 → ℝ),
    0 < A' ∧ 0 < A₀ ∧ (∀ p ≥ 1, 0 < Cscore p ∧ 0 < Cmom p) ∧ ∀ p : ℝ, 2 ≤ p →
    ∃ C Pmin : ℝ, 0 ≤ C ∧ 0 < Pmin ∧ ∀ Pper ≥ Pmin, ∃ Bmin : ℝ, 1 < Bmin ∧
    ∀ (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n),
    let s : StepScales n := ⟨L, H, P, D, gridTop n L H β⟩
    RegularSetup φ K s Ag F cg cs Cst A σ β M₀ b B Y κ C₀ O ε →
    ∃ (b₀ Bmom : ℝ) (R : _) (T : SpinPredictionData n 1 K.grid b 0), b₀ ≤ Bmin ∧
      MobReferenceFamily L K s A β b B κ C₀ O cg p.toNNReal (M + 3) A' A₀
        (Cscore p.toNNReal) (Cmom p.toNNReal) K' d Pper b₀ Bmom R T ∧
    ∀ k ≤ s.N, Bmin ≤ B k → ∀ (t w : ℕ) [NeZero t] [NeZero w],
      let S := towerSide L t k
      let W := towerSide L w k
      MobRectWindow L s.N k (S 0) (W 0) (B k) Pper →
      let X := rectChain S W
      let μ := X.locHistoryLaw (n := n) K.grid b β k
      ∀ (r : ℕ) (hr : r ≤ k) (a : Lattice),
        let U := fun q : X.LocHistory k n =>
          spinMeanVector 0 (L ^ k) (mobAmplitude n β (B r)) X a none (q ⟨0, by omega⟩)
        let V := fun q : X.LocHistory k n =>
          (mobAmplitude n β (B r))⁻¹ • spinCellMean (L ^ k) a none (fun x =>
            T.amplitude r x • (WithLp.toLp 2 fun i : Fin n =>
              T.eval (X.per r) r x (q ⟨r, Nat.lt_succ_of_le hr⟩) (fun _ => i)))
        eLpNorm (U - V) (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal (C * ((Real.sqrt (B r))⁻¹ / (L : ℝ) ^ (k - r) + (B r) ^ (-M))) := by
  intro n hn φ hφ Ag F cg cs Cst h0 h1 h2
  obtain ⟨L₁, hL₁, hP⟩ := hP n hn φ hφ Ag F cg cs Cst h0 h1 h2
  obtain ⟨L₂, _, hR⟩ := hR n hn φ hφ Ag F cg cs Cst h0 h1 h2
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), ?_⟩
  intro L _ hL hdy K A σ hA hr κ C₀ O ε P D M₀ hP1 hM₀
  obtain ⟨H₀, hH₀, hR⟩ := hR L ((le_max_right _ _).trans hL) hdy K A σ hA hr κ C₀ O ε P D M₀ hP1 hM₀
  refine ⟨H₀, hH₀, fun H hH M hM => ?_⟩
  obtain ⟨A', A₀, P₀, K', d, Cs, Cm, hA', hA₀, hP₀, hC, hP⟩ :=
    hP L ((le_max_left _ _).trans hL) hdy K A σ hA hr P D H M₀ hP1 (hH₀.trans hH) hM₀ 1 (M + 3)
      le_rfl (nu_lt hn hM)
  refine ⟨A', A₀, K', d, Cs, Cm, hA',hA₀,hC,fun p hp => ?_⟩
  have hp1 : (1 : ℝ≥0) ≤ p.toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith), NNReal.coe_one]; linarith
  obtain ⟨C, Pmin, hC0, hPmin, hR⟩ := hR H hH p M hp hM p.toNNReal (M + 3) (Real.le_coe_toNNReal p)
    le_rfl A' A₀ (Cs _) (Cm _) K' d hA' hA₀ (hC _ hp1).1 (hC _ hp1).2
  refine ⟨C, max Pmin P₀, hC0, hPmin.trans_le (le_max_left _ _), fun Pper hPp => ?_⟩
  obtain ⟨b₀, Bm, hb₀, hBm, hP⟩ := hP Pper ((le_max_right _ _).trans hPp)
  obtain ⟨Bmin, hBmin, hR⟩ := hR Pper ((le_max_left _ _).trans hPp) b₀ (Bm _) hb₀ (hBm _ hp1)
  have hbB := (hBm _ hp1).trans hBmin
  refine ⟨Bmin, hb₀.trans_le hbB, fun β b B Y hs => ?_⟩
  have hs' := SpinMeanSetup.ofRegular hs
  obtain ⟨R, hRR, hT⟩ := hP β _ b B Y κ C₀ O ε hs'.2.1 hs.form hs.tower hs.step
    hs'.2.2.2.2.2.2.2.2.2.2
  obtain ⟨T, hT⟩ := hT 0 (Nat.zero_le _)
  have hfam : MobReferenceFamily L K ⟨L, H, P, D, gridTop n L H β⟩ A β b B κ C₀ O cg
      p.toNNReal (M + 3)
      A' A₀ (Cs p.toNNReal) (Cm p.toNNReal) K' d Pper b₀ (Bm p.toNNReal) R T := by
    refine ⟨fun i hi hb => ?_, fun j hj hb => ?_⟩
    · obtain ⟨a1, a2, a3, a4⟩ := hRR i hi hb
      exact ⟨a1, a2, a3, fun t w _ _ ha hl => a4 t w ha hl _ hp1⟩
    · obtain ⟨a1, a2, a3⟩ := hT j (Nat.zero_le _) hj hb
      exact ⟨fun m hm => a1 m (by simpa using hm), a2,
        fun t w _ _ ha hl hB => a3 t w ha hl _ hp1 hB⟩
  exact ⟨b₀, _, R, T, hbB, hfam, hR β b B Y hs R T hfam⟩

end

end SigmaModel.MobRadialBounds
