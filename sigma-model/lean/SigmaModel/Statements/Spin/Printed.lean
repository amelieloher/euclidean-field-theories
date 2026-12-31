module

public import SigmaModel.Statements.Spin.Divergence

/-! # p.spin.div/ii with the printed dependence of the constants and of the field (L3305–L3317) -/

@[expose] public section

open scoped ContDiff
open MeasureTheory
open scoped ENNReal NNReal Matrix

namespace SigmaModel

noncomputable section

/-- p.spin.div/ii, L3308–L3317. The constants `c'`, `C'` of the field precede the accuracy `M` and the
moment `p`, and the field `u` is one expression which contains neither: the finite inverse is taken to the
order `⌈b i⌉₊`, so that the same field serves all `M` and `p` once `b i` is large. The constant of the
error does not depend on `M` or `p` either (the print allows `C_{p,M}`). The thresholds may depend on
both (L3247). The first clause of p.spin.div is `SpinAuxPotentialBound`; the other clauses are carried as
for `SpinDivergenceTransfer.Stmt`. -/
def SpinDivergenceUniform.Stmt : Prop :=
  open Classical in
  ∀ (n : ℕ), 3 ≤ n → ∀ (φ : ℝ → ℝ), IsBump φ →
    ∀ (Agrid : ℕ → ℝ) (F : FormClass) (c₀ c C : ℝ), 0 < c → 0 < C →
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ), 0 < A →
    LocRegularRules K φ L Agrid A σpoly →
    ∀ (P Dlog H M₀ : ℝ), 1000 ≤ P → 2 ≤ H → 0 < M₀ →
    ∀ (a D₀ : ℝ) (d : ℕ), 1 ≤ a → 0 < D₀ →
    ∃ c' P₀ C' : ℝ, 0 < c' ∧ 0 < P₀ ∧ 0 < C' ∧ ∀ M : ℝ, 0 < M → ∀ p : ℝ≥0, 1 ≤ p →
    ∀ Pper ≥ P₀, ∃ b₀ : ℝ, 1 < b₀ ∧
    ∀ (N : ℕ) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (κ : ℕ → Lattice → ℝ) (G : ℕ → Lattice → Lattice → ℝ),
      let s : StepScales n := ⟨L, H, P, Dlog, N⟩
      SpinActionInput K s F κ σpoly A β b Y → (∀ k, IsForm F (κ k)) →
      IsFreeTower K.grid κ G → LocChordScales s L P Dlog H M₀ β b B →
      ∀ i : ℕ, i + 1 ≤ N → b₀ ≤ B (i + 1) →
      ∀ (t w : ℕ → ℕ) [∀ k, NeZero (t k)] [∀ k, NeZero (w k)],
      let X := rectChain t w
      X.IsAdmitted K.grid s A (i + 1) →
      LocMargin L N (i + 1) (t 0) (w 0) (B (i + 1)) Pper →
    let g := K.grid i
    let r := spinRadius a (b i)
    let X₀ := spinAux L r
    let σ := 1 + Real.log (B i)
    ∀ o : Lattice,
    let O₀ := g.index o
    let S := spinWindow o r
    let S' := spinWindow O₀ (spinOutputRadius a (b (i + 1)))
    ∀ (O : StepOps Lattice Lattice) (ε ε' : EdgeCoef),
      O.IsRegularStep g Agrid F c₀ c C (κ i) (G i) ε ε' →
    ∀ (R : (spinActionPatch σ 0 → Amb n) → ℝ), ContDiff ℝ ∞ R →
    (∀ (v : LocWord (spinActionPatch σ 0) n) (q : Config (spinActionPatch σ 0) n),
      v.IsUnit → v.length ≤ 6 → spinNoise (b i) ^ v.length *
        |Bg.rotWord v R (Bg.ambientConfig q)| ≤ D₀ * spinNoise (b i) ^ 6 * σ ^ d) →
    let U₀ := fun x q => spinActionMain K i σ (b i) (κ i) x q + spinActionTranslate R x q
    SpinScoreLe K X β b i U₀ p ((b i) ^ (-M - 4)) →
    let D := spinLevelLaw L K i O (κ i) (b i) σ c₀ R a
    ∀ (f : (S → Amb n) → ℝ) (Mf : ℝ) (m : S → ℝ),
      0 ≤ Mf → SpinCOne f →
      (∀ q : Config S n, |f (Bg.ambientConfig q)| ≤ Mf) →
      (∀ q : Config S n, ∀ y, 0 ≤ m y ∧ spinSiteDeriv f q y ≤ ENNReal.ofReal (m y)) →
    let T := X.per i
    let T' := X.per (i + 1)
    let f₀ := fun q => f (Bg.ambientConfig (spinRestrict T S q))
    let f₁ := fun q : Config (X₀.Grp 0) n =>
      f (fun x => q ((X₀.per 0).proj (x.1 - g.mat *ᵥ O₀)))
    let Q := fun V : Config (X.Grp (i + 1)) n =>
      if spinGood (b (i + 1)) 3 (spinRestrict T' S' V) then
        D.predict g f₁ (SpinAuxiliary.pullOutput (L := L) (r := r) T' O₀ V) else 0
    StronglyMeasurable Q ∧
    let u := fun q : Config (X.Grp i) n × Config (X.Grp (i + 1)) n =>
      spinTransferredField D g T T' o S' (b (i + 1)) f₁ ⌈b i⌉₊ q.1 q.2
    ∃ err : Config (X.Grp i) n × Config (X.Grp (i + 1)) n → ℝ,
      StronglyMeasurable u ∧
      SpinLpLe (X.spinJoint K.grid b β i) p err
        (C' * (b i) ^ (-M) * (Mf + sSup (insert 0 (Set.range m)))) ∧
      (∀ V, SpinWeakDivergence (X.locBelow K.grid b β i V)
        (fun q => u (q, V)) (fun q => f₀ q - Q V - err (q, V))) ∧
      ∀ q V x, (x ∉ (spinWindow o (6 * r)).image T.proj → u (q, V) x = 0) ∧
        ‖u (q, V) x‖ ≤ C' * spinNoise (b i) ^ 2 *
          ∑ y : S, Real.exp (-c' * T.dist x (T.proj y.1) / σ ^ 6) *
            spinDecay (T.dist x (T.proj y.1)) * m y

end

end SigmaModel
