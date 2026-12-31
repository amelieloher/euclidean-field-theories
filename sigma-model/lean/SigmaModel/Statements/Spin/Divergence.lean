module

public import SigmaModel.Defs.Spin.Divergence
public import SigmaModel.Statements.Spin.Action
public import SigmaModel.Statements.Spin.Chart
public import SigmaModel.Defs.Loc.Geometry

/-!
# Local prediction and its weak input divergence

p.spin.div/i and /ii (L3305–L3317, L3322–L3337, L3358–L3371),
L5194–L5210 and the corrected statement. Bounds use a single prescription of the local
action and the Gaussian inverse, with radius a times the canonical radius.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory
open scoped ENNReal NNReal Matrix

namespace SigmaModel

noncomputable section

/-- p.spin.div/i, L3306 and L3322–L3328. The calculation is deterministic on
the auxiliary torus. Inputs: `SpinActionSmoothing`, `StepOps.IsRegularStep`
and `Bg.SphereGraphChart`. The action remainder is tested only on its patch. -/
def SpinAuxPotentialBound.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (φ : ℝ → ℝ), IsBump φ →
    ∀ (A : ℕ → ℝ) (F : FormClass) (c₀ c C : ℝ), 0 < c → 0 < C → ∃ L₀ : ℕ, 3 ≤ L₀ ∧
    ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
    ∀ (σpoly : ℕ → ℕ → ℝ) (C_L : ℝ), 0 < C_L →
    ∀ (a K₁ : ℝ) (h : ℕ), 1 ≤ a → 0 < K₁ → ∃ (K b₀ : ℝ) (d : ℕ),
    0 < K ∧ 1 < b₀ ∧
    ∀ (b σ : ℝ), b₀ ≤ b → 1 + Real.log b / 2 ≤ σ → σ ≤ 2 * (1 + Real.log b) →
    let r := spinRadius a b
    let g := ordinaryGrid φ L
    let X := spinAux L r
    ∀ (O : StepOps Lattice Lattice) (κ : Lattice → ℝ) (C₀ : Lattice → Lattice → ℝ)
      (ε ε' : EdgeCoef), O.IsRegularStep g A F c₀ c C κ C₀ ε ε' →
    ∀ (R : StepRules) (i : ℕ), CoefBound (R.poly i) σpoly C_L →
    ∀ (f : (spinActionPatch σ 0 → Amb n) → ℝ), ContDiff ℝ ∞ f →
      (∀ (w : LocWord (spinActionPatch σ 0) n) (q : Config (spinActionPatch σ 0) n),
        w.IsUnit → w.length ≤ 6 →
        spinNoise b ^ w.length * |Bg.rotWord w f (Bg.ambientConfig q)| ≤
          K₁ * spinNoise b ^ 6 * σ ^ h) →
    let U := spinActionFold (X.per 0)
      (fun x q => spinActionMain R i σ b κ x q + spinActionTranslate f x q)

    let data : SpinAuxiliary L r n := ⟨b, σ, U, O.fold (X.per 0) (X.per 1), c₀⟩
    ∀ (e : Sph n) (w : X.Grp 1 × Fin n → ℝ), ‖w‖ ≤ K₁ * σ ^ 12 →
    ∀ (z : X.Grp 0 × Fin n → ℝ) (m : ℕ), m ≤ 4 →
      ‖iteratedFDeriv ℝ m (data.reducedPotential g e) (z, w)‖ ≤ K * spinNoise b ^ 2 * σ ^ d


/-- p.spin.div/ii, L3308–L3317, L3358–L3371. The lifted window must be injected by
the period projection. The output condition concerns the actual good output
window. The error and the same field for all tests have joint measurability.
Inputs: `SpinInverseLocality`, the finite weak Gaussian inverse, `SpinScoreLe`,
`LocHistoryKernels` and the chart tail from `LocWeightedChords.AtExponent` via
`LocPrefixExtension`. Its geometric margin is independent of the moment. -/
def SpinDivergenceTransfer.Stmt : Prop :=
  open Classical in
  ∀ (n : ℕ), 3 ≤ n → ∀ (φ : ℝ → ℝ), IsBump φ →
    ∀ (Agrid : ℕ → ℝ) (F : FormClass) (c₀ c C : ℝ), 0 < c → 0 < C →
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ), 0 < A →
    LocRegularRules K φ L Agrid A σpoly →
    ∀ (P Dlog H M₀ : ℝ), 1000 ≤ P → 2 ≤ H → 0 < M₀ →
    ∀ (M a D₀ : ℝ) (d : ℕ), 0 < M → 1 ≤ a → 0 < D₀ →
    ∃ c' P₀ : ℝ, 0 < c' ∧ 0 < P₀ ∧
    ∀ p : ℝ≥0, 1 ≤ p → ∃ C' : ℝ, 0 < C' ∧
    ∀ Pper ≥ P₀, ∃ (b₀ : ℝ) (J : ℕ), 1 < b₀ ∧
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
      spinTransferredField D g T T' o S' (b (i + 1)) f₁ J q.1 q.2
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

/-- p.spin.div/ii and l.spin.errors/i, L3310–L3317, L3557–L3561. At
square integrability the weak identity gives the fixed adjoint relation used
by the return estimate at L7519–L7522. The integrals in the fixed relation
are the sums of the site derivatives by tangency. -/
def SpinWeakToDivergence.Stmt : Prop :=
  ∀ {G : Type} [Fintype G] {n : ℕ} (μ : Measure (Config G n))
    (U : Config G n → G → Amb n) (f : Config G n → ℝ),
    SpinWeakDivergence μ U f → MemLp f 2 μ →
    (∀ x, MemLp (fun q => U q x) 2 μ) → IsDivergence μ U f

end

end SigmaModel

