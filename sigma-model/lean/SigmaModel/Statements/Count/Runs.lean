module

public import SigmaModel.Statements.Count.Continuity
public import SigmaModel.Statements.Count.Rotation

/-! # The observation runs for p.count.rotation/terminal (L7060, L7094–L7108) -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

/-- The common periods when `j` observations are left (L7060). These sites are
independent of the temperature. -/
abbrev CountRemaining (L : ℕ) (D : Matrix (Fin 2) (Fin 2) ℤ) (j : ℕ) :=
  Lattice ⧸ Bg.periodLattice (((L : ℤ) ^ j) • D)

/-- L7094–L7099. The error at a fixed remaining depth is the normalized difference of
the two actual lists. The real reading is used with the finiteness assertion in
`CountRotationTerminal`. -/
noncomputable def countRemainingError {n : ℕ} {L : ℕ} {D : Matrix (Fin 2) (Fin 2) ℤ}
    {j : ℕ} (H P Dlog : ℝ) (a b : CountRemainder n (CountRemaining L D j)) : ℝ≥0∞ :=
  (a - b).atLevel (Periods.ofSubgroup _) (⟨L, H, P, Dlog, j⟩ : StepScales n) 0 7 32

/-- The compatible finite site instances for the fixed-depth comparison (L7060). -/
@[instance_reducible] noncomputable def remainingFintype (L : ℕ) (D : Matrix (Fin 2) (Fin 2) ℤ)
    (hL : 0 < L) (hD : D.det ≠ 0) (j : ℕ) : Fintype (CountRemaining L D j) :=
  @Fintype.ofFinite _ (countPeriodFinite _ (by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (by exact_mod_cast hL.ne'))) hD))

/-- The torus when `j` observations are left. -/
noncomputable abbrev remainingPeriods (L : ℕ) (D : Matrix (Fin 2) (Fin 2) ℤ) (j : ℕ) :
    Periods (CountRemaining L D j) := Periods.ofSubgroup _

/-- The lists `e j` with `j < N` observations left (level `N - j ≥ 1`) are those of the rule `all`
with the strengths `b`, admitted with eight derivatives and exponent 64 (L7060, L7094-L7099). -/
structure CountRun {n : ℕ} (all : CountUpdateAll n) (T : CountTower) (𝒞 : StepClass)
    (s : StepScales n) (D : Matrix (Fin 2) (Fin 2) ℤ) (W Kc w : ℝ) (b : ℕ → ℝ)
    (e : (j : ℕ) → CountRemainder n (CountRemaining s.L D j)) : Prop where
  admitted : ∀ j < s.N, (e j).Admitted (remainingPeriods s.L D j) T.formal.sym s (s.N - j) 8 64 2
    ((s.L : ℝ) ^ j * w)
  step : ∀ j, j + 1 < s.N →
    let i := s.N - (j + 1)
    let v := all _ _ (T.stepData 𝒞 s i (b i) W Kc) (remainingPeriods s.L D (j + 1))
      (remainingPeriods s.L D j) (e (j + 1))
    e j = v.remainder ∧ v.strength = b (i + 1)

/-- The period geometry used by the actual runs, from `CountCommonIndices` and scaling the
shortest length by `L^j` (L6899–L6911, L7060).
The input length is exactly `L` times the output length. -/
def CountRunPeriods {n : ℕ} (φ : ℝ → ℝ) (L : ℕ) (H C₀ : ℝ)
    (D : Matrix (Fin 2) (Fin 2) ℤ) (w : ℝ) : Prop :=
  ∀ j, (remainingPeriods L D j).Long ((L : ℝ) ^ j * w) ∧
    C₀ * stepM n L H j ≤ (L : ℝ) ^ j * w ∧
    Periods.IsCoarse (ordinaryGrid φ L) (remainingPeriods L D (j + 1))
      (remainingPeriods L D j)

/-- Increasing the margin preserves all period requirements (L6899). -/
theorem CountRunPeriods.mono {n : ℕ} {φ : ℝ → ℝ} {L : ℕ} {H C C' : ℝ}
    {D : Matrix (Fin 2) (Fin 2) ℤ} {w : ℝ} (hC : C ≤ C')
    (h : CountRunPeriods (n := n) φ L H C' D w) : CountRunPeriods (n := n) φ L H C D w := fun j =>
  ⟨(h j).1, (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)).trans (h j).2.1, (h j).2.2⟩

/-- The two runs use the same strengths and their terminal masses have the same volume
factor (L7060, L7108). Each list satisfies the separate smooth and cover bounds. -/
structure CountRunPair {n : ℕ} (all : CountUpdateAll n) (T V : CountTower) (𝒞 : StepClass)
    (s : StepScales n) (D : Matrix (Fin 2) (Fin 2) ℤ) (hD : D.det ≠ 0) (hL : 0 < s.L)
    (β W Kc w : ℝ) (b b' : ℕ → ℝ)
    (p q : (j : ℕ) → CountRemainder n (CountRemaining s.L D j)) : Prop where
  plus : CountRun all T 𝒞 s D W Kc w b p
  minus : CountRun all V 𝒞 s D W Kc w b' q
  strength : ∀ i ≤ s.N, s.InRange i (b i) ∧ b i = b' i
  bound : ∀ j < s.N, countRemainingError s.H s.P s.D (p j) (q j) ≤ 4
  terminal :
    letI := remainingFintype s.L D hL hD 0
    let U := remainingPeriods s.L D 0
    let f := (p 0).density U (T.rules 𝒞) s.N (b s.N) (s.u s.N)
    let f' := (q 0).density U (V.rules 𝒞) s.N (b s.N) (s.u s.N)
    (∀ x, (f x).im = 0 ∧ (f' x).im = 0 ∧ 0 ≤ (f x).re ∧ 0 ≤ (f' x).re) ∧
    Integrable (fun x => (f x).re) (productUnif _ n) ∧
    Integrable (fun x => (f' x).re) (productUnif _ n) ∧
    0 < (∫ x, (f x).re ∂productUnif _ n) ∧
    0 < (∫ x, (f' x).re ∂productUnif _ n) ∧
    0 < countInclinedPartition .plus n β (s.L ^ s.N) D (pow_pos hL _) hD ∧
    0 < countInclinedPartition .minus n β (s.L ^ s.N) D (pow_pos hL _) hD ∧
    ∃ c : ℝ,
      Real.log (countInclinedPartition .plus n β (s.L ^ s.N) D (pow_pos hL _) hD) =
        c + Real.log (∫ x, (f x).re ∂productUnif _ n) ∧
      Real.log (countInclinedPartition .minus n β (s.L ^ s.N) D (pow_pos hL _) hD) =
        c + Real.log (∫ x, (f' x).re ∂productUnif _ n)

/-- Split a real regular density into folded bulk and period lists (L6891–L6911).
Use zero folded lists and put the supplied torus families in the period lists.
The regular density supplies measurability, absolute convergence and agreement on small
supports. Amplitude one suffices for this split, and we use the run's amplitude two. -/
def CountFoldedInput.Stmt : Prop :=
  ∀ {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (U : Periods G) (K : StepRules) (s : StepScales n) (i : ℕ) (b w : ℝ),
    0 < s.δ i → 0 < s.ω i → 3 ≤ w → U.Long w →
    ∀ (Y : BulkPart ℝ n) (f : Config G n → ℝ), K.BulkAt s i Y →
      K.DensityAt s i b Y U w f →
      ∃ e : CountRemainder n G, e.IsReal ∧ e.Admitted U K.sym s i 8 64 2 w ∧
        (∀ o P E x, e.bulkSmooth o P E x = (Y.smooth o P E x : ℂ)) ∧
        (∀ P E x, e.bulkCover P E x = (Y.cover P E x : ℂ)) ∧
        ∀ x, (f x : ℂ) =
          (Real.exp (Y.vol * Fintype.card G) : ℂ) * e.density U K i b (s.u i) x

/-- Parameters of a run, fixed before the terminal lattice and the temperature (L7060). -/
def CountRunParameters
    (Q : ∀ n L, 2 ≤ L → (ℝ → ℝ) → StepClass → CountTower → CountTower →
      CountUpdateAll n → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ φ, IsBump φ → ∀ 𝒞 : StepClass, 𝒞.IsValid →
    ∀ (L : ℕ) (hL : 2 ≤ L), Even L →
    ∀ (T V : CountTower), T.IsRegular .plus φ n L 𝒞 → V.IsRegular .minus φ n L 𝒞 →
    ∀ (σ : ℕ → ℕ → ℝ) (C : ℝ), 3 ≤ C →
      (∀ i, CoefBound (T.formal.poly i) σ C ∧ CoefBound (V.formal.poly i) σ C) →
    ∀ (all : CountUpdateAll n) (e v : Amb n) (h : IsFrame e v), all.UsesRestoration h →
    ∀ H P Dlog W Kc C₀ : ℝ, 1 < H → 3 ≤ C₀ →
    CountRestores all T V 𝒞 φ L H P Dlog W Kc C₀ →
    Q n L hL φ 𝒞 T V all H P Dlog W Kc C₀ C

/-- Run inputs at fixed periods and scales (L7060, L7094). -/
def CountRunData {n L : ℕ} (_hL : 2 ≤ L) (φ : ℝ → ℝ) (𝒞 : StepClass)
    (T V : CountTower) (H P Dlog C₀ C : ℝ) (Q : ∀ (_N : ℕ)
      (D : Matrix (Fin 2) (Fin 2) ℤ), D.det ≠ 0 → ℝ → ℝ →
      (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → BulkPart ℝ n) → (ℕ → BulkPart ℝ n) → Prop) : Prop :=
  ∀ (D : Matrix (Fin 2) (Fin 2) ℤ) (hD : D.det ≠ 0) (w : ℝ),
    3 ≤ w → (Periods.ofSubgroup (Bg.periodLattice D)).Long w →
    CountRunPeriods (n := n) φ L H (max C₀ C) D w →
    ∀ β : ℝ, H ≤ β →
      let N := gridTop n L H β
      let s : StepScales n := ⟨L, H, P, Dlog, N⟩
      1 ≤ N → ∀ (b b' : ℕ → ℝ) (Y Y' : ℕ → BulkPart ℝ n), b 0 = β → b' 0 = β →
      (∀ i ≤ N, s.InRange i (b i) ∧ b i = b' i ∧ (Y i).vol = (Y' i).vol) →
      (∀ j ≤ N, (T.rules 𝒞).HasPrefix s C β b Y j ∧
        (V.rules 𝒞).HasPrefix s C β b' Y' j) →
      Q N D hD w β b b' Y Y'

/-- Common long periods at every remaining depth (L6899, L7060).
Use scaling of the shortest length and the bounded supremum of `M_j / L^j`. -/
def CountRunGeometry.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → ∀ φ, IsBump φ → ∀ H C : ℝ, 1 < H → 3 ≤ C →
    ∃ w : ℝ, 3 ≤ w ∧ ∀ (D : Matrix (Fin 2) (Fin 2) ℤ),
      D.det ≠ 0 → (Periods.ofSubgroup (Bg.periodLattice D)).Long w →
      CountRunPeriods (n := n) φ L H C D w

/-- The literal torus at any positive level of the period chain (L6652). -/
theorem countRunLevelSites {L N i : ℕ} (g : CountGridKind) (φ : ℝ → ℝ)
    (D : Matrix (Fin 2) (Fin 2) ℤ) (hL : 0 < L) (hD : D.det ≠ 0) (hi : 0 < i) :
    (countLatticeChain g φ L N D hL hD).Grp i = CountRemaining L D (N - i) := by
  cases i with
  | zero => omega
  | succ i => rfl

/-- Identify one restored density with the literal observations (L6944, L7108). -/
def CountRunObserved {n : ℕ} (g : CountGridKind) (φ : ℝ → ℝ) (T : CountTower) (𝒞 : StepClass)
    (s : StepScales n) (D : Matrix (Fin 2) (Fin 2) ℤ) (hD : D.det ≠ 0) (hL : 0 < s.L)
    (β : ℝ) (b : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
    (a : (j : ℕ) → CountRemainder n (CountRemaining s.L D j)) : Prop :=
  ∀ (j : ℕ) (hj : j < s.N), let i := s.N - j
    let X := countLatticeChain g φ s.L s.N D hL hD
    letI := remainingFintype s.L D hL hD j
    have hsite : X.Grp i = CountRemaining s.L D j := by
      have hi : 0 < s.N - j := by omega
      exact (countRunLevelSites (N := s.N) g φ D hL hD hi).trans
        (congrArg (CountRemaining s.L D) (Nat.sub_sub_self hj.le))
    ∀ q : Config (CountRemaining s.L D j) n,
      (X.observed (𝕜 := ℝ) (T.rules 𝒞).grid b (X.gibbs β) i (q ∘ cast hsite) : ℂ) =
        (Real.exp ((Y i).vol * Fintype.card (CountRemaining s.L D j)) : ℂ) *
          (a j).density (remainingPeriods s.L D j) (T.rules 𝒞) i (b i) (s.u i) q

/-- Start from the first prefix using `CountFoldedInput` and iterate the real restoration.
Use intrinsic recovery on large squares and bulk coherence to identify the restored strength
and volume at each step (L6944, L7060, L7094–L7099). The guard uses the positive real part
of the restored strength. -/
def CountRunRecursion.Stmt : Prop :=
  CountRunParameters fun n L hL φ 𝒞 T V all H P Dlog W Kc C₀ C =>
    CountRunData (n := n) hL φ 𝒞 T V H P Dlog C₀ C fun N D hD w β b b' Y Y' =>
      let s : StepScales n := ⟨L, H, P, Dlog, N⟩
      ∃ p q : (j : ℕ) → CountRemainder n (CountRemaining L D j),
        CountRun all T 𝒞 s D W Kc w b p ∧ CountRun all V 𝒞 s D W Kc w b' q ∧
        CountRunObserved .plus φ T 𝒞 s D hD (zero_lt_two.trans_le hL) β b Y p ∧
        CountRunObserved .minus φ V 𝒞 s D hD (zero_lt_two.trans_le hL) β b' Y' q

/-- Apply `ObserveMass` along the literal chains and use the common terminal volume
(L7108). The observed real densities are nonnegative by positivity of the original weight
and the observation kernel. -/
def CountRunMassIdentity.Stmt : Prop :=
  CountRunParameters fun n L hL φ 𝒞 T V _ H P Dlog _ _ C₀ C =>
    CountRunData (n := n) hL φ 𝒞 T V H P Dlog C₀ C fun N D hD _ β b b' Y Y' =>
    let s : StepScales n := ⟨L, H, P, Dlog, N⟩
    ∀ p q : (j : ℕ) → CountRemainder n (CountRemaining L D j),
      CountRunObserved .plus φ T 𝒞 s D hD (zero_lt_two.trans_le hL) β b Y p →
      CountRunObserved .minus φ V 𝒞 s D hD (zero_lt_two.trans_le hL) β b' Y' q →
      letI := remainingFintype L D (zero_lt_two.trans_le hL) hD 0
      let U := remainingPeriods L D 0
      let f := (p 0).density U (T.rules 𝒞) s.N (b s.N) (s.u s.N)
      let f' := (q 0).density U (V.rules 𝒞) s.N (b s.N) (s.u s.N)
      (∀ x, (f x).im = 0 ∧ (f' x).im = 0 ∧ 0 ≤ (f x).re ∧ 0 ≤ (f' x).re) ∧
      Integrable (fun x => (f x).re) (productUnif _ n) ∧
      Integrable (fun x => (f' x).re) (productUnif _ n) ∧
      0 < (∫ x, (f x).re ∂productUnif _ n) ∧
      0 < (∫ x, (f' x).re ∂productUnif _ n) ∧
      0 < countInclinedPartition .plus n β (L ^ s.N) D (pow_pos (by omega) _) hD ∧
      0 < countInclinedPartition .minus n β (L ^ s.N) D (pow_pos (by omega) _) hD ∧
      ∃ c : ℝ,
        Real.log (countInclinedPartition .plus n β (L ^ s.N) D (pow_pos (by omega) _) hD) =
          c + Real.log (∫ x, (f x).re ∂productUnif _ n) ∧
        Real.log (countInclinedPartition .minus n β (L ^ s.N) D (pow_pos (by omega) _) hD) =
          c + Real.log (∫ x, (f' x).re ∂productUnif _ n)

/-- Difference of two real admitted lists of the runs (L6953–L6957, L7094).
Use the triangle inequalities for the smooth jets and the bounded signed weights. -/
def CountRunDistance.Stmt : Prop :=
  ∀ {n : ℕ} {G : Type} [AddCommGroup G] (U : Periods G) (s : StepScales n) (i : ℕ),
    0 < s.δ i → 0 < s.ω i →
    ∀ (w : ℝ) (a b : CountRemainder n G),
    a.Admitted U turnCodes s i 8 64 2 w → b.Admitted U turnCodes s i 8 64 2 w →
    (a - b).atLevel U s i 7 32 ≤ 4

/-- The actual two runs, their common strength, and the terminal mass comparison. -/
def CountRuns.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ φ, IsBump φ → ∀ 𝒞 : StepClass, 𝒞.IsValid →
    ∀ (L : ℕ) (hL : 2 ≤ L), Even L →
    ∀ (T V : CountTower), T.IsRegular .plus φ n L 𝒞 → V.IsRegular .minus φ n L 𝒞 →
    ∀ (σ : ℕ → ℕ → ℝ) (C : ℝ), 3 ≤ C →
      (∀ i, CoefBound (T.formal.poly i) σ C ∧ CoefBound (V.formal.poly i) σ C) →
    ∀ (all : CountUpdateAll n) (e v : Amb n) (h : IsFrame e v), all.UsesRestoration h →
    ∀ H P Dlog W Kc C₀ : ℝ, 1 < H → 3 ≤ C₀ →
    CountRestores all T V 𝒞 φ L H P Dlog W Kc C₀ →
    ∃ w : ℝ, 3 ≤ w ∧ ∀ (D : Matrix (Fin 2) (Fin 2) ℤ) (hD : D.det ≠ 0),
    (Periods.ofSubgroup (Bg.periodLattice D)).Long w →
    CountRunPeriods (n := n) φ L H C₀ D w ∧
    ∀ β : ℝ, H ≤ β →
      let N := gridTop n L H β
      let s : StepScales n := ⟨L, H, P, Dlog, N⟩
      1 ≤ N → ∀ (b b' : ℕ → ℝ) (Y Y' : ℕ → BulkPart ℝ n), b 0 = β → b' 0 = β →
      (∀ i ≤ N, s.InRange i (b i) ∧ b i = b' i ∧ (Y i).vol = (Y' i).vol) →
      (∀ j ≤ N, (T.rules 𝒞).HasPrefix s C β b Y j ∧
        (V.rules 𝒞).HasPrefix s C β b' Y' j) →
      ∃ p q : (j : ℕ) → CountRemainder n (CountRemaining L D j),
        CountRunPair all T V 𝒞 s D hD (zero_lt_two.trans_le hL) β W Kc w b b' p q


end SigmaModel
