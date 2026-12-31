module

public import SigmaModel.Statements.Spin.Covariance

/-!
# Summing the variance over a prefix

u.s89.variance-sum (L3740–L3783) and the period-image estimate in
u.s89.planar-sum (L3785–L3788). The lower and upper ranges use distinct
estimates. The first ranges over many cells; the second uses zero mass.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

noncomputable section

/-- The size A² in L3662. -/
def spinArraySizeSq (L j : ℕ) (c : Lattice →₀ ℝ) : ℝ :=
  ((L : ℝ) ^ j) ^ 2 * c.sum (fun _ a => a ^ 2)

/-- Quadratic form of a real kernel on the support of the array. -/
def spinQuadratic (V : Lattice → Lattice → ℝ) (c : Lattice →₀ ℝ) : ℝ :=
  c.sum fun x a => c.sum fun y b => a * b * V x y

/-- The real spin vector combination in L3662. -/
def spinVarianceVector {n : ℕ} {G : Type} [AddCommGroup G] (T : Periods G)
    (c : Lattice →₀ ℝ) (q : Config G n) : Amb n :=
  c.sum fun x a => a • (q (T.proj x) : Amb n)

/-- L3761–L3772. The block mass square sum and the geometric count of
cells are used for the low levels. The coefficient error is uniform
in the cell count. Inputs: `SpinCovPointwise` and the stiffness spacing. -/
def SpinVarianceBelow.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L →
    ∀ (φ : ℝ → ℝ) (a K : ℝ), 0 < a → 0 < K →
    ∃ C : ℝ, 0 < C ∧
    ∀ (j R : ℕ) [NeZero R], L ^ j ∣ R →
    ∀ (B : ℝ), 1 ≤ B → ∀ (c : Lattice →₀ ℝ),
    c.support ⊆ spinDescendants (L ^ j) 0 none →
    ∀ (V E : ℕ → Lattice → Lattice → ℝ) (w : ℕ → Lattice → ℝ) (b : ℕ → ℝ),
      (∀ i < j, B / K ≤ b i) →
      (∀ i < j, ∀ x ∈ c.support, ∀ y ∈ c.support,
        let T := Periods.square (R / L ^ i) (R / L ^ i)
        let xᵢ := T.proj (ancestor (fun _ => ordinaryGrid φ L) 0 x i)
        let yᵢ := T.proj (ancestor (fun _ => ordinaryGrid φ L) 0 y i)
        let r := T.dist xᵢ yᵢ
        |V i x y| ≤ K * Real.exp (-a * r) ∧
        |E i x y| ≤ K / (B ^ 2 * (1 + r) ^ 2) ∧
        |w i x| ≤ K * (1 + (j - i : ℕ) : ℝ) ^ spinNu n 1 ∧
        |w i x * w i y / b i - 1 / B| ≤
          K * (1 + (j - i : ℕ) : ℝ) ^ (2 * spinNu n 1 + 1) / B ^ 2) →
      |∑ i ∈ Finset.range j, spinQuadratic (fun x y =>
        ((n : ℝ) - 1) * (w i x * w i y / b i - 1 / B) * V i x y +
          w i x * w i y * E i x y) c| ≤ C * spinArraySizeSq L j c / B ^ 2

/-- u.s89.variance-sum, L3774–L3783. Sum the common-centre errors above j
after applying `SpinSameAncestor` and `SpinCommonRows`. The finite upper
range is logarithmic. The geometric terms retain the zero-mass contraction. -/
def SpinVarianceAbove.Stmt : Prop :=
  ∀ (ρ K : ℝ), 0 < ρ → ρ < 1 → 0 < K → ∃ C : ℝ, 0 < C ∧
  ∀ (B A : ℝ), 1 ≤ B → 0 ≤ A → ∀ (m : ℕ), m ≤ ⌈K * Real.log B⌉₊ →
  ∀ err : ℕ → ℝ,
    (∀ h < m, |err h| ≤ K * A ^ 2 / B ^ 2 *
        (ρ ^ h + (Real.sqrt B)⁻¹ + (1 + (h : ℝ)) * ρ ^ (2 * h))) →
    |∑ h ∈ Finset.range m, err h| ≤ C * A ^ 2 / B ^ 2

/-- L3785–L3788. Period images of the Gaussian row covariances, before the
planar Fourier identity. Inputs: the exponential bounds of `TraceRows` and
`StepGrid.IsCovariance`, and the common divisor in the Loc margin. -/
def SpinVarianceImages.Stmt : Prop :=
  ∀ (φ : ℝ → ℝ) (L : ℕ), IsBump φ → 2 ≤ L →
    ∀ (A : ℕ → ℝ) (F : FormClass) (a K : ℝ), 0 < a → 0 < K →
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
    let g := fun _ => ordinaryGrid φ L
    ∀ (κ : ℕ → Lattice → ℝ) (P : ℕ → Lattice → Lattice → ℝ),
      (∀ i, (g i).IsRegular A ∧ IsForm F (κ i)) → IsFreeTower g κ P →
      (∀ i x, StarLe a (ancestor g 0 x i) (predChain g P 0 i x) K) →
      (∀ i, KernelLe (fun x y => euclNorm (x - y)) a (P i) K K) →
    ∀ (j m R : ℕ), j ≤ m → L ^ m ∣ R → 3 ≤ R → 2 * L ^ m ≤ R →
    ∀ x ∈ spinDescendants (L ^ j) 0 none, ∀ y ∈ spinDescendants (L ^ j) 0 none,
      (∑ i ∈ Finset.range m, |spinPeriodCov (Periods.square R R) g P i x y -
        spinPlanarCov g P i x y|) ≤ C * Real.exp (-c * ((R : ℝ) / (L : ℝ) ^ m))

/-- u.s89.variance-sum, L3740–L3783. The result stops at the finite periodized
Gaussian sum, leaving the planar identification separate. Inputs:
`SpinPrediction`, `SpinCovarianceErrors`, `SpinVarianceBelow`,
`SpinErrorSum`, `TraceRows` and `LocHistoryKernels`. The caller chooses a lower bound
on the depth exponent before the margin and stiffness threshold. -/
def SpinVarianceAccumulation.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
  ∀ F : FormClass, ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
  ∀ (K : StepRules) (σpoly : ℕ → ℕ → ℝ) (A P D H M₀ : ℝ), 0 < A →
  ∀ h₀ : ℝ, ∃ A' h P₀ : ℝ, 0 < A' ∧ 0 < h ∧ h₀ ≤ h ∧ 0 < P₀ ∧
  ∀ Pper ≥ P₀, ∃ b₀ : ℝ, 1 < b₀ ∧
  ∀ (N : ℕ) (β : ℝ) (b B : ℕ → ℝ) (Y₀ : ℕ → BulkPart ℝ n)
    (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ),
    let s : StepScales n := ⟨L, H, P, D, N⟩
    SpinMeanSetup φ K s A F σpoly β M₀ b B Y₀ κ C →
    ∀ (j R : ℕ) [NeZero R], j ≤ N → b₀ ≤ B j → 3 ≤ R →
    LocMargin L N j R R (B j) Pper →
    let m := j + ⌈h * Real.log (B j)⌉₊
    m ≤ N ∧ L ^ m ∣ R ∧
    ∀ (u : Lattice →₀ ℝ), u.sum (fun _ a => a) = 0 →
      u.support ⊆ spinDescendants (L ^ j) 0 none →
      let T := Periods.square R R
      let μ := torusLaw β R R n
      let v := fun q => ‖spinVarianceVector T u q‖ ^ 2
      let W := ∑ i ∈ Finset.range m, spinQuadratic (spinPeriodCov T K.grid C i) u
      Integrable v μ ∧
        |(spinAmplitude n 1 β (B j))⁻¹ ^ 2 * (∫ q, v q ∂μ) -
          ((n : ℝ) - 1) / B j * W| ≤ A' * spinArraySizeSq L j u / (B j) ^ 2

end

end SigmaModel

