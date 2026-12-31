module

public import SigmaModel.Statements.Bg.Lp.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Real.Sqrt

/-!
# b.mixed-norm

`x.s1011.labels` defines the norms at L3849–L3854. `l.lift.copy`,
`l.lift.square/pred` and `e.lift.bands` supply Schur row and column bounds at
L4153–L4164 and L4184–L4211. For `l.lift.moments` the two chord factors
in L4121–L4127 have order `4u` and the offset tensor has order `2u`.
`t.pin.primitive/bounds` supplies the support and partner counts at L4699–L4707.
For alternating pairs one can apply the squared counting estimate to all ordered
pairs and multiply by one half.

`l.lift.square/sum` uses Young on the integer scale index at L4232–L4236.
`l.spin.errors/ii` supplies its summable lattice weight and ancestor masses at
L3562–L3567 and L3593–L3602. Young also applies to the period groups and the plane.
The mixed estimates use the orders, support counts and row and column bounds
supplied by the applications.

Schur proof to adapt from
the standard Schur test.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal

namespace SigmaModel.Bg.MixedNorm

/-- Square counting norm of the labelwise real `L^p` norms. -/
noncomputable def squareNorm {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι]
    [NormedAddCommGroup E] (μ : Measure Ω) (p : ℝ) (f : ι → Ω → E) : ℝ :=
  Real.sqrt (∑ i, lpNorm (f i) (ENNReal.ofReal p) μ ^ 2)

/-- Maximum of the labelwise real `L^p` norms, with value zero for no labels. -/
noncomputable def maxNorm {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι]
    [NormedAddCommGroup E] (μ : Measure Ω) (p : ℝ) (f : ι → Ω → E) : ℝ :=
  ((Finset.univ.sup fun i => (lpNorm (f i) (ENNReal.ofReal p) μ).toNNReal) : ℝ≥0)

/-- Minkowski for a finite sum of arrays. -/
def Counting : Prop :=
  ∀ (Ω ι κ E : Type) [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] (μ : Measure Ω) (p : ℝ) (f : κ → ι → Ω → E), 1 ≤ p →
    (∀ j i, MemLp (f j i) (ENNReal.ofReal p) μ) →
    squareNorm μ p (∑ j, f j) ≤ ∑ j, squareNorm μ p (f j)

/-- Only labels in `s` contribute to the squared count. -/
def SupportBound : Prop :=
  ∀ (Ω ι E : Type) [MeasurableSpace Ω] [Fintype ι] [NormedAddCommGroup E]
    (μ : Measure Ω) (p : ℝ) (f : ι → Ω → E) (s : Finset ι), 1 ≤ p →
    (∀ i, MemLp (f i) (ENNReal.ofReal p) μ) →
    (∀ i ∉ s, f i =ᵐ[μ] 0) →
    squareNorm μ p f ≤ Real.sqrt s.card * maxNorm μ p f

/-- Rectangular Schur estimate. Pointwise majorization also supplies the output moments. -/
def Schur : Prop :=
  ∀ (Ω ι κ E F : Type) [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [NormedAddCommGroup F] (μ : Measure Ω) (p : ℝ)
    (K : κ → ι → ℝ≥0) (f : ι → Ω → E) (g : κ → Ω → F) (a b : ℝ), 1 ≤ p →
    0 ≤ a → 0 ≤ b → (∀ i, MemLp (f i) (ENNReal.ofReal p) μ) →
    (∀ k, AEStronglyMeasurable (g k) μ) →
    (∀ k, ∀ᵐ ω ∂μ, ‖g k ω‖ ≤ ∑ i, (K k i : ℝ) * ‖f i ω‖) →
    (∀ k, (∑ i, (K k i : ℝ)) ≤ a) → (∀ i, (∑ k, (K k i : ℝ)) ≤ b) →
    (∀ k, MemLp (g k) (ENNReal.ofReal p) μ) ∧
      squareNorm μ p g ≤ Real.sqrt (a * b) * squareNorm μ p f

/-- Contraction over a finite list of partners, with both factors at order `2p`. -/
def PartnerBound : Prop :=
  ∀ (Ω ι κ : Type) [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    (μ : Measure Ω) (p : ℝ) (s : ι → Finset κ) (f : κ → Ω → ℝ)
    (c : ι → κ → Ω → ℝ), 1 ≤ p →
    (∀ j, MemLp (f j) (ENNReal.ofReal (2 * p)) μ) →
    (∀ i j, MemLp (c i j) (ENNReal.ofReal (2 * p)) μ) →
    let g := fun i ω => ∑ j ∈ s i, f j ω * c i j ω
    (∀ i, MemLp (g i) (ENNReal.ofReal p) μ) ∧
      ∀ i, lpNorm (g i) (ENNReal.ofReal p) μ ≤
        (s i).card * maxNorm μ (2 * p) f * maxNorm μ (2 * p) (c i)

/-- The two chord factors in L4125 are taken in square counting norm. -/
def ThreeFactorBound : Prop :=
  ∀ (Ω ι : Type) [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω)
    (p : ℝ) (f g h : ι → Ω → ℝ), 1 ≤ p →
    (∀ i, MemLp (f i) (ENNReal.ofReal (2 * p)) μ) →
    (∀ i, MemLp (g i) (ENNReal.ofReal (4 * p)) μ) →
    (∀ i, MemLp (h i) (ENNReal.ofReal (4 * p)) μ) →
    let s := fun ω => ∑ i, f i ω * g i ω * h i ω
    MemLp s (ENNReal.ofReal p) μ ∧
      lpNorm s (ENNReal.ofReal p) μ ≤
        maxNorm μ (2 * p) f * squareNorm μ (4 * p) g * squareNorm μ (4 * p) h

/-- Discrete Young, with absolute convergence of every convolution entry and square summability
of the output. The factor is the absolute sum of the input kernel. -/
def Young : Prop :=
  ∀ (ι : Type) [AddGroup ι] (k f : ι → ℝ),
    Summable (fun j => |k j|) → Summable (fun j => f j ^ 2) →
    let g := fun i => ∑' j, k j * f (-j + i)
    (∀ i, Summable (fun j => |k j * f (-j + i)|)) ∧
      Summable (fun i => g i ^ 2) ∧
      (∑' i, g i ^ 2) ≤ (∑' j, |k j|) ^ 2 * ∑' i, f i ^ 2

/-- Exact mass of the weight in L4236, with `a = L ^ ε'`. -/
def BandKernel : Prop :=
  ∀ a : ℝ, 1 < a →
    let k := fun z : ℤ => a⁻¹ ^ (z.natAbs - 1)
    Summable k ∧ (∑' z, k z) = 3 + 2 / (a - 1)

/-- Schur at the level of the norms. Each entry may carry its own random factor. -/
def SchurNorms : Prop :=
  ∀ (Ω ι κ F : Type) [MeasurableSpace Ω] [Fintype ι] [Fintype κ] [NormedAddCommGroup F]
    (μ : Measure Ω) (p : ℝ) (K : κ → ι → ℝ≥0) (c : ι → ℝ) (g : κ → Ω → F) (a b : ℝ),
    0 ≤ a → (∀ k, lpNorm (g k) (ENNReal.ofReal p) μ ≤ ∑ i, (K k i : ℝ) * c i) →
    (∀ k, (∑ i, (K k i : ℝ)) ≤ a) → (∀ i, (∑ k, (K k i : ℝ)) ≤ b) →
    squareNorm μ p g ≤ Real.sqrt (a * b) * Real.sqrt (∑ i, c i ^ 2)

def Stmt : Prop :=
  Counting ∧ SupportBound ∧ Schur ∧ SchurNorms ∧ PartnerBound ∧ ThreeFactorBound ∧ Young ∧ BandKernel

end SigmaModel.Bg.MixedNorm
