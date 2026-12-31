module

public import SigmaModel.Statements.Bg.Oper.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# b.traceclass

The transfer operator is used through square summable eigenvalues only (design G12): every trace has
time at least two, and no trace class theory at power one is needed.

u.model.trace uses the cyclic integral for the partition function (L275–L284), `HSKernelCycle`.
x.s16.excess uses the power sums and real powers (L7115–L7119), at times at least two.
b.trace-powers and l.count.slope/continuation use the twisted trace at integer time and
the complex diagonal coefficients (L7163–L7191). u.s16.hs and u.s16.replace use kernel
representation and Hilbert–Schmidt pairing with the ground-state projection (L7282–L7305).
e.mass.one uses half-powers for the Cauchy–Schwarz pairing and traces of products with
a strip operator, including multiplication for one row (L6219–L6233).
e.point.tail uses the weighted double sum with two insertions and transverse translation
(L7813–L7834). b.jentzsch and u.s1415.topsimple use the eigenbasis and the trace
sum at fixed width (L6570–L6576).

The finite row measure is the product of sphUnif. Compactness and continuity come from the
row configuration space and the joining and within-row energies (L275–L278). Positivity comes
from the tensor expansion (L2779). Transverse translations preserve row area (L7163).
There is no estimate constant. For the basis step use Mathlib's compact self-adjoint theorem.
-/

@[expose] public section

open Filter MeasureTheory
open scoped InnerProductSpace BigOperators Topology

namespace SigmaModel.Bg

universe u v

/-- Eigenbasis coefficients of the positive complex power, with zero on the null space. -/
noncomputable def TraceClass.complexWeight (r : ℝ) (z : ℂ) : ℂ :=
  if r = 0 then 0 else (r : ℂ) ^ z

/-- Two-insertion diagonal expansion, expressed as one absolutely summable double series. -/
noncomputable def TraceClass.twoInsertion {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (e : HilbertBasis ι ℂ E) (ev : ι → ℝ) (a b : ℝ)
    (M N : E →L[ℂ] E) (ij : ι × ι) : ℂ :=
  (ev ij.1 ^ a : ℝ) * (ev ij.2 ^ b : ℝ) *
    star ⟪e ij.2, M (e ij.1)⟫_ℂ * ⟪e ij.2, N (e ij.1)⟫_ℂ

open TraceClass

/-- Eigenbasis of a positive compact operator, with nonnegative eigenvalues bounded by its norm. -/
def TraceClass.IsEigenbasis {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) (e : HilbertBasis ι ℂ E) (ev : ι → ℝ) : Prop :=
  ∀ i, ev i ∈ Set.Icc (0 : ℝ) ‖A‖ ∧ A (e i) = (ev i : ℂ) • e i

/-- A supplied family of nonnegative spectral powers, specified on a supplied basis. -/
def TraceClass.IsPowers {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (e : HilbertBasis ι ℂ E) (ev : ι → ℝ) (P : ℝ → E →L[ℂ] E) : Prop :=
  ∀ a : ℝ, 0 ≤ a → (P a).IsPositive ∧ ∀ i, P a (e i) = (ev i ^ a : ℝ) • e i

/-- Compact representation of the continuous row kernel for u.model.trace (L275–L284). -/
def TraceKernelOperator.Stmt : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (k : X × X → ℂ), Continuous k →
    (∃! A : OperatorL2 μ →L[ℂ] OperatorL2 μ, RepresentsKernel μ μ k A) ∧
    ∀ A, RepresentsKernel μ μ k A → IsCompactOperator A

/-- Positive compact eigenbasis for b.jentzsch and u.s1415.topsimple (L6570–L6576). -/
def TraceEigenbasis.Stmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E), IsCompactOperator A → A.IsPositive →
    ∃ (ι : Type u) (e : HilbertBasis ι ℂ E) (ev : ι → ℝ), IsEigenbasis A e ev

/-- Existence of the half-powers for e.mass.one and real powers for x.s16.excess
(L6219–L6233, L7115–L7119). -/
def TraceSpectralPowers.Stmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (ι : Type v) (e : HilbertBasis ι ℂ E) (ev : ι → ℝ),
    IsEigenbasis A e ev →
    ∃ P : ℝ → E →L[ℂ] E, IsPowers e ev P

/-- Integer and additive laws for the powers in e.mass.one and x.s16.excess
(L6219–L6233, L7115–L7119). -/
def TracePowerLaws.Stmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (ι : Type v) (e : HilbertBasis ι ℂ E) (ev : ι → ℝ)
    (P : ℝ → E →L[ℂ] E), IsEigenbasis A e ev → IsPowers e ev P →
    (∀ m : ℕ, P m = A ^ m) ∧
    (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → P (a + b) = P a * P b)

/-- Trace for real powers at least two, for x.s16.excess (L7115–L7119). -/
def TraceRealPowers.Stmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (ι : Type v) (e : HilbertBasis ι ℂ E) (ev : ι → ℝ)
    (P : ℝ → E →L[ℂ] E), IsEigenbasis A e ev → IsPowers e ev P →
    Summable (fun i => ev i ^ 2) →
    ∀ a : ℝ, 2 ≤ a → Summable (fun i => ev i ^ a) ∧
      traceInBasis e (P a) = (↑(∑' i, ev i ^ a) : ℂ)

/-- Kernel of the integer power for u.model.trace and u.s16.hs (L275–L284, L7282–L7286). -/
def TraceIteratedKernel.Stmt : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (k : X × X → ℂ), Continuous k →
    ∀ (A : OperatorL2 μ →L[ℂ] OperatorL2 μ), RepresentsKernel μ μ k A →
    ∀ m : ℕ, 1 ≤ m → Continuous (kernelPow μ k m) ∧
      MemLp (kernelPow μ k m) 2 (μ.prod μ) ∧
      RepresentsKernel μ μ (kernelPow μ k m) (A ^ m)

/-- The power sum for b.trace-powers and l.count.slope/continuation (L7163–L7170). -/
def TraceComplexPowers.Stmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (ι : Type v) (e : HilbertBasis ι ℂ E) (ev : ι → ℝ),
    IsEigenbasis A e ev →
    Summable (fun i => ev i ^ 2) →
    ∀ (U : E →L[ℂ] E) (z : ℂ), 2 ≤ z.re →
      let d := fun i => complexWeight (ev i) z * ⟪e i, U (e i)⟫_ℂ
      Summable d ∧ ‖∑' i, d i‖ ≤ ‖U‖ * ∑' i, ev i ^ z.re

/-- Traces of the powers at least two with a measure-preserving shift, for l.count.slope and
l.count.continuation (L7163–L7191). -/
def TraceTwistedPowers.Stmt : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (k : X × X → ℂ), Continuous k →
    ∀ (A : OperatorL2 μ →L[ℂ] OperatorL2 μ), RepresentsKernel μ μ k A →
    ∀ (ι : Type v) (e : HilbertBasis ι ℂ (OperatorL2 μ)),
    ∀ (σ : X ≃ᵐ X), MeasurePreserving σ μ μ →
      ∀ (U : OperatorL2 μ →L[ℂ] OperatorL2 μ),
      (∀ f, U f =ᵐ[μ] fun x => f (σ x)) →
      ∀ m : ℕ, 2 ≤ m →
        Summable (fun i => ⟪e i, (A ^ m * U) (e i)⟫_ℂ) ∧
        Integrable (fun x => kernelPow μ k m (x, σ.symm x)) μ ∧
        traceInBasis e (A ^ m * U) = ∫ x, kernelPow μ k m (x, σ.symm x) ∂μ

/-- Square summability of a bounded insertion between half-powers (L6230–L6233,
L7815–L7818). -/
def TraceWeightedHS.Stmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (ι : Type v) (e : HilbertBasis ι ℂ E) (ev : ι → ℝ)
    (P : ℝ → E →L[ℂ] E), IsEigenbasis A e ev → IsPowers e ev P →
    Summable (fun i => ev i ^ 2) →
    ∀ (b c : ℝ) (B : E →L[ℂ] E), 0 ≤ b → 0 ≤ c → 1 ≤ b + c →
      Summable (fun i => ‖(P b * B * P c) (e i)‖ ^ 2)

/-- The Hilbert–Schmidt half-power pairing for e.mass.one (L6225–L6233). -/
def TraceHalfPowers.Stmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (ι : Type v) (e : HilbertBasis ι ℂ E) (ev : ι → ℝ)
    (P : ℝ → E →L[ℂ] E), IsEigenbasis A e ev → IsPowers e ev P →
    Summable (fun i => ev i ^ 2) →
    ∀ (a b c : ℝ) (B : E →L[ℂ] E),
      1 ≤ a → 0 ≤ b → 0 ≤ c → 1 ≤ b + c →
      let Q := P b * B * P c
      Summable (fun i => ‖P a (e i)‖ ^ 2) ∧
      Summable (fun i => ‖Q (e i)‖ ^ 2) ∧
      Summable (fun i => ⟪P a (e i), Q (e i)⟫_ℂ) ∧
      Summable (fun i => ⟪e i, (P (a + b + c) * B) (e i)⟫_ℂ) ∧
      traceInBasis e (P (a + b + c) * B) = hsPair e (P a) Q ∧
      ‖traceInBasis e (P (a + b + c) * B)‖ ^ 2 ≤ hsNormSq e (P a) * hsNormSq e Q

/-- Absolute summability and double spectral expansion for e.point.tail (L7813–L7818). -/
def TraceTwoInsertion.Stmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (ι : Type v) (e : HilbertBasis ι ℂ E) (ev : ι → ℝ)
    (P : ℝ → E →L[ℂ] E), IsEigenbasis A e ev → IsPowers e ev P →
    Summable (fun i => ev i ^ 2) →
    ∀ (a b : ℝ) (M N : E →L[ℂ] E),
      0 ≤ a → 0 ≤ b → 2 ≤ a + b →
      let C := P a * M.adjoint * P b * N
      Summable (fun i => ⟪e i, C (e i)⟫_ℂ) ∧
      Summable (twoInsertion e ev a b M N) ∧
      traceInBasis e C = ∑' ij, twoInsertion e ev a b M N ij

/-- Cyclicity for the products at L6230–L6233 and L7815–L7818. -/
def TraceInsertionCyclicity.Stmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (ι : Type v) (e : HilbertBasis ι ℂ E) (ev : ι → ℝ)
    (P : ℝ → E →L[ℂ] E), IsEigenbasis A e ev → IsPowers e ev P →
    Summable (fun i => ev i ^ 2) →
    ∀ (a b : ℝ) (M N : E →L[ℂ] E),
      0 ≤ a → 0 ≤ b → 2 ≤ a + b →
      let C := P a * M.adjoint * P b * N
      traceInBasis e C = traceInBasis e (P b * N * P a * M.adjoint)

/-- The Hilbert–Schmidt pairing and its Cauchy–Schwarz bound for e.point.tail
(L7813–L7818). -/
def TraceInsertionPairing.Stmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (ι : Type v) (e : HilbertBasis ι ℂ E) (ev : ι → ℝ)
    (P : ℝ → E →L[ℂ] E), IsEigenbasis A e ev → IsPowers e ev P →
    Summable (fun i => ev i ^ 2) →
    ∀ (a b : ℝ) (M N : E →L[ℂ] E),
      0 ≤ a → 0 ≤ b → 2 ≤ a + b →
      let B := fun Q => P (b / 2) * Q * P (a / 2)
      let C := P a * M.adjoint * P b * N
      Summable (fun i => ‖B M (e i)‖ ^ 2) ∧
      Summable (fun i => ‖B N (e i)‖ ^ 2) ∧
      Summable (fun i => ⟪B M (e i), B N (e i)⟫_ℂ) ∧
      traceInBasis e C = hsPair e (B M) (B N) ∧
      ‖traceInBasis e C‖ ^ 2 ≤ hsNormSq e (B M) * hsNormSq e (B N)

/-- Square summability of the eigenvalues of a square-integrable kernel (L2779). -/
def HSEigenvalues.Stmt : Prop :=
  ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (k : X × X → ℂ), MemLp k 2 (μ.prod μ) →
    ∀ (A : OperatorL2 μ →L[ℂ] OperatorL2 μ), RepresentsKernel μ μ k A →
    ∀ (ι : Type v) (e : HilbertBasis ι ℂ (OperatorL2 μ)) (ev : ι → ℝ), IsEigenbasis A e ev →
      Summable (fun i => ev i ^ 2) ∧ ∑' i, ev i ^ 2 = ∫ p, ‖k p‖ ^ 2 ∂μ.prod μ

/-- Trace with two bounded insertions as a kernel integral, for e.mass.one, u.s1415.topsimple and
e.point.tail (L6219–L6233, L6561–L6578, L7813–L7818). -/
def HSInsertionKernel.Stmt : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (k : X × X → ℂ), Continuous k →
    ∀ (A : OperatorL2 μ →L[ℂ] OperatorL2 μ), RepresentsKernel μ μ k A →
    ∀ (V W : X → ℂ) (C : ℝ), Measurable V → Measurable W → (∀ x, ‖V x‖ ≤ C) → (∀ x, ‖W x‖ ≤ C) →
    ∀ (MV MW : OperatorL2 μ →L[ℂ] OperatorL2 μ),
      (∀ f, MV f =ᵐ[μ] fun x => V x * f x) → (∀ f, MW f =ᵐ[μ] fun x => W x * f x) →
    ∀ (ι : Type v) (e : HilbertBasis ι ℂ (OperatorL2 μ)) (a b : ℕ), 1 ≤ a → 1 ≤ b →
      Summable (fun i => ⟪e i, (MV * A ^ a * MW * A ^ b) (e i)⟫_ℂ) ∧
      Integrable (fun p : X × X => V p.1 * kernelPow μ k a p * W p.2 * kernelPow μ k b (p.2, p.1))
        (μ.prod μ) ∧
      traceInBasis e (MV * A ^ a * MW * A ^ b) =
        ∫ p, V p.1 * kernelPow μ k a p * W p.2 * kernelPow μ k b (p.2, p.1) ∂μ.prod μ

end SigmaModel.Bg
