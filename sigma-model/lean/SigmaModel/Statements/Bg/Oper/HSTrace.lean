module

public import SigmaModel.Statements.Bg.Oper.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# b.hs-trace

l.loc.rectangle/i uses log-convexity and submultiplicativity of the integer traces (L2770,
L2779). l.loc.tiles/i applies the trace bound twice, with J the strip with insertions
(L3229–L3234). The two variables of J may have different measures. In the Gaussian
factorisation the auxiliary measure need only be sigma finite. The kernel-square integrability
of J is supplied by the joining factors and bounded insertions at L3231.

The trace bound and Cauchy–Schwarz constant are both one.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace BigOperators

namespace SigmaModel.Bg

universe u v w

/-- Representation and uniqueness for square-integrable kernels (L2779, L3231). -/
def HSKernelOperator.Stmt : Prop :=
  ∀ (X : Type u) (Y : Type v) [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (k : X × Y → ℂ), MemLp k 2 (μ.prod ν) →
    ∃! A : OperatorL2 ν →L[ℂ] OperatorL2 μ, RepresentsKernel μ ν k A

/-- Compactness of the strip operator in l.loc.tiles/i (L3229–L3234). -/
def HSKernelCompact.Stmt : Prop :=
  ∀ (X : Type u) (Y : Type v) [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (k : X × Y → ℂ), MemLp k 2 (μ.prod ν) →
    ∀ A : OperatorL2 ν →L[ℂ] OperatorL2 μ, RepresentsKernel μ ν k A →
    IsCompactOperator A

/-- Reflection gives the adjoint kernel in l.loc.tiles/i (L3231–L3234). -/
def HSKernelAdjoint.Stmt : Prop :=
  ∀ (X : Type u) (Y : Type v) [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (k : X × Y → ℂ), MemLp k 2 (μ.prod ν) →
    ∀ A : OperatorL2 ν →L[ℂ] OperatorL2 μ, RepresentsKernel μ ν k A →
    RepresentsKernel ν μ (kernelAdjoint k) A.adjoint

/-- Composition of the strip kernels in l.loc.tiles/i (L3231–L3234). -/
def HSKernelProduct.Stmt : Prop :=
  ∀ (X : Type u) (Y : Type v) [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (k : X × Y → ℂ), MemLp k 2 (μ.prod ν) →
    ∀ A : OperatorL2 ν →L[ℂ] OperatorL2 μ, RepresentsKernel μ ν k A →
    ∀ (Z : Type w) [MeasurableSpace Z] (ξ : Measure Z) [SigmaFinite ξ]
      (l : Y × Z → ℂ) (B : OperatorL2 ξ →L[ℂ] OperatorL2 ν),
      MemLp l 2 (ν.prod ξ) → RepresentsKernel ν ξ l B →
      (∀ᵐ xz ∂μ.prod ξ, Integrable (fun y => k (xz.1, y) * l (y, xz.2)) ν) ∧
      MemLp (kernelComp ν k l) 2 (μ.prod ξ) ∧
      RepresentsKernel μ ξ (kernelComp ν k l) (A ∘L B)

/-- Integral Hilbert–Schmidt norm for l.loc.rectangle/i and l.loc.tiles/i (L2779, L3231). -/
def HSKernelNorm.Stmt : Prop :=
  ∀ (X : Type u) (Y : Type v) [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (k : X × Y → ℂ), MemLp k 2 (μ.prod ν) →
    ∀ A : OperatorL2 ν →L[ℂ] OperatorL2 μ, RepresentsKernel μ ν k A →
    ∀ (ι : Type w) (e : HilbertBasis ι ℂ (OperatorL2 ν)),
      Summable (fun i => ‖A (e i)‖ ^ 2) ∧
      hsNormSq e A = ∫ p, ‖k p‖ ^ 2 ∂μ.prod ν

/-- Kernel pairing and Cauchy–Schwarz with constant one (L3231–L3234, L7297–L7300). -/
def HSKernelPairing.Stmt : Prop :=
  ∀ (X : Type u) (Y : Type v) [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (k : X × Y → ℂ), MemLp k 2 (μ.prod ν) →
    ∀ A : OperatorL2 ν →L[ℂ] OperatorL2 μ, RepresentsKernel μ ν k A →
    ∀ (l : X × Y → ℂ) (B : OperatorL2 ν →L[ℂ] OperatorL2 μ),
      MemLp l 2 (μ.prod ν) → RepresentsKernel μ ν l B →
      ∀ (ι : Type w) (e : HilbertBasis ι ℂ (OperatorL2 ν)),
        Integrable (fun p => star (k p) * l p) (μ.prod ν) ∧
        Summable (fun i => ⟪A (e i), B (e i)⟫_ℂ) ∧
        hsPair e A B = ∫ p, star (k p) * l p ∂μ.prod ν ∧
        ‖hsPair e A B‖ ^ 2 ≤ hsNormSq e A * hsNormSq e B

/-- The Gram kernel of the strip joined to its reflection (L3231–L3234). -/
def HSGramKernel.Stmt : Prop :=
  ∀ (X : Type u) (Y : Type v) [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (k : X × Y → ℂ), MemLp k 2 (μ.prod ν) →
    ∀ A : OperatorL2 ν →L[ℂ] OperatorL2 μ, RepresentsKernel μ ν k A →
    let L := kernelComp ν k (kernelAdjoint k)
    let K := A ∘L A.adjoint
    MemLp L 2 (μ.prod μ) ∧ RepresentsKernel μ μ L K

/-- Summability and positivity of the integer Gram traces (L2779, L3231–L3234). -/
def HSGramTrace.Stmt : Prop :=
  ∀ (X : Type u) (Y : Type v) [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (k : X × Y → ℂ), MemLp k 2 (μ.prod ν) →
    ∀ A : OperatorL2 ν →L[ℂ] OperatorL2 μ, RepresentsKernel μ ν k A →
    let K := A ∘L A.adjoint
    ∀ (ι : Type w) (e : HilbertBasis ι ℂ (OperatorL2 μ)),
      let tr := fun m : ℕ => (traceInBasis e (K ^ m)).re
      ∀ m : ℕ, 1 ≤ m →
        Summable (fun i => ⟪e i, (K ^ m) (e i)⟫_ℂ) ∧ 0 ≤ tr m

/-- A cyclic product of square-integrable kernels at integer time at least two.
Used for the reflected strips at L3231–L3234. -/
def HSKernelCycle.Stmt : Prop :=
  ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (k : X × X → ℂ), MemLp k 2 (μ.prod μ) →
    ∀ (A : OperatorL2 μ →L[ℂ] OperatorL2 μ), RepresentsKernel μ μ k A →
    ∀ (ι : Type v) (e : HilbertBasis ι ℂ (OperatorL2 μ)) (m : ℕ), 2 ≤ m →
      let g := fun q : Fin m → X => ∏ i : Fin m, k (q i, q (cycleNext i))
      Integrable g (Measure.pi fun _ => μ) ∧
      Summable (fun i => ⟪e i, (A ^ m) (e i)⟫_ℂ) ∧
      traceInBasis e (A ^ m) = ∫ q, g q ∂Measure.pi (fun _ => μ)

/-- The cyclic integral of a strip Gram power, including the diagonal at one (L3231–L3234). -/
def HSGramCycle.Stmt : Prop :=
  ∀ (X : Type u) (Y : Type v) [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (k : X × Y → ℂ), MemLp k 2 (μ.prod ν) →
    ∀ A : OperatorL2 ν →L[ℂ] OperatorL2 μ, RepresentsKernel μ ν k A →
    let L := kernelComp ν k (kernelAdjoint k)
    let K := A ∘L A.adjoint
    ∀ (ι : Type w) (e : HilbertBasis ι ℂ (OperatorL2 μ)),
      ∀ m : ℕ, 1 ≤ m →
        let g := fun q : Fin m → X => ∏ i : Fin m, L (q i, q (cycleNext i))
        Integrable g (Measure.pi fun _ => μ) ∧
        traceInBasis e (K ^ m) = ∫ q, g q ∂Measure.pi (fun _ => μ)

/-- Log-convexity and submultiplicativity for l.loc.rectangle/i and l.loc.tiles/i
(L2770, L2779, L3231–L3234), with constant one. -/
def HSGramPowerBounds.Stmt : Prop :=
  ∀ (X : Type u) (Y : Type v) [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (k : X × Y → ℂ), MemLp k 2 (μ.prod ν) →
    ∀ A : OperatorL2 ν →L[ℂ] OperatorL2 μ, RepresentsKernel μ ν k A →
    let K := A ∘L A.adjoint
    ∀ (ι : Type w) (e : HilbertBasis ι ℂ (OperatorL2 μ)),
      let tr := fun m : ℕ => (traceInBasis e (K ^ m)).re
      (∀ m : ℕ, 1 ≤ m → tr (m + 1) ^ 2 ≤ tr m * tr (m + 2)) ∧
      (∀ m j : ℕ, 1 ≤ m → 1 ≤ j → tr (m * j) ≤ tr m ^ j)

end SigmaModel.Bg
