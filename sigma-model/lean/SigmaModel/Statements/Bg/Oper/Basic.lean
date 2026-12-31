module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# b.hilbert-residual, b.spec, b.hs-trace, b.traceclass, b.jentzsch

Shared graph, kernel and spectral-sum formulas.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg

/-- Adjoint relation of a graph, using the paper's inner product convention (L217). -/
def GraphAdjoint {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (G : Submodule 𝕜 (WithLp 2 (E × F))) (t : F) (z : E) : Prop :=
  ∀ w ∈ G, ⟪z, w.fst⟫_𝕜 = ⟪t, w.snd⟫_𝕜

/-- Weak equation for a shifted inverse with shift parameter s. -/
def SolvesGraphForm {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (G : Submodule 𝕜 (WithLp 2 (E × F))) (s : ℝ) (f : E)
    (u : WithLp 2 (E × F)) : Prop :=
  u ∈ G ∧ ∀ v ∈ G, ⟪u.fst, v.fst⟫_𝕜 + (s : 𝕜) * ⟪u.snd, v.snd⟫_𝕜 = ⟪f, v.fst⟫_𝕜

/-- Complex L² with the measure displayed. -/
noncomputable abbrev OperatorL2 {X : Type*} [MeasurableSpace X] (μ : Measure X) := Lp ℂ 2 μ

/-- Weak identification of a bounded map with its integral kernel. -/
def RepresentsKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (k : X × Y → ℂ)
    (A : OperatorL2 ν →L[ℂ] OperatorL2 μ) : Prop :=
  ∀ f : OperatorL2 ν, ∀ᵐ x ∂μ,
    Integrable (fun y => k (x, y) * f y) ν ∧ A f x = ∫ y, k (x, y) * f y ∂ν

/-- Kernel product, to be read where the section integral is integrable. -/
noncomputable def kernelComp {X Y Z : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (k : X × Y → ℂ) (l : Y × Z → ℂ) (xz : X × Z) : ℂ :=
  ∫ y, k (xz.1, y) * l (y, xz.2) ∂ν

/-- Adjoint kernel. -/
def kernelAdjoint {X Y : Type*} (k : X × Y → ℂ) (yx : Y × X) : ℂ :=
  star (k (yx.2, yx.1))

/-- Iterated kernel for positive integer time. The zero branch is a convention. -/
noncomputable def kernelPow {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (k : X × X → ℂ) : ℕ → X × X → ℂ
  | 0 => 0
  | 1 => k
  | j + 2 => kernelComp μ (kernelPow μ k (j + 1)) k

/-- Hilbert–Schmidt pairing in a supplied orthonormal basis. -/
noncomputable def hsPair {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (e : HilbertBasis ι ℂ E) (A B : E →L[ℂ] F) : ℂ :=
  ∑' i, ⟪A (e i), B (e i)⟫_ℂ

/-- Square of the Hilbert–Schmidt norm in a supplied orthonormal basis. -/
noncomputable def hsNormSq {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (e : HilbertBasis ι ℂ E) (A : E →L[ℂ] F) : ℝ :=
  ∑' i, ‖A (e i)‖ ^ 2

/-- Diagonal operator trace in a supplied basis, used with absolute summability. -/
noncomputable def traceInBasis {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (e : HilbertBasis ι ℂ E) (A : E →L[ℂ] E) : ℂ :=
  ∑' i, ⟪e i, A (e i)⟫_ℂ

/-- The successor in the cyclic ordering of a nonempty finite list. -/
def cycleNext {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

end SigmaModel.Bg
