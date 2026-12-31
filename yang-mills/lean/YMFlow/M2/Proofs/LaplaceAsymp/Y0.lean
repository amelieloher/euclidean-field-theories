module

public import YMFlow.M2.Proofs.LaplaceAsymp.Hess0
public import YMFlow.M2.Proofs.LaplaceAsymp.Taylor
public import YMFlow.M2.Proofs.LaplaceAsymp.YsTaylor
public import YMFlow.M2.Proofs.LaplaceAsymp.GaussT
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import YMFlow.Defs.LocalTerms
public import YMFlow.M1.Defs.Nodes
public import YMFlow.Defs.Lattice
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Laws
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import YMFlow.Lib.SUChart.SUChart03
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Projection
public import YMFlow.M1.Defs.GaussStep
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YMFlow.M1.Statements.Gauss
public import YMFlow.Defs.Admissible
public import YMFlow.Paper.Defs.Perturbative
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.Resolvent.Resolvent08

/-!
# `Y₀(A, B) = ½⟨A - JB, M(A - JB)⟩ + P₀(B)` for `A` vanishing on the tree

The Hessian of `Φ(exp A, exp B)` at `0` (`Fphi_hess`) and (e.square) of Statement 4.9(vi), applied to
each component in the orthonormal basis of `𝔰𝔲(N)`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.LaplaceAsymp

open Matrix
open scoped RealInnerProductSpace

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The component of `u` along the `a`-th basis vector. -/
def cmp (u : Lie N) (a : LieIdx N) : ℝ := ⟪u, lieBasis N a⟫

theorem inner_eq_sum_cmp (u v : Lie N) : ⟪u, v⟫ = ∑ a, cmp u a * cmp v a := by
  rw [← (lieBasis N).sum_inner_mul_inner u v]
  exact Finset.sum_congr rfl fun a _ => by rw [cmp, cmp, real_inner_comm v]

theorem norm_sq_eq_sum_cmp (u : Lie N) : ‖u‖ ^ 2 = ∑ a, cmp u a ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_cmp]
  simp only [sq]

theorem cmp_sub (u v : Lie N) (a : LieIdx N) : cmp (u - v) a = cmp u a - cmp v a := by
  simp [cmp, inner_sub_left]

theorem cmp_sum {ι : Type} (s : Finset ι) (g : ι → Lie N) (a : LieIdx N) :
    cmp (∑ i ∈ s, g i) a = ∑ i ∈ s, cmp (g i) a := by
  simp [cmp, sum_inner]

theorem cmp_smul (t : ℝ) (u : Lie N) (a : LieIdx N) : cmp (t • u) a = t * cmp u a := by
  simp [cmp, real_inner_smul_left]

theorem sum_free {b : ℕ} {L : ℕ+} {R : Type} [AddCommMonoid R] (g : Link (Torus L) → R)
    (hg : ∀ e, inTreeT b e → g e = 0) : ∑ e, g e = ∑ f : FreeT b L, g f.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (inTreeT b) g]
  rw [Finset.sum_eq_zero fun e _ => hg e.1 e.2, zero_add]

/-- The square identity of Statement 4.9(vi) and the positivity of `M`, for the kernels of the class. -/
theorem exists_fl6 (K : Construction N ε) (hFl : Fluctuation.Stmt N ε K) (hc : 0 < c) (Cj : ℕ → ℝ)
    (C₂ : ℝ) : ∃ cM : ℝ, 0 < cM ∧ ∀ W : LocalTerms N c Cj, SecondDerivBounds W C₂ → ∀ Lc : ℕ+,
      (stepMatT K.params Lc (K.fineSide Lc) W.kernel).PosDef ∧
      (∀ D : FreeT K.params.b (K.fineSide Lc) → Lie N, cM * ∑ e, ‖D e‖ ^ 2 ≤
        ∑ e, ∑ e', stepMatT K.params Lc (K.fineSide Lc) W.kernel e e' * ⟪D e, D e'⟫) ∧
      ∀ (x : FreeT K.params.b (K.fineSide Lc) → ℝ) (B : Link (Torus Lc) → ℝ),
        x ⬝ᵥ (KMat K.params (K.fineSide Lc) W.kernel *ᵥ x) +
          (B - TbMat K.params Lc (K.fineSide Lc) *ᵥ x) ⬝ᵥ (B - TbMat K.params Lc (K.fineSide Lc) *ᵥ x) =
        (x - jFieldT K.params Lc (K.fineSide Lc) W.kernel B) ⬝ᵥ
            (stepMatT K.params Lc (K.fineSide Lc) W.kernel *ᵥ
              (x - jFieldT K.params Lc (K.fineSide Lc) W.kernel B)) +
          B ⬝ᵥ (Matrix.of (primeT K.params Lc (K.fineSide Lc) W.kernel) *ᵥ B) := by
  obtain ⟨cM, hcM, hlow⟩ := Lib.Resolvent.exists_stepMat_lower K hFl hc Cj C₂
  obtain ⟨η, hη, hη1, hcl⟩ := Lib.Resolvent.exists_class (N := N) hc Cj C₂
  obtain ⟨cF, CF, -, hB⟩ := hFl η (c / 2) hη hη1 (half_pos hc)
  refine ⟨cM, hcM, fun W hW Lc => ?_⟩
  have h6 := (hB W.kernel (hcl W hW)).2.2.2.2.2 Lc (K.fineSide Lc) rfl
  exact ⟨h6.1, hlow W hW Lc, h6.2.2.2.2.2.2.2.1⟩

/-- The Hessian of `Φ` at the flat field in the coordinates `A - JB`, for `A` vanishing on the tree. -/
theorem hess_square (K : Construction N ε) (Kk : Kern) (Lc : ℕ+)
    (hsq : ∀ (x : FreeT K.params.b (K.fineSide Lc) → ℝ) (B : Link (Torus Lc) → ℝ),
        x ⬝ᵥ (KMat K.params (K.fineSide Lc) Kk *ᵥ x) +
          (B - TbMat K.params Lc (K.fineSide Lc) *ᵥ x) ⬝ᵥ (B - TbMat K.params Lc (K.fineSide Lc) *ᵥ x) =
        (x - jFieldT K.params Lc (K.fineSide Lc) Kk B) ⬝ᵥ
            (stepMatT K.params Lc (K.fineSide Lc) Kk *ᵥ (x - jFieldT K.params Lc (K.fineSide Lc) Kk B)) +
          B ⬝ᵥ (Matrix.of (primeT K.params Lc (K.fineSide Lc) Kk) *ᵥ B))
    (A : Field (Torus (K.fineSide Lc)) (Lie N)) (hA : ∀ e, inTreeT K.b e → A e = 0)
    (B : Field (Torus Lc) (Lie N)) :
    ∑ e, ∑ e', perKern (K.fineSide Lc) (K.fineSide Lc) Kk e e' * ⟪A e, A e'⟫ +
        ∑ f, ‖B f - ∑ e, TbT K.params Lc (K.fineSide Lc) f e • A e‖ ^ 2 =
      qForm (stepMatT K.params Lc (K.fineSide Lc) Kk)
          (A - fun e => ∑ f, jmapT K.params Lc (K.fineSide Lc) Kk e f • B f) +
        ∑ f, ∑ f', primeT K.params Lc (K.fineSide Lc) Kk f f' * ⟪B f, B f'⟫ := by
  set xa : LieIdx N → FreeT K.params.b (K.fineSide Lc) → ℝ := fun a f => cmp (A f.1) a
  set Ba : LieIdx N → Link (Torus Lc) → ℝ := fun a g => cmp (B g) a
  have h1 : ∑ e, ∑ e', perKern (K.fineSide Lc) (K.fineSide Lc) Kk e e' * ⟪A e, A e'⟫ =
      ∑ a, xa a ⬝ᵥ (KMat K.params (K.fineSide Lc) Kk *ᵥ xa a) := by
    rw [sum_free (b := K.b) _ fun e he => Finset.sum_eq_zero fun e' _ => by rw [hA e he]; simp]
    rw [Finset.sum_congr rfl fun (f : FreeT K.b (K.fineSide Lc)) _ => sum_free (b := K.b)
      (fun e' => perKern (K.fineSide Lc) (K.fineSide Lc) Kk f.1 e' * ⟪A f.1, A e'⟫)
      fun e' he => by rw [hA e' he]; simp]
    simp only [inner_eq_sum_cmp, Finset.mul_sum, dotProduct, mulVec, KMat, xa]
    rw [Lib.Misc.triple_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun f _ =>
      Finset.sum_congr rfl fun f' _ => by ring
  have hT : ∀ g a, cmp (B g - ∑ e, TbT K.params Lc (K.fineSide Lc) g e • A e) a =
      (Ba a - TbMat K.params Lc (K.fineSide Lc) *ᵥ xa a) g := by
    intro g a
    rw [cmp_sub, cmp_sum, sum_free (b := K.b) _ fun e he => by rw [hA e he, smul_zero]; simp [cmp]]
    simp only [cmp_smul, Pi.sub_apply, mulVec, dotProduct, TbMat, Ba, xa]
    rfl
  have h2 : ∑ f, ‖B f - ∑ e, TbT K.params Lc (K.fineSide Lc) f e • A e‖ ^ 2 =
      ∑ a, (Ba a - TbMat K.params Lc (K.fineSide Lc) *ᵥ xa a) ⬝ᵥ
        (Ba a - TbMat K.params Lc (K.fineSide Lc) *ᵥ xa a) := by
    simp only [norm_sq_eq_sum_cmp, hT, dotProduct]
    rw [Finset.sum_comm]
    simp only [sq]
  have hJ : ∀ (f : FreeT K.params.b (K.fineSide Lc)) a,
      cmp ((A - fun e => ∑ f, jmapT K.params Lc (K.fineSide Lc) Kk e f • B f) f.1) a =
        (xa a - jFieldT K.params Lc (K.fineSide Lc) Kk (Ba a)) f := by
    intro f a
    simp only [Pi.sub_apply, cmp_sub, cmp_sum, cmp_smul, jFieldT, xa, Ba]
  have h3 : qForm (stepMatT K.params Lc (K.fineSide Lc) Kk)
      (A - fun e => ∑ f, jmapT K.params Lc (K.fineSide Lc) Kk e f • B f) =
      ∑ a, (xa a - jFieldT K.params Lc (K.fineSide Lc) Kk (Ba a)) ⬝ᵥ
        (stepMatT K.params Lc (K.fineSide Lc) Kk *ᵥ (xa a - jFieldT K.params Lc (K.fineSide Lc) Kk (Ba a))) := by
    simp only [qForm, inner_eq_sum_cmp, hJ, Finset.mul_sum, dotProduct, mulVec]
    rw [Lib.Misc.triple_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun f _ =>
      Finset.sum_congr rfl fun f' _ => by ring
  have h4 : ∑ f, ∑ f', primeT K.params Lc (K.fineSide Lc) Kk f f' * ⟪B f, B f'⟫ =
      ∑ a, Ba a ⬝ᵥ (Matrix.of (primeT K.params Lc (K.fineSide Lc) Kk) *ᵥ Ba a) := by
    simp only [inner_eq_sum_cmp, Finset.mul_sum, dotProduct, mulVec, Matrix.of_apply, Ba]
    rw [Lib.Misc.triple_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun f _ =>
      Finset.sum_congr rfl fun f' _ => by ring
  rw [h1, h2, h3, h4, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => hsq (xa a) (Ba a)

end YMFlow.M2.Proofs.LaplaceAsymp
