module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Basic
public import YMFlow.Defs.Field
public import YMFlow.Defs.Group
public import YMFlow.Defs.Lattice
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Defs.Torus
public import YMFlow.Paper.Defs.S9

/-!
# The bracket term 𝓜_Q f as a sum over the free links, and its bound; the bound of J^T B

Collected from the proofs named
in each part below, text unchanged except for the names of the declarations it uses.
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Poly

/-! From `YMFlow.M2.Proofs.HSEquation.Alg`. -/

section HSEquationAlg

open YMFlow

variable {N : ℕ} {b : ℕ} {Lf Lc : ℕ+}

theorem sum_free_b {M : Type*} [AddCommMonoid M] (g : Link (Torus Lf) → M)
    (hg : ∀ e, inTreeT b e → g e = 0) : ∑ e, g e = ∑ e' : FreeT b Lf, g e'.1 := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype (fun e => ¬ inTreeT b e) g]
  have : ∑ i : {x // ¬¬inTreeT b x}, g i.1 = 0 :=
    Finset.sum_eq_zero fun i _ => hg i.1 (Classical.not_not.mp i.2)
  rw [this, add_zero]

variable {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ} {J : Link (Torus Lf) → Link (Torus Lc) → ℝ}
  {f G P : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ}

/-- `𝓜_Q f` as a sum over the free links (`Γ` vanishes on the tree). -/
theorem MG_eq_free (hΓ : ∀ e e', inTreeT b e → Γ e e' = 0) (hΓ' : ∀ e e', inTreeT b e' → Γ e e' = 0)
    (Q : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) :
    MG Γ J Q f A B = ∑ e : FreeT b Lf, ∑ e' : FreeT b Lf,
      Γ e.1 e'.1 * Inner.inner ℝ (fBracket Γ J f e.1 A B) (coordGrad (fun A' => Q A' B) A e'.1) := by
  unfold MG
  rw [sum_free_b _ fun e he => Finset.sum_eq_zero fun e' _ => by rw [hΓ e e' he, MulZeroClass.zero_mul]]
  refine Finset.sum_congr rfl fun e _ => ?_
  exact sum_free_b _ fun e' he' => by rw [hΓ' _ _ he', MulZeroClass.zero_mul]

end HSEquationAlg

/-! From `YMFlow.M2.Proofs.HSEquation.Bounds`. -/

section HSEquationBounds

open YMFlow

variable {N : ℕ} {b : ℕ} {Lf Lc : ℕ+}

theorem norm_applyJT_le (J : Link (Torus Lf) → Link (Torus Lc) → ℝ) (B : Field (Torus Lc) (Lie N))
    {ρ CJ : ℝ} (hρ : 0 ≤ ρ) (hB : ∀ f, ‖B f‖ ≤ ρ) (e : Link (Torus Lf)) (hJ : ∑ f, |J e f| ≤ CJ) :
    ‖applyJT J B e‖ ≤ CJ * ρ := by
  unfold applyJT
  refine (norm_sum_le _ _).trans ?_
  calc ∑ f, ‖J e f • B f‖ ≤ ∑ f, |J e f| * ρ := Finset.sum_le_sum fun f _ => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hB f) (abs_nonneg _)
    _ = (∑ f, |J e f|) * ρ := by rw [Finset.sum_mul]
    _ ≤ CJ * ρ := mul_le_mul_of_nonneg_right hJ hρ

variable {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ} {J : Link (Torus Lf) → Link (Torus Lc) → ℝ}
  {f G P : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ}

/-- **The bound of `𝓜_Q f`.** -/
theorem abs_MG_le (hΓ : ∀ e e', inTreeT b e → Γ e e' = 0) (hΓ' : ∀ e e', inTreeT b e' → Γ e e' = 0)
    (Q : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) {Fe : Link (Torus Lf) → ℝ} {CΓ MQ : ℝ} (hMQ : 0 ≤ MQ)
    (hF0 : ∀ e : FreeT b Lf, ‖fBracket Γ J f e.1 A B‖ ≤ Fe e.1)
    (hQ : ∀ e' : FreeT b Lf, ‖coordGrad (fun A' => Q A' B) A e'.1‖ ≤ MQ)
    (hΓs : ∀ e : FreeT b Lf, ∑ e' : FreeT b Lf, |Γ e.1 e'.1| ≤ CΓ) :
    |MG Γ J Q f A B| ≤ (∑ e : FreeT b Lf, Fe e.1) * (CΓ * MQ) := by
  rw [MG_eq_free hΓ hΓ', Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hFe : 0 ≤ Fe e.1 := (norm_nonneg _).trans (hF0 e)
  calc ∑ e' : FreeT b Lf, |Γ e.1 e'.1 * Inner.inner ℝ (fBracket Γ J f e.1 A B) (coordGrad (fun A' => Q A' B) A e'.1)|
      ≤ ∑ e' : FreeT b Lf, |Γ e.1 e'.1| * (Fe e.1 * MQ) := Finset.sum_le_sum fun e' _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hF0 e) (hQ e') (norm_nonneg _) hFe)) (abs_nonneg _)
    _ = (∑ e' : FreeT b Lf, |Γ e.1 e'.1|) * (Fe e.1 * MQ) := by rw [Finset.sum_mul]
    _ ≤ CΓ * (Fe e.1 * MQ) := mul_le_mul_of_nonneg_right (hΓs e) (by positivity)
    _ = Fe e.1 * (CΓ * MQ) := by ring

end HSEquationBounds

end YMFlow.Lib.Poly
