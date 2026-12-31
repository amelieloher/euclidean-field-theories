module

public import YMFlow.M1.Proofs.Legendre.Fields
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
import YMFlow.Lib.Taylor.Taylor07

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace YMFlow.M1.Legendre

open YMFlow

theorem summable_mul_sq {A B : Field ℤ ℝ} (hA : Memℓ2 A) (hB : Memℓ2 B) :
    Summable fun e : Link ℤ => A e * B e := by
  refine Summable.of_norm_bounded (hA.add hB) fun e => ?_
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_abs (A e), sq_abs (B e), sq_nonneg (|A e| - |B e|), abs_nonneg (A e),
    abs_nonneg (B e)]

theorem memℓp_comp {A : Field ℤ ℝ} (hA : Memℓ2 A) (i : Dir) :
    Memℓp (fun x : Pt ℤ => (A (x, i) : ℂ)) 2 := by
  refine memℓp_gen ?_
  have h : Summable fun x : Pt ℤ => A (x, i) ^ 2 :=
    hA.comp_injective (i := fun x : Pt ℤ => ((x, i) : Link ℤ)) fun a b h => (Prod.mk.inj h).1
  simpa [Real.rpow_two, Complex.norm_real] using h

/-- The `i`-th component of a square summable real field, as an element of `ℓ²(ℤ⁴; ℂ)`. -/
def seq (A : Field ℤ ℝ) (hA : Memℓ2 A) (i : Dir) : FourierSeq :=
  ⟨fun x => (A (x, i) : ℂ), memℓp_comp hA i⟩

theorem seq_apply (A : Field ℤ ℝ) (hA : Memℓ2 A) (i : Dir) (x : Pt ℤ) :
    (seq A hA i : Pt ℤ → ℂ) x = (A (x, i) : ℂ) := rfl

theorem inner_seq (A B : Field ℤ ℝ) (hA : Memℓ2 A) (hB : Memℓ2 B) (i : Dir) :
    ⟪seq A hA i, seq B hB i⟫_ℂ = ((∑' x : Pt ℤ, A (x, i) * B (x, i) : ℝ) : ℂ) := by
  rw [lp.inner_eq_tsum, Complex.ofReal_tsum]
  refine tsum_congr fun x => ?_
  simp [seq_apply, mul_comm]

theorem l2inner_eq_sum {A B : Field ℤ ℝ} (hA : Memℓ2 A) (hB : Memℓ2 B) :
    l2inner A B = ∑ i : Dir, ∑' x : Pt ℤ, A (x, i) * B (x, i) :=
  Lib.Taylor.tsum_link _ (summable_mul_sq hA hB)

end YMFlow.M1.Legendre
