module

public import YMFlow.M2.Proofs.ScalingAll.KernF
public import YMFlow.M2.Proofs.ScalingAll.Four.Core
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.SUChart.SUChart01
import YMFlow.Lib.Taylor.Taylor23
import YMFlow.Lib.Torus.Torus06
import YMFlow.Lib.Torus.Torus10

/-!
# The kernel `k = formKern F`: point symmetries, vanishing on gradients, `k̂ = Πk̂Π`

The gradient relation (`qgrad_relation`) and its helpers are copied from M2 `Proofs/QuadEven/Grad.lean`
(lines 25-123), `formKern_pull_sym` from M2 `Proofs/QuadForm.lean` (`diagK_pull`), names changed; proof
files may not be imported.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow Matrix

variable {N : ℕ}

theorem formKern_pull_sym (σ : PointSym) (F : Form N 2) :
    QuadForm.formKern (F.pull σ) = Kern.pull σ (QuadForm.formKern F) := by
  funext e e'
  have : ∀ (e e' : Link ℤ) (X Y : Lie N), (F.pull σ) ![e, e'] ![X, Y] =
      (σ.toSym : Sym ℤ).linkSign e * (σ.toSym : Sym ℤ).linkSign e' *
        F ![((σ.toSym : Sym ℤ).applyLink e).1, ((σ.toSym : Sym ℤ).applyLink e').1] ![X, Y] := by
    intro e e' X Y
    have h1 : (fun i : Fin 2 => ((σ.toSym : Sym ℤ).applyLink ((![e, e'] : Fin 2 → Link ℤ) i)).1) =
        ![((σ.toSym : Sym ℤ).applyLink e).1, ((σ.toSym : Sym ℤ).applyLink e').1] := by
      funext i; fin_cases i <;> rfl
    simp only [Form.pull, _root_.smul_apply, smul_eq_mul, Fin.prod_univ_two, h1]
    rfl
  simp only [QuadForm.formKern, scalarPart, Kern.pull, this, ← Finset.mul_sum]
  ring

theorem formKern_symInv {F : Form N 2} (h : F.SymInv) : (QuadForm.formKern F).SymInv := by
  intro σ
  rw [← formKern_pull_sym, h σ]

/-- The gradient relation for `k`: `Σ_a k(e, (y - e_a, a)) = Σ_a k(e, (y, a))`. -/
theorem formKern_grad {F : Form N 2} (hV : F.VanishesOnGrad) (e : Link ℤ) (y : Pt ℤ) :
    ∑ a : Dir, QuadForm.formKern F e (y - unit a, a) = ∑ a : Dir, QuadForm.formKern F e (y, a) := by
  simp only [QuadForm.formKern, scalarPart, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm, Finset.sum_comm (f := fun a b => F ![e, (y, a)] _)]
  exact Finset.sum_congr rfl fun b _ => Lib.Taylor.grad_relation F hV e y _ _

/-- `k̂(q) h(q) = 0` for a translation invariant kernel with summable rows and the gradient relation. -/
theorem symbol_mulVec_hvec {k : Kern} (hrow : ∀ e, Summable fun e' => |k e e'|)
    (hg : ∀ e y, ∑ a : Dir, k e (y - unit a, a) = ∑ a : Dir, k e (y, a)) (q : Dir → ℝ) :
    k.symbolK q *ᵥ hvec q = 0 := by
  funext i
  have hs : ∀ a, Summable fun z : Pt ℤ => (k (0, i) (z, a) : ℂ) * ewave q z := fun a => by
    refine Summable.of_norm ?_
    refine (summable_row_dir hrow i a).congr fun z => ?_
    rw [norm_mul, norm_ewave, mul_one]
  have hs' : ∀ a, Summable fun y : Pt ℤ => (k (0, i) (y - unit a, a) : ℂ) * ewave q y := fun a => by
    refine Summable.of_norm ?_
    refine ((summable_row_dir hrow i a).comp_injective (sub_left_injective (b := unit a))).congr
      fun z => ?_
    simp only [Function.comp_apply, norm_mul, norm_ewave, mul_one]
  have key : ∀ a, (∑' z : Pt ℤ, (k (0, i) (z, a) : ℂ) * ewave q z) * (ewave q (unit a) - 1) =
      ∑' y : Pt ℤ, ((k (0, i) (y - unit a, a) : ℂ) * ewave q y - (k (0, i) (y, a) : ℂ) * ewave q y) := by
    intro a
    rw [mul_sub, mul_one, ← tsum_mul_right]
    have h1 : ∑' z : Pt ℤ, (k (0, i) (z, a) : ℂ) * ewave q z * ewave q (unit a) =
        ∑' y : Pt ℤ, (k (0, i) (y - unit a, a) : ℂ) * ewave q y := by
      rw [← (Equiv.subRight (unit a : Pt ℤ)).tsum_eq]
      refine tsum_congr fun y => ?_
      simp only [Equiv.subRight_apply]
      rw [mul_assoc, ← ewave_add, sub_add_cancel]
    rw [h1, ← (hs' a).tsum_sub (hs a)]
  simp only [mulVec, dotProduct, Pi.zero_apply, Lib.Misc.hvec_eq, Lib.Torus.symbolK_eq_tser, Lib.Torus.tser_apply]
  rw [Finset.sum_congr rfl fun a _ => key a,
    ← Summable.tsum_finsetSum fun a _ => (hs' a).sub (hs a)]
  refine (tsum_congr fun y => ?_).trans tsum_zero
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, sub_eq_zero]
  congr 1
  exact_mod_cast hg (0, i) y

/-- The symbol of a symmetric translation invariant kernel is Hermitian. -/
theorem symbol_herm {k : Kern} (hT : k.TransInv) (hS : ∀ e e', k e e' = k e' e) (q : Dir → ℝ) :
    (k.symbolK q)ᴴ = k.symbolK q := by
  ext i i'
  simp only [conjTranspose_apply, Lib.Torus.symbolK_eq_tser, Lib.Torus.tser_apply]
  rw [tsum_star, ← (Equiv.neg (Pt ℤ)).tsum_eq]
  refine tsum_congr fun z => ?_
  simp only [Equiv.neg_apply, star_mul', Lib.SUChart.star_ewave, neg_neg]
  congr 1
  rw [hS, Complex.star_def, Complex.conj_ofReal]
  congr 1
  have := hT z (-z, i) (0, i')
  simp only [neg_add_cancel, zero_add] at this
  exact this.symm

/-- **`k̂ = Πk̂Π`** where `h ≠ 0`. -/
theorem symbol_proj {k : Kern} (hT : k.TransInv) (hS : ∀ e e', k e e' = k e' e)
    (hrow : ∀ e, Summable fun e' => |k e e'|)
    (hg : ∀ e y, ∑ a : Dir, k e (y - unit a, a) = ∑ a : Dir, k e (y, a)) (q : Dir → ℝ) :
    k.symbolK q = piK q * k.symbolK q * piK q := by
  have h1 := symbol_mulVec_hvec hrow hg q
  have h2 : star (hvec q) ᵥ* k.symbolK q = 0 := by
    have := congrArg star h1
    rw [star_mulVec, symbol_herm hT hS, star_zero] at this
    exact this
  have hr : k.symbolK q * projOf (hvec q) = 0 := by
    unfold projOf; rw [Matrix.mul_smul, mul_vecMulVec, h1, zero_vecMulVec, smul_zero]
  have hl : projOf (hvec q) * k.symbolK q = 0 := by
    unfold projOf; rw [Matrix.smul_mul, vecMulVec_mul, h2, vecMulVec_zero, smul_zero]
  unfold piK piOf
  rw [Matrix.sub_mul, Matrix.one_mul, hl, sub_zero, Matrix.mul_sub, Matrix.mul_one, hr, sub_zero]

end YMFlow.M2.Proofs.ScalingAll
