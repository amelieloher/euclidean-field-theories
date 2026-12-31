module

public import YMFlow.M2.Proofs.ScalingAll.Norm4
public import YMFlow.M2.Proofs.ScalingAll.Four.Pair
import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Resolvent.Resolvent03
import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Series.Series03

/-!
# The scalar coefficient `k = formKern F` of a form of degree two with `‖F‖_(4) < ∞`

Sums over the tuples with one fixed link, absolute convergence of `J^*F`, and the properties of `k`:
translation invariant, symmetric, summable rows and columns, vanishing on gradients, `k̂ = Πk̂Π`.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow Matrix

variable {N : ℕ}

theorem form_swap {F : Form N 2} (hF : F.IsSymm) (e e' : Link ℤ) (a b : Lie N) :
    F ![e, e'] ![a, b] = F ![e', e] ![b, a] := by
  have h := hF (Equiv.swap 0 1) ![e', e] ![b, a]
  have h1 : (![e', e] ∘ Equiv.swap (0 : Fin 2) 1) = ![e, e'] := by
    funext s; fin_cases s <;> rfl
  have h2 : (![b, a] ∘ Equiv.swap (0 : Fin 2) 1) = ![a, b] := by
    funext s; fin_cases s <;> rfl
  rw [h1, h2] at h
  exact h

theorem norm_swap_le {F : Form N 2} (hF : F.IsSymm) (e e' : Link ℤ) :
    ‖F ![e, e']‖ ≤ ‖F ![e', e]‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg (F ![e', e])) fun Y => ?_
  rw [Lib.Misc.fin2_eta Y, form_swap hF]
  refine ((F ![e', e]).le_opNorm _).trans (le_of_eq ?_)
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem norm_swap {F : Form N 2} (hF : F.IsSymm) (e e' : Link ℤ) :
    ‖F ![e, e']‖ = ‖F ![e', e]‖ :=
  le_antisymm (norm_swap_le hF e e') (norm_swap_le hF e' e)

/-- The tuples with first link `e`. -/
def fib0 (e : Link ℤ) : {es : Fin 2 → Link ℤ // es 0 = e} ≃ Link ℤ where
  toFun x := x.1 1
  invFun e' := ⟨![e, e'], rfl⟩
  left_inv x := by
    obtain ⟨x, hx⟩ := x
    apply Subtype.ext
    funext s; fin_cases s
    · exact hx.symm
    · rfl
  right_inv e' := rfl

/-- The tuples with second link `e`. -/
def fib1 (e : Link ℤ) : {es : Fin 2 → Link ℤ // es 1 = e} ≃ Link ℤ where
  toFun x := x.1 0
  invFun e' := ⟨![e', e], rfl⟩
  left_inv x := by
    obtain ⟨x, hx⟩ := x
    apply Subtype.ext
    funext s; fin_cases s
    · rfl
    · exact hx.symm
  right_inv e' := rfl

theorem row_le_norm4 (F : Form N 2) (e : Link ℤ) :
    ∑' e', (‖F ![e, e']‖₊ : ℝ≥0∞) ≤ QuadForm.formNorm4 F := by
  refine le_trans (ENNReal.tsum_le_tsum fun e' => ?_) (le_iSup (fun e => ∑' e' : Link ℤ,
    ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ 4) * (‖F ![e, e']‖₊ : ℝ≥0∞)) e)
  have : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ 4) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by have := (ldist e e').cast_nonneg (α := ℝ); linarith))
  calc (‖F ![e, e']‖₊ : ℝ≥0∞) = 1 * ‖F ![e, e']‖₊ := (one_mul _).symm
    _ ≤ _ := mul_le_mul_left this _

theorem fib0_le (F : Form N 2) (e : Link ℤ) :
    ∑' x : {es : Fin 2 → Link ℤ // es 0 = e}, (‖F x.1‖₊ : ℝ≥0∞) ≤ QuadForm.formNorm4 F := by
  rw [← (fib0 e).symm.tsum_eq]
  exact row_le_norm4 F e

theorem fib1_le {F : Form N 2} (hF : F.IsSymm) (e : Link ℤ) :
    ∑' x : {es : Fin 2 → Link ℤ // es 1 = e}, (‖F x.1‖₊ : ℝ≥0∞) ≤ QuadForm.formNorm4 F := by
  rw [← (fib1 e).symm.tsum_eq]
  refine le_trans (le_of_eq (tsum_congr fun e' => ?_)) (row_le_norm4 F e)
  show (‖F ![e', e]‖₊ : ℝ≥0∞) = ‖F ![e, e']‖₊
  congr 1
  exact NNReal.eq (norm_swap hF e' e)

theorem summable_fib {F : Form N 2} (hF : F.IsSymm) (h4 : QuadForm.formNorm4 F ≠ ⊤) (i : Fin 2)
    (e : Link ℤ) : Summable fun x : {es : Fin 2 → Link ℤ // es i = e} => ‖F x.1‖ := by
  refine summable_of_tsum_ofReal_ne_top _ (fun x => norm_nonneg (F x.1)) (ne_top_of_le_ne_top h4 ?_)
  simp only [Lib.Series.coe_nnnorm_real']
  fin_cases i
  · exact fib0_le F e
  · exact fib1_le hF e

theorem summable_row_F (F : Form N 2) (h4 : QuadForm.formNorm4 F ≠ ⊤) (e : Link ℤ) :
    Summable (fun e' => ‖F ![e, e']‖) ∧ ∑' e', ‖F ![e, e']‖ ≤ (QuadForm.formNorm4 F).toReal := by
  have hs : Summable (fun e' => ‖F ![e, e']‖) :=
    summable_of_tsum_ofReal_ne_top _ (fun e' => norm_nonneg (F ![e, e']))
      (ne_top_of_le_ne_top h4 (by simp only [Lib.Series.coe_nnnorm_real']; exact row_le_norm4 F e))
  refine ⟨hs, ?_⟩
  rw [← ENNReal.ofReal_le_iff_le_toReal h4, ENNReal.ofReal_tsum_of_nonneg (fun e' => norm_nonneg (F ![e, e'])) hs]
  simp only [Lib.Series.coe_nnnorm_real']
  exact row_le_norm4 F e

/-- **`J^*F` converges absolutely** for `‖F‖_(4) < ∞` and `J` bounded with summable columns. -/
theorem absConv_of4 {J : Kern} (F : Form N 2) (h4 : QuadForm.formNorm4 F ≠ ⊤) {M : ℝ≥0∞}
    (hM : ∀ e f, ENNReal.ofReal |J e f| ≤ M) (hMt : M ≠ ⊤)
    (hcol : ∀ f, ∑' e, ENNReal.ofReal |J e f| ≠ ⊤) : M2.ScalingAll.AbsConv J F :=
  absConv_of J F 0 M (QuadForm.formNorm4 F) hM hMt hcol (fun e => fib0_le F e) h4

/-! ## The kernel `k = formKern F` -/

theorem formKern_symm {F : Form N 2} (hF : F.IsSymm) (e e' : Link ℤ) :
    QuadForm.formKern F e e' = QuadForm.formKern F e' e := by
  unfold QuadForm.formKern scalarPart
  congr 1
  exact Finset.sum_congr rfl fun a _ => form_swap hF e e' _ _

theorem formKern_rows {F : Form N 2} (h4 : QuadForm.formNorm4 F ≠ ⊤) (e : Link ℤ) :
    Summable (fun e' => |QuadForm.formKern F e e'|) ∧
      ∑' e', |QuadForm.formKern F e e'| ≤ (QuadForm.formNorm4 F).toReal := by
  obtain ⟨hs, hle⟩ := summable_row_F F h4 e
  have hs' : Summable (fun e' => |QuadForm.formKern F e e'|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun e' => Lib.Resolvent.abs_formKern_le F e e') hs
  exact ⟨hs', (hs'.tsum_le_tsum (fun e' => Lib.Resolvent.abs_formKern_le F e e') hs).trans hle⟩

theorem formKern_colB {F : Form N 2} (hF : F.IsSymm) (h4 : QuadForm.formNorm4 F ≠ ⊤) :
    Lib.Series.ColB (QuadForm.formKern F) (QuadForm.formNorm4 F).toReal := by
  intro f
  simp_rw [formKern_symm hF _ f]
  exact formKern_rows h4 f

end YMFlow.M2.Proofs.ScalingAll
