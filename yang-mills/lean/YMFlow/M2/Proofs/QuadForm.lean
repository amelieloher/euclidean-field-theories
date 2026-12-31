module

public import YMFlow.M2.Statements.Linear
public import YMFlow.M1.Statements.Basics
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Resolvent.Resolvent02
import YMFlow.Lib.Resolvent.XU1

/-!
# Lemma l.quadratic (Lemma 6.2): quadratic forms invariant under conjugation

A form `F` of degree two invariant under conjugation by constants is `k(e,e')⟨X,Y⟩` with
`k = formKern F` (Statement 2.10, clause 2); `k` inherits the symmetry, the invariances, the vanishing on
gradients and `‖k‖_(4) ≤ ‖F‖_(4)`, so Statement 4.6 (`Quadratic.Stmt`) applies to `k`. The bound
`‖F‖_(4) ≤ C(ν)‖F‖_ν` is 4.6 for the kernel `‖F(e,e')‖`.

The lemmas `diagK` … `diagK_vanishesOnGrad` are copied from M1 `Proofs/KForm/Scalar.lean` and
`Proofs/KForm/Inv.lean` (not imported, as the rules require).
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.QuadForm

open YMFlow

variable {N : ℕ}

private theorem diagK_symInv {F : Form N 2} (h : F.SymInv) : (Lib.Resolvent.diagK_KForm F).SymInv := by
  intro σ
  rw [← Lib.Resolvent.diagK_pull, h σ]

/-- `Kern.wnorm` of a kernel dominated by the form is at most `Form.wnorm` of the form. -/
private theorem wnorm_le_of {ν : ℝ} (hν : 0 ≤ ν) (F : Form N 2) (K : Kern)
    (hK : ∀ e e', (‖K e e'‖₊ : ℝ≥0∞) ≤ ‖F ![e, e']‖₊) : K.wnorm ν ≤ F.wnorm ν := by
  unfold Kern.wnorm Form.wnorm
  refine iSup_le fun e => max_le ?_ ?_
  · refine le_trans ?_ (le_iSup_of_le e (le_iSup_of_le (0 : Fin 2) le_rfl))
    let φ : Link ℤ ≃ {es : Fin 2 → Link ℤ // es 0 = e} :=
      { toFun := fun e' => ⟨![e, e'], rfl⟩
        invFun := fun es => es.1 1
        left_inv := fun e' => rfl
        right_inv := fun es => by
          apply Subtype.ext
          funext i; fin_cases i
          · exact es.2.symm
          · rfl }
    rw [← φ.tsum_eq]
    refine ENNReal.tsum_le_tsum fun e' => ?_
    show _ ≤ ENNReal.ofReal (Real.exp (ν * tupleDiam ![e, e'])) * ‖F ![e, e']‖₊
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Lib.Resolvent.ldist_le_tupleDiam ![e, e'])) hν)))
      (hK e e')
  · refine le_trans ?_ (le_iSup_of_le e (le_iSup_of_le (1 : Fin 2) le_rfl))
    let φ : Link ℤ ≃ {es : Fin 2 → Link ℤ // es 1 = e} :=
      { toFun := fun e' => ⟨![e', e], rfl⟩
        invFun := fun es => es.1 0
        left_inv := fun e' => rfl
        right_inv := fun es => by
          apply Subtype.ext
          funext i; fin_cases i
          · rfl
          · exact es.2.symm }
    rw [← φ.tsum_eq]
    refine ENNReal.tsum_le_tsum fun e' => ?_
    show _ ≤ ENNReal.ofReal (Real.exp (ν * tupleDiam ![e', e])) * ‖F ![e', e]‖₊
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Lib.Resolvent.ldist_le_tupleDiam ![e', e])) hν)))
      (hK e' e)

/-- The scalar part of `F` is `formKern F`. -/
private theorem formKern_eq (F : Form N 2) : M2.QuadForm.formKern F = Lib.Resolvent.diagK_KForm F := rfl

private theorem diagK_isSymm' {F : Form N 2} (h : F.IsSymm) : (Lib.Resolvent.diagK_KForm F).IsSymm := by
  refine Lib.Resolvent.diagK_isSymm fun e e' X X' => ?_
  have h1 := h (Equiv.swap 0 1) ![e, e'] ![X, X']
  have h2 : (![e, e'] : Fin 2 → Link ℤ) ∘ Equiv.swap 0 1 = ![e', e] := by
    funext i; fin_cases i <;> rfl
  have h3 : (![X, X'] : Fin 2 → Lie N) ∘ Equiv.swap 0 1 = ![X', X] := by
    funext i; fin_cases i <;> rfl
  rwa [h2, h3] at h1

private theorem conj_pair {F : Form N 2} (h : F.ConjInv) (e e' : Link ℤ) (V : SU N) (X Y : Lie N) :
    F ![e, e'] ![adSU V X, adSU V Y] = F ![e, e'] ![X, Y] := by
  have h1 := h V ![e, e'] ![X, Y]
  have h2 : (fun s => adSU V ((![X, Y] : Fin 2 → Lie N) s)) = ![adSU V X, adSU V Y] := by
    funext s; fin_cases s <;> rfl
  rwa [h2] at h1

/-- `‖k‖_(4) ≤ ‖F‖_(4)` for the scalar part `k` of `F`. -/
private theorem norm4_diagK_le (F : Form N 2) : (Lib.Resolvent.diagK_KForm F).norm4 ≤ M2.QuadForm.formNorm4 F :=
  iSup_mono fun e => ENNReal.tsum_le_tsum fun e' => mul_le_mul_right (Lib.Resolvent.coe_nnnorm_diagK_le F e e') _

/-- The kernel `‖F(e,e')‖` of the norms of the coefficients. -/
private def normK (F : Form N 2) : Kern := fun e e' => ‖F ![e, e']‖

private theorem nnnorm_normK (F : Form N 2) (e e' : Link ℤ) : ‖normK F e e'‖₊ = ‖F ![e, e']‖₊ :=
  nnnorm_norm (F ![e, e'])

private theorem norm4_normK (F : Form N 2) : (normK F).norm4 = M2.QuadForm.formNorm4 F := by
  simp only [Kern.norm4, M2.QuadForm.formNorm4, nnnorm_normK]

/-- **Lemma l.quadratic** (Lemma 6.2) and the remark 06:103. -/
theorem proof : ∀ (N : ℕ), (_root_.YMFlow.Quadratic.Stmt) → (_root_.YMFlow.Commutant.Stmt N) →
    _root_.YMFlow.M2.QuadForm.Stmt N := by
  intro N hQ hCom
  obtain ⟨⟨C, hC0, hQ1⟩, hQ2⟩ := hQ
  refine ⟨⟨C, hC0, fun F hS hG hT hSy hCj hF => ?_⟩, fun ν hν => ?_, ⟨⟨C, hC0, hQ1⟩, hQ2⟩⟩
  · rw [formKern_eq]
    have hform : ∀ e e' X Y, F ![e, e'] ![X, Y] = Lib.Resolvent.diagK_KForm F e e' * inner ℝ X Y :=
      fun e e' => Lib.Resolvent.form_eq_diagK hCom F e e' (conj_pair hCj e e')
    have hn := norm4_diagK_le F
    obtain ⟨hex, hb⟩ := hQ1 (Lib.Resolvent.diagK_KForm F) (diagK_isSymm' hS) (Lib.Resolvent.diagK_transInv hT) (diagK_symInv hSy)
      (Lib.Resolvent.diagK_vanishesOnGrad hG hform) (ne_top_of_le_ne_top hF hn)
    have hr : (Lib.Resolvent.diagK_KForm F).norm4.toReal ≤ (M2.QuadForm.formNorm4 F).toReal := ENNReal.toReal_mono hF hn
    refine ⟨hform, hex, fun π hπ => ?_⟩
    obtain ⟨h1, h2⟩ := hb π hπ
    refine ⟨h1.trans (mul_le_mul_of_nonneg_left hr hC0.le), fun k => (h2 k).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hC0.le) (by positivity)
  · obtain ⟨Cν, hCν, h⟩ := hQ2 ν hν
    refine ⟨Cν, hCν, fun F => ?_⟩
    rw [← norm4_normK]
    refine (h (normK F)).trans (mul_le_mul_right ?_ _)
    exact wnorm_le_of hν.le F _ fun e e' => ENNReal.coe_le_coe.2 (nnnorm_normK F e e').le

end YMFlow.M2.Proofs.QuadForm
