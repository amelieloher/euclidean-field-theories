module

public import YMFlow.M1.Defs.Cstar
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import YMFlow.Lib.Gaussian.Gaussian03
import YMFlow.Lib.Poly.Poly01

/-!
# Backstep, helper: polynomials (restriction to tuples of links, bounds, local evaluation)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Backstep

open YMFlow MeasureTheory
open scoped ENNReal NNReal

variable {N d l : ℕ}

/-! ## Restriction of the forms to a set of tuples -/

/-- The polynomial whose forms are those of `P` on the tuples with the property `Φ`, zero elsewhere. -/
def polyRestr (P : Poly N d) (Φ : ∀ l, (Fin l → Link ℤ) → Prop)
    (hΦ : ∀ l (σ : Equiv.Perm (Fin l)) (es : Fin l → Link ℤ), Φ l (es ∘ σ) ↔ Φ l es) : Poly N d := by
  classical
  exact
  { coef := fun l es => if Φ l es then P.coef l es else 0
    coef_eq_zero := fun l hl => by
      funext es
      simp [P.coef_eq_zero l hl]
    symm := fun l σ es X => by
      simp only [hΦ]
      split_ifs
      · exact P.symm l σ es X
      · rfl }

theorem polyRestr_coef (P : Poly N d) (Φ : ∀ l, (Fin l → Link ℤ) → Prop) (hΦ) (l : ℕ)
    (es : Fin l → Link ℤ) [Decidable (Φ l es)] :
    (polyRestr P Φ hΦ).coef l es = if Φ l es then P.coef l es else 0 := by
  unfold polyRestr
  simp only
  congr 1

theorem polyRestr_coef_of (P : Poly N d) (Φ : ∀ l, (Fin l → Link ℤ) → Prop) (hΦ) {l : ℕ}
    {es : Fin l → Link ℤ} (h : Φ l es) : (polyRestr P Φ hΦ).coef l es = P.coef l es := by
  classical
  rw [polyRestr_coef, if_pos h]

theorem polyRestr_coef_of_not (P : Poly N d) (Φ : ∀ l, (Fin l → Link ℤ) → Prop) (hΦ) {l : ℕ}
    {es : Fin l → Link ℤ} (h : ¬ Φ l es) : (polyRestr P Φ hΦ).coef l es = 0 := by
  classical
  rw [polyRestr_coef, if_neg h]

theorem nnnorm_polyRestr_le (P : Poly N d) (Φ : ∀ l, (Fin l → Link ℤ) → Prop) (hΦ) (l : ℕ)
    (es : Fin l → Link ℤ) : ‖(polyRestr P Φ hΦ).coef l es‖₊ ≤ ‖P.coef l es‖₊ := by
  classical
  by_cases h : Φ l es
  · rw [polyRestr_coef_of P Φ hΦ h]
  · rw [polyRestr_coef_of_not P Φ hΦ h, Lib.Poly.nnnorm_cmm_zero]; simp

theorem wnorm_polyRestr_le (P : Poly N d) (Φ : ∀ l, (Fin l → Link ℤ) → Prop) (hΦ) (ν : ℝ) :
    (polyRestr P Φ hΦ).wnorm ν ≤ P.wnorm ν := by
  unfold Poly.wnorm
  refine Finset.sum_le_sum fun l _ => ENNReal.tsum_le_tsum fun es => ?_
  gcongr
  exact nnnorm_polyRestr_le P Φ hΦ l es

/-- The tail: if every tuple with `Φ` has a link at distance at least `R` from the origin, then
`‖P_Φ‖°_0 ≤ e^{-νR} ‖P‖°_ν`. -/
theorem wnorm_polyRestr_tail (P : Poly N d) (Φ : ∀ l, (Fin l → Link ℤ) → Prop) (hΦ) {ν R : ℝ}
    (hν : 0 ≤ ν) (hR : ∀ l es, Φ l es → R ≤ tupleRadius es) :
    (polyRestr P Φ hΦ).wnorm 0 ≤ ENNReal.ofReal (Real.exp (-(ν * R))) * P.wnorm ν := by
  classical
  unfold Poly.wnorm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun es => ?_
  by_cases h : Φ l es
  · rw [polyRestr_coef_of P Φ hΦ h, zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul,
      ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    have : 0 ≤ -(ν * R) + ν * tupleRadius es := by nlinarith [hR l es h]
    calc (‖P.coef l es‖₊ : ℝ≥0∞) = 1 * ‖P.coef l es‖₊ := (one_mul _).symm
      _ ≤ _ := by
        gcongr
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp this)
  · rw [polyRestr_coef_of_not P Φ hΦ h, Lib.Poly.nnnorm_cmm_zero]; simp

/-! ## Finite sums and bounds -/

/-! ## The local polynomial of a polynomial on `ℤ⁴` -/

/-- The value of `P.toLocal X` at every fine field (not only those vanishing on the tree), when the
links of `X` project outside the tree and the forms of `P` vanish off `X`. -/
theorem localEval_toLocal_eq {b : ℕ} {Lc Lf : ℕ+} (P : Poly N d) (X : Finset (Link ℤ))
    (hX : ∀ l es, (∃ i : Fin l, es i ∉ X) → P.coef l es = 0)
    (hT : ∀ e ∈ X, ¬ inTreeT b (projLink Lf e)) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) :
    localEval (P.toLocal b Lc Lf X) A B = P.eval (periodic Lf A) := by
  have hv : ∀ (e : X) (a : LieIdx N), MvPolynomial.eval (LocalVar.val A B)
      (fineVar b Lc Lf e.1 a : MvPolynomial (LocalVar b Lc Lf N) ℝ) =
        inner ℝ (lieBasis N a) (A (projLink Lf e.1)) := fun e a => by
    unfold fineVar
    rw [dif_neg (hT e.1 e.2)]
    simp [LocalVar.val]
  have h1 : localEval (P.toLocal b Lc Lf X) A B = ∑ l ∈ Finset.range (d + 1), ∑ es : Fin l → X,
      ∑ as : Fin l → LieIdx N, P.coef l (fun i => (es i).1) (fun i => lieBasis N (as i)) *
        ∏ i, inner ℝ (lieBasis N (as i)) (A (projLink Lf (es i).1)) := by
    simp only [localEval, Poly.toLocal, map_sum, map_mul, MvPolynomial.eval_C, map_prod, hv]
  rw [h1]
  unfold Poly.eval
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Lib.Poly.tsum_pi_eq X _ fun es hes => by rw [hX l es hes]; rfl]
  classical
  have hinj : Function.Injective (fun es : Fin l → X => fun i => (es i).1) := fun a b hab =>
    funext fun i => Subtype.ext (congrFun hab i)
  have himg : Finset.univ.image (fun es : Fin l → X => fun i => (es i).1) =
      Fintype.piFinset (fun _ : Fin l => X) := by
    ext es
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨a, rfl⟩ i
      exact (a i).2
    · intro h
      exact ⟨fun i => ⟨es i, h i⟩, rfl⟩
  rw [← himg, Finset.sum_image (fun a _ b _ hab => hinj hab)]
  refine Finset.sum_congr rfl fun es _ => ?_
  rw [Lib.Gaussian.form_expand (P.coef l _) (fun i => periodic Lf A ((es i).1))]
  exact Finset.sum_congr rfl fun as _ => by rw [mul_comm]; rfl

end YMFlow.M1.Backstep
