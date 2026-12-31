module

public import YMFlow.M2.Proofs.FormalTorus.ES.Coef
public import YMFlow.M2.Proofs.FormalTorus.TB.Exact
import YMFlow.Lib.Majorant.Majorant01
import YMFlow.Lib.Majorant.Majorant04
import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.Ward.Ward01

/-!
# x.formaltorus, helper: the bound `FormalTorus.PartBound`, from `PartExact` and `PartCoef`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function MeasureTheory

namespace YMFlow.M2.Proofs.FormalTorus.ES

open YMFlow YMFlow.M2 FZ

variable {N : ℕ} {ε : ℝ}

theorem prod_inner_le {d : ℕ} (s : Fin d → Link ℤ × LieIdx N) (A : Field ℤ (Lie N)) {ρ : ℝ}
    (hA : ∀ e, ‖A e‖ ≤ ρ) :
    ‖∏ i, inner ℝ (lieBasis N (s i).2) (A (s i).1)‖ₑ ≤ ENNReal.ofReal (1 + ρ) ^ d := by
  refine (Lib.Majorant.enorm_prod_le_of (A := fun _ => ENNReal.ofReal (1 + ρ)) Finset.univ fun i => ?_).trans
    (le_of_eq (by simp))
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((norm_inner_le_norm _ _).trans ?_)
  rw [(lieBasis N).norm_eq_one, one_mul]
  linarith [hA (s i).1]

/-- The sum of the coefficients of one degree against the norm `‖·‖°_ν`. -/
theorem coef_sum_le {ν : ℝ} (hν : 0 ≤ ν) (P : ZPoly N) (d : ℕ) :
    ∑' s : Fin d → Link ℤ × LieIdx N, ‖P d s‖ₑ ≤ (Fintype.card (LieIdx N) : ℝ≥0∞) ^ d *
      ∑' es : Fin d → Link ℤ, ENNReal.ofReal (Real.exp (ν * tupleRadius es)) *
        (‖CKern.toForm (P d) es‖₊ : ℝ≥0∞) := by
  rw [Lib.Majorant.tsum_split_colours, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun es => ?_
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun α _ => Lib.Majorant.coef_le_toForm (P d) es α).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact mul_le_mul_right (le_mul_of_one_le_left zero_le (Lib.Misc.one_le_ofReal_exp hν _)) _

theorem value_sum_le {ν : ℝ} (hν : 0 ≤ ν) (P : ZPoly N) (ρ : ℝ) (d : ℕ) :
    ∑' s : Fin d → Link ℤ × LieIdx N, ‖P d s‖ₑ * ENNReal.ofReal (1 + ρ) ^ d ≤
      ((Fintype.card (LieIdx N) : ℝ≥0∞) ^ d * ENNReal.ofReal (1 + ρ) ^ d) *
        ∑' es : Fin d → Link ℤ, ENNReal.ofReal (Real.exp (ν * tupleRadius es)) *
          (‖CKern.toForm (P d) es‖₊ : ℝ≥0∞) := by
  rw [ENNReal.tsum_mul_right]
  refine (mul_le_mul_left (coef_sum_le hν P d) _).trans (le_of_eq (by ring))

theorem value_summable {ν : ℝ} (hν : 0 ≤ ν) (P : ZPoly N) (hP : ZPoly.wnorm ν P ≠ ⊤) (A : Field ℤ (Lie N)) {ρ : ℝ}
    (hA : ∀ e, ‖A e‖ ≤ ρ) (d : ℕ) :
    Summable fun s : Fin d → Link ℤ × LieIdx N => P d s * ∏ i, inner ℝ (lieBasis N (s i).2) (A (s i).1) := by
  refine (Lib.Majorant.summable_abs_of_enorm _ _ (fun s => Lib.Majorant.enorm_mul_le_of le_rfl (prod_inner_le s A hA)) ?_).of_abs
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top
    (ENNReal.natCast_ne_top _)) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) ?_) (value_sum_le hν P ρ d)
  exact ne_top_of_le_ne_top hP (ENNReal.le_tsum (f := fun d => ∑' es : Fin d → Link ℤ,
    ENNReal.ofReal (Real.exp (ν * tupleRadius es)) * (‖CKern.toForm (P d) es‖₊ : ℝ≥0∞)) d)

/-- The value at a field of norm at most `ρ` of a polynomial of degree at most `D`. -/
theorem value_le {ν : ℝ} (hν : 0 ≤ ν) (P : ZPoly N) {D : ℕ} (hP : P.DegLE D) (A : Field ℤ (Lie N)) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hA : ∀ e, ‖A e‖ ≤ ρ) :
    ‖P.eval A‖ₑ ≤ ((Fintype.card (LieIdx N) : ℝ≥0∞) + 1) ^ D * ENNReal.ofReal (1 + ρ) ^ D * ZPoly.wnorm ν P := by
  unfold ZPoly.eval ZPoly.wnorm
  rw [← ENNReal.tsum_mul_left]
  refine Lib.Majorant.enorm_tsum_le_of fun d => ?_
  by_cases hd : d ≤ D
  · refine (Lib.Majorant.enorm_tsum_le_of fun s => Lib.Majorant.enorm_mul_le_of le_rfl (prod_inner_le s A hA)).trans
      ((value_sum_le hν P ρ d).trans (mul_le_mul_left (mul_le_mul' ?_ ?_) _))
    · exact (pow_le_pow_left₀ zero_le le_self_add d).trans (pow_le_pow_right₀ le_add_self hd)
    · refine pow_le_pow_right₀ ?_ hd
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  · simp [hP d (by omega)]

theorem eval_sub (P Q : ZPoly N) {D : ℕ} (hP : P.DegLE D) (hQ : Q.DegLE D) (A : Field ℤ (Lie N))
    (h1 : ∀ d, Summable fun s : Fin d → Link ℤ × LieIdx N => P d s * ∏ i, inner ℝ (lieBasis N (s i).2) (A (s i).1))
    (h2 : ∀ d, Summable fun s : Fin d → Link ℤ × LieIdx N =>
      (P - Q) d s * ∏ i, inner ℝ (lieBasis N (s i).2) (A (s i).1)) : P.eval A - Q.eval A = (P - Q).eval A := by
  have hPQ : ZPoly.DegLE (P - Q) D := fun d hd => by rw [Pi.sub_apply, hP d hd, hQ d hd, sub_zero]
  rw [Lib.OneStep.eval_eq_sum P hP, Lib.OneStep.eval_eq_sum Q hQ, Lib.OneStep.eval_eq_sum (P - Q) hPQ, sub_eq_iff_eq_add,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h3 : Summable fun s : Fin d → Link ℤ × LieIdx N => Q d s * ∏ i, inner ℝ (lieBasis N (s i).2) (A (s i).1) :=
    ((h1 d).sub (h2 d)).congr fun s => by simp only [Pi.sub_apply]; ring
  rw [← Summable.tsum_add (h2 d) h3]
  exact tsum_congr fun s => by simp only [Pi.sub_apply]; ring

theorem bound_proof (K : Construction N ε) (hE : _root_.YMFlow.M2.FormalTorus.PartExact N ε K)
    (hCf : _root_.YMFlow.M2.FormalTorus.PartCoef N ε K) : _root_.YMFlow.M2.FormalTorus.PartBound N ε K := by
  intro n Fd d j ν hν
  obtain ⟨ν', c, C, hν', hc, hb⟩ := hCf n Fd d j ν hν
  set a := (Fintype.card (LieIdx N) : ℝ) + 1
  refine ⟨c, a ^ (d + j) * max C 0, hc, ?_⟩
  intro H m' Lc Lf f B ρ hL hf hwf hρ hB
  obtain ⟨hcov, -, -, hint, hsum, heq⟩ := hE n Fd H m' Lc Lf f d j ν hL hν hf
    (ne_top_of_le_ne_top ENNReal.one_ne_top hwf) B
  refine ⟨hcov, hint, ?_⟩
  have hw := hb H m' Lc Lf f hL hf hwf
  rw [heq]
  set P : ZPoly N := formalAvgZPer (gammaZ K (Kseq K.params m')) (perGammaZ K (Kseq K.params m') Lf)
    (jZ K (Kseq K.params m')) (fun i => seedZ K H n (actionForms (Fd.W m')) i) j (f.toFine K.b)
  set Q : ZPoly N := avgLevel K H n Fd.W m' f j
  have hdeg : ∀ Γe, ZPoly.DegLE (formalAvgZPer (gammaZ K (Kseq K.params m')) Γe (jZ K (Kseq K.params m'))
      (fun i => seedZ K H n (actionForms (Fd.W m')) i) j (f.toFine K.b)) (d + j) := fun Γe =>
    FZ.avg_deg _ Γe _ _ (fun i e he => SB.seed_degLE H _ i e he) j _ d (fun e he => Lib.Ward.toFine_zero_of f e (hf e he))
  have hP : P.DegLE (d + j) := hdeg _
  have hQ : Q.DegLE (d + j) := by
    show ZPoly.DegLE (formalAvgZ _ _ _ j _) (d + j)
    rw [← avgPer_self]
    exact hdeg _
  have hA : ∀ e, ‖periodic Lc B e‖ ≤ ρ := fun e => hB _
  have hfin : ZPoly.wnorm ν' (P - Q) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw
  rw [eval_sub P Q hP hQ _ hsum (value_summable hν'.le _ hfin _ hA)]
  have hPQ : ZPoly.DegLE (P - Q) (d + j) := fun e he => by rw [Pi.sub_apply, hP e he, hQ e he, sub_zero]
  have h1 := (value_le hν'.le (P - Q) hPQ (periodic Lc B) hρ hA).trans (mul_le_mul_right hw _)
  have ha : (Fintype.card (LieIdx N) : ℝ≥0∞) + 1 = ENNReal.ofReal a := by
    rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  have ha0 : 0 ≤ a := by positivity
  rw [ha, ← ENNReal.ofReal_pow ha0, ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), Real.enorm_eq_ofReal_abs] at h1
  have h2 : a ^ (d + j) * (1 + ρ) ^ (d + j) * (C * Real.exp (-(c * (Lf : ℝ)))) ≤
      a ^ (d + j) * max C 0 * Real.exp (-(c * (Lf : ℝ))) * (1 + ρ) ^ (d + j) := by
    have h3 : C * Real.exp (-(c * (Lf : ℝ))) ≤ max C 0 * Real.exp (-(c * (Lf : ℝ))) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq (by ring))
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h1.trans (ENNReal.ofReal_le_ofReal h2))

end YMFlow.M2.Proofs.FormalTorus.ES
