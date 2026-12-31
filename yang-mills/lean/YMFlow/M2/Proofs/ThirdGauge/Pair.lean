module

public import YMFlow.M2.Proofs.ThirdGauge.Growth
public import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.SUChart.SUChart04
import YMFlow.Lib.Series.Series03
public import YMFlow.Lib.Taylor.Taylor13
import YMFlow.Lib.Taylor.Taylor16
public import YMFlow.Lib.Taylor.Taylor24

/-!
# x.thirdgauge: the pairings `D³𝓡(Y)[A_1, A_2, A_3]` (10:280-283)

For arguments `A_s = a_s X_s` (a scalar field `a_s` times a fixed vector; the fields `J_{k,m-k}B_s` are
of this form) the pairing is `qform R Y a Xs = Σ_fs Π_s a_s(f_s) D³𝓡(Y)(fs)[Xs]`. With the termwise
bound of l.localisation `Bound` its series converges absolutely, it is bounded uniformly in `Y`, and it
is a measurable function of `Y`. Expansion of the directions in the basis `lieBasis` (multilinearity).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.ThirdGauge

open YMFlow YMFlow.M2

variable {N : ℕ}

/-! ## Weighted sums over triples of links -/

theorem prod_cons_three {α : Type} (w : Fin 3 → α → ℝ≥0∞) (f0 : α) (es : Fin 2 → α) :
    ∏ s, w s ((Fin.cons f0 es : Fin 3 → α) s) = w 0 f0 * (w 1 (es 0) * w 2 (es 1)) := by
  rw [Fin.prod_univ_three]
  simp only [Fin.cons_zero]
  rw [mul_assoc]
  rfl

/-- `Σ_fs Π_s w_s(f_s) G(fs) ≤ W₁ W₂ Σ_{f₀} w₀(f₀) Σ_{e₂,e₃} G(f₀,e₂,e₃)`. -/
theorem tsum_weighted_le (w : Fin 3 → Link ℤ → ℝ≥0∞) {W1 W2 : ℝ≥0∞} (hw1 : ∀ f, w 1 f ≤ W1)
    (hw2 : ∀ f, w 2 f ≤ W2) (G : (Fin 3 → Link ℤ) → ℝ≥0∞) :
    ∑' fs, (∏ s, w s (fs s)) * G fs ≤
      W1 * W2 * ∑' f0, w 0 f0 * ∑' es : Fin 2 → Link ℤ, G (Fin.cons f0 es) := by
  rw [Lib.Series.tsum_cons, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun f0 => ?_
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun es => ?_
  rw [prod_cons_three]
  calc w 0 f0 * (w 1 (es 0) * w 2 (es 1)) * G (Fin.cons f0 es) ≤
      w 0 f0 * (W1 * W2) * G (Fin.cons f0 es) := by gcongr <;> simp [hw1, hw2]
    _ = W1 * W2 * (w 0 f0 * G (Fin.cons f0 es)) := by ring

/-- The row sum of the termwise sizes is at most the termwise row norm with `D = 1`. -/
theorem rowG_le_termRowSum {β : ℝ} (R : WeaklyLocal N β) (A : Field ℤ (Lie N)) (e : Link ℤ) :
    ∑' es : Fin 2 → Link ℤ, ∑' t, dirDerivSup (R.term t) A (Fin.cons e es : Fin 3 → Link ℤ) ≤
      termRowSum R Set.univ 2 A e 1 := by
  unfold termRowSum
  refine ENNReal.tsum_le_tsum fun es => ?_
  rw [tsum_univ (f := fun t => dirDerivSup (R.term t) A (Fin.cons e es : Fin 3 → Link ℤ))]
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e es : Fin 3 → Link ℤ) : ℝ)) ^ (1 : ℝ)) := by
    rw [Real.rpow_one, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by have : (0 : ℝ) ≤ _ := Nat.cast_nonneg
                                          (tupleDiam (Fin.cons e es : Fin 3 → Link ℤ)); linarith)
  calc _ = 1 * ∑' t, dirDerivSup (R.term t) A (Fin.cons e es : Fin 3 → Link ℤ) := (one_mul _).symm
    _ ≤ _ := by gcongr

/-! ## The terms in arbitrary directions -/

section Deriv

variable {β : ℝ} (R : WeaklyLocal N β)

theorem projF_atLink_sum (t : Pt ℤ × Finset (Link ℤ)) (e : Link ℤ) (c : LieIdx N → ℝ)
    (v : LieIdx N → Lie N) :
    Lib.Taylor.projF β t (atLink e (∑ α, c α • v α)) = ∑ α, c α • Lib.Taylor.projF β t (atLink e (v α)) := by
  funext l
  simp only [Lib.Taylor.projF, atLink, Finset.sum_apply, Pi.smul_apply]
  by_cases hl : ((l.1.1 + t.1, l.1.2) : Link ℤ) = e
  · rw [hl]; simp [Finset.smul_sum, smul_comm (β ^ (-(1 : ℝ) / 2))]
  · simp [hl]

/-- The coordinates of a vector in `lieBasis`. -/
@[expose] def cf (Xs : Fin 3 → Lie N) (as : Fin 3 → LieIdx N) : ℝ :=
  ∏ s, inner ℝ (lieBasis N (as s)) (Xs s)

theorem abs_cf_le {Xs : Fin 3 → Lie N} (hX : ∀ s, ‖Xs s‖ ≤ 1) (as : Fin 3 → LieIdx N) :
    |cf Xs as| ≤ 1 := by
  unfold cf
  rw [Finset.abs_prod]
  refine Finset.prod_le_one (fun s _ => abs_nonneg _) fun s _ => ?_
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [Lib.SUChart.norm_lieBasis, one_mul]; exact hX s

theorem dirDeriv_term_expand (t : Pt ℤ × Finset (Link ℤ)) (A : Field ℤ (Lie N))
    (es : Fin 3 → Link ℤ) (Xs : Fin 3 → Lie N) :
    dirDeriv (R.term t) A es Xs = ∑ as : Fin 3 → LieIdx N, cf Xs as * dirDeriv (R.term t) A es (Lib.Gaussian.bas as) := by
  classical
  have hX : Xs = fun s => ∑ α, inner ℝ (lieBasis N α) (Xs s) • lieBasis N α := by
    funext s; exact ((lieBasis N).sum_repr' (Xs s)).symm
  rw [Lib.Taylor.dirDeriv_term_eq R le_rfl]
  conv_lhs => rw [hX]
  simp_rw [projF_atLink_sum, ContinuousMultilinearMap.map_sum, ContinuousMultilinearMap.map_smul_univ,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun as _ => ?_
  rw [Lib.Taylor.dirDeriv_term_eq R le_rfl]
  rfl

end Deriv

/-! ## The pairing -/

section Pair

variable {β c C KR : ℝ} (R : WeaklyLocal N β)

/-- `‖qform‖` and its series, termwise. -/
theorem tsum_enorm_qform_le (A : Field ℤ (Lie N)) (a : Fin 3 → Link ℤ → ℝ) (Ys : Fin 3 → Lie N)
    {W0 W1 W2 : ℝ≥0∞} (hw0 : ∑' f, ENNReal.ofReal |a 0 f| ≤ W0)
    (hw1 : ∀ f, ENNReal.ofReal |a 1 f| ≤ W1) (hw2 : ∀ f, ENNReal.ofReal |a 2 f| ≤ W2)
    (hR : ∀ e, ∑' es : Fin 2 → Link ℤ, ∑' t, dirDerivSup (R.term t) A (Fin.cons e es : Fin 3 → Link ℤ) ≤
      ENNReal.ofReal KR) :
    ∑' fs : Fin 3 → Link ℤ, ‖(∏ s, a s (fs s)) * R.deriv A fs Ys‖ₑ ≤
      (∏ i, ‖Ys i‖ₑ) * (W1 * W2 * (W0 * ENNReal.ofReal KR)) := by
  have h1 : ∀ fs : Fin 3 → Link ℤ, ‖(∏ s, a s (fs s)) * R.deriv A fs Ys‖ₑ ≤
      (∏ i, ‖Ys i‖ₑ) * ((∏ s, ENNReal.ofReal |a s (fs s)|) * ∑' t, dirDerivSup (R.term t) A fs) := by
    intro fs
    rw [enorm_mul, Real.enorm_eq_ofReal_abs, Finset.abs_prod,
      ENNReal.ofReal_prod_of_nonneg fun s _ => abs_nonneg _]
    calc (∏ s, ENNReal.ofReal |a s (fs s)|) * ‖R.deriv A fs Ys‖ₑ ≤
        (∏ s, ENNReal.ofReal |a s (fs s)|) * ((∏ i, ‖Ys i‖ₑ) * ∑' t, dirDerivSup (R.term t) A fs) := by
          gcongr; exact Lib.Taylor.enorm_deriv_le_tsum R le_rfl A fs Ys
      _ = _ := by ring
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_mul_left]
  gcongr
  refine (tsum_weighted_le (fun s f => ENNReal.ofReal |a s f|) hw1 hw2 _).trans ?_
  gcongr
  calc ∑' f0, ENNReal.ofReal |a 0 f0| * ∑' es : Fin 2 → Link ℤ,
        ∑' t, dirDerivSup (R.term t) A (Fin.cons f0 es : Fin 3 → Link ℤ)
      ≤ ∑' f0, ENNReal.ofReal |a 0 f0| * ENNReal.ofReal KR := ENNReal.tsum_le_tsum fun f0 => by
        gcongr; exact hR f0
    _ ≤ W0 * ENNReal.ofReal KR := by rw [ENNReal.tsum_mul_right]; gcongr

theorem summable_qform (A : Field ℤ (Lie N)) (a : Fin 3 → Link ℤ → ℝ) (Ys : Fin 3 → Lie N)
    {W0 W1 W2 : ℝ≥0∞} (hW : W0 ≠ ⊤ ∧ W1 ≠ ⊤ ∧ W2 ≠ ⊤) (hw0 : ∑' f, ENNReal.ofReal |a 0 f| ≤ W0)
    (hw1 : ∀ f, ENNReal.ofReal |a 1 f| ≤ W1) (hw2 : ∀ f, ENNReal.ofReal |a 2 f| ≤ W2)
    (hR : ∀ e, ∑' es : Fin 2 → Link ℤ, ∑' t, dirDerivSup (R.term t) A (Fin.cons e es : Fin 3 → Link ℤ) ≤
      ENNReal.ofReal KR) :
    Summable fun fs : Fin 3 → Link ℤ => (∏ s, a s (fs s)) * R.deriv A fs Ys := by
  refine Summable.of_enorm (ne_top_of_le_ne_top ?_ (tsum_enorm_qform_le R A a Ys hw0 hw1 hw2 hR))
  exact ENNReal.mul_ne_top (Lib.Taylor.prod_enorm_ne_top Ys) (ENNReal.mul_ne_top (ENNReal.mul_ne_top hW.2.1 hW.2.2)
    (ENNReal.mul_ne_top hW.1 ENNReal.ofReal_ne_top))

theorem enorm_qform_le (A : Field ℤ (Lie N)) (a : Fin 3 → Link ℤ → ℝ) (Ys : Fin 3 → Lie N)
    {W0 W1 W2 : ℝ≥0∞} (hw0 : ∑' f, ENNReal.ofReal |a 0 f| ≤ W0)
    (hw1 : ∀ f, ENNReal.ofReal |a 1 f| ≤ W1) (hw2 : ∀ f, ENNReal.ofReal |a 2 f| ≤ W2)
    (hR : ∀ e, ∑' es : Fin 2 → Link ℤ, ∑' t, dirDerivSup (R.term t) A (Fin.cons e es : Fin 3 → Link ℤ) ≤
      ENNReal.ofReal KR) :
    ‖Lib.Taylor.qform R A a Ys‖ₑ ≤ (∏ i, ‖Ys i‖ₑ) * (W1 * W2 * (W0 * ENNReal.ofReal KR)) :=
  enorm_tsum_le_tsum_enorm.trans (tsum_enorm_qform_le R A a Ys hw0 hw1 hw2 hR)

theorem measurable_qform (a : Fin 3 → Link ℤ → ℝ) (Ys : Fin 3 → Lie N) :
    Measurable fun A : Field ℤ (Lie N) => Lib.Taylor.qform R A a Ys :=
  Measurable.tsum fun fs => measurable_const.mul (Lib.Taylor.measurable_deriv R le_rfl fs Ys)

/-- Expansion of the directions in the basis. -/
theorem qform_expand (A : Field ℤ (Lie N)) (a : Fin 3 → Link ℤ → ℝ) (Xs : Fin 3 → Lie N)
    (hs : ∀ as : Fin 3 → LieIdx N, Summable fun fs : Fin 3 → Link ℤ =>
      (∏ s, a s (fs s)) * R.deriv A fs (Lib.Gaussian.bas as))
    (ht : ∀ (fs : Fin 3 → Link ℤ) (as : Fin 3 → LieIdx N),
      Summable fun t => dirDeriv (R.term t) A fs (Lib.Gaussian.bas as)) :
    Lib.Taylor.qform R A a Xs = ∑ as : Fin 3 → LieIdx N, cf Xs as * Lib.Taylor.qform R A a (Lib.Gaussian.bas as) := by
  have hd : ∀ fs : Fin 3 → Link ℤ, R.deriv A fs Xs =
      ∑ as : Fin 3 → LieIdx N, cf Xs as * R.deriv A fs (Lib.Gaussian.bas as) := by
    intro fs
    unfold WeaklyLocal.deriv
    simp_rw [dirDeriv_term_expand R _ A fs Xs]
    rw [Summable.tsum_finsetSum fun as _ => (ht fs as).mul_left _]
    exact Finset.sum_congr rfl fun as _ => tsum_mul_left
  unfold Lib.Taylor.qform
  simp_rw [hd, Finset.mul_sum]
  rw [Summable.tsum_finsetSum fun as _ => ((hs as).mul_left (cf Xs as)).congr fun fs => by ring]
  refine Finset.sum_congr rfl fun as _ => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun fs => by ring

end Pair

/-! ## The slots -/

/-- At the level `m` the columns are those of the identity: `qform = D³𝓡(B)(es)`. -/
theorem qform_idK {β : ℝ} (R : WeaklyLocal N β) (Y : Field ℤ (Lie N)) (es : Fin 3 → Link ℤ)
    (Ys : Fin 3 → Lie N) : Lib.Taylor.qform R Y (fun s f => Kern.idK f (es s)) Ys = R.deriv Y es Ys := by
  unfold Lib.Taylor.qform
  rw [tsum_eq_single es fun fs hfs => by rw [Lib.Taylor.prod_idK, if_neg hfs, zero_mul], Lib.Taylor.prod_idK, if_pos rfl,
    one_mul]

end YMFlow.M2.Proofs.ThirdGauge
