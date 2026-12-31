module

public import YMFlow.M2.Proofs.Contraction.Sym
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import YMFlow.M1.Defs.Forms
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.Series.Series03
public import YMFlow.Lib.Taylor.Taylor13
import YMFlow.Lib.Taylor.Taylor16

/-!
# t.contraction: the difference of the derivatives along a line (10:113-118)

For a field `B` with finite support `S`,
`D^j𝓡(Q+B) − D^j𝓡(Q) = ∫₀¹ Σ_{g∈S} D^{j+1}𝓡(Q+sB)[B_g at g, ·] ds`, termwise by the fundamental theorem
and then by (e.decay) for the sum over the terms (`line`). For `j ≥ 1` the row norm of the left side is at
most `dim·M` times the supremum of the row norms of order `j+1` on the segment (`row_line`).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Contraction

open YMFlow YMFlow.M2

variable {N : ℕ} {β : ℝ} (R : WeaklyLocal N β)

theorem projF_line (t : Pt ℤ × Finset (Link ℤ)) (Q B : Field ℤ (Lie N)) (s : ℝ) :
    Lib.Taylor.projF β t (Q + s • B) = Lib.Taylor.projF β t Q + s • Lib.Taylor.projF β t B := by
  funext l
  simp only [Lib.Taylor.projF, Pi.add_apply, Pi.smul_apply, smul_add]
  rw [smul_comm]

theorem projF_eq_sum (t : Pt ℤ × Finset (Link ℤ)) {S : Finset (Link ℤ)} {B : Field ℤ (Lie N)}
    (hB : ∀ g ∉ S, B g = 0) : Lib.Taylor.projF β t B = ∑ g ∈ S, Lib.Taylor.projF β t (atLink g (B g)) := by
  funext l
  simp only [Lib.Taylor.projF, Finset.sum_apply, ← Finset.smul_sum, atLink]
  congr 1
  by_cases h : ((l.1.1 + t.1, l.1.2) : Link ℤ) ∈ S
  · rw [Finset.sum_eq_single_of_mem _ h fun g _ hg => by simp [hg.symm]]
    simp
  · rw [hB _ h, Finset.sum_eq_zero fun g hg => ?_]
    have : ((l.1.1 + t.1, l.1.2) : Link ℤ) ≠ g := fun he => h (he ▸ hg)
    simp [this]

theorem iterCLM_hasDerivAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → ℝ}
    (hG : ContDiff ℝ 3 G) {j : ℕ} (hj : j < 3) (x v : E) (w : Fin j → E) (s : ℝ) :
    HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ j G (x + s • v) w)
      (iteratedFDeriv ℝ (j + 1) G (x + s • v) (Fin.cons v w)) s := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ j G) (x + s • v) :=
    (hG.differentiable_iteratedFDeriv (by exact_mod_cast hj)) _
  have hl : HasDerivAt (fun s : ℝ => x + s • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  have h1 := hd.hasFDerivAt.comp_hasDerivAt s hl
  have h2 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E) ℝ w).hasFDerivAt.comp_hasDerivAt s h1
  rw [iteratedFDeriv_succ_apply_left]
  exact h2

/-- The derivative of a derivative of a term along a line with finite support. -/
theorem dirDeriv_line_hasDerivAt {j : ℕ} (hj : j < 3) (t : Pt ℤ × Finset (Link ℤ))
    (Q : Field ℤ (Lie N)) {S : Finset (Link ℤ)} {B : Field ℤ (Lie N)} (hB : ∀ g ∉ S, B g = 0)
    (es : Fin j → Link ℤ) (Xs : Fin j → Lie N) (s : ℝ) :
    HasDerivAt (fun s : ℝ => dirDeriv (R.term t) (Q + s • B) es Xs)
      (∑ g ∈ S, dirDeriv (R.term t) (Q + s • B) (Fin.cons g es : Fin (j + 1) → Link ℤ)
        (Fin.cons (B g) Xs : Fin (j + 1) → Lie N)) s := by
  have h := iterCLM_hasDerivAt (Lib.Taylor.contDiff_gX (R.smooth t.2)) hj (Lib.Taylor.projF β t Q) (Lib.Taylor.projF β t B)
    (fun i => Lib.Taylor.projF β t (atLink (es i) (Xs i))) s
  simp_rw [Lib.Taylor.dirDeriv_term_eq R hj.le, projF_line]
  refine h.congr_deriv ?_
  set w : Fin j → (t.2 → Lie N) := fun i => Lib.Taylor.projF β t (atLink (es i) (Xs i))
  set m := iteratedFDeriv ℝ (j + 1) (Lib.Taylor.gX (R.a t.2) t.2) (Lib.Taylor.projF β t Q + s • Lib.Taylor.projF β t B) with hm
  have hu : ∀ Z, m (Fin.cons Z w : Fin (j + 1) → _) =
      m.toMultilinearMap.toLinearMap (Fin.cons 0 w : Fin (j + 1) → _) 0 Z := fun Z => by
    rw [MultilinearMap.toLinearMap_apply, Fin.update_cons_zero]; rfl
  clear_value m
  rw [hu, projF_eq_sum t hB, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← hu, hm, Lib.Taylor.dirDeriv_term_eq R (by omega), projF_line]
  congr 1
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

theorem continuous_dirDeriv_line {j : ℕ} (hj : j ≤ 3) (t : Pt ℤ × Finset (Link ℤ))
    (Q B : Field ℤ (Lie N)) (es : Fin j → Link ℤ) (Xs : Fin j → Lie N) :
    Continuous fun s : ℝ => dirDeriv (R.term t) (Q + s • B) es Xs := by
  simp_rw [Lib.Taylor.dirDeriv_term_eq R hj, projF_line]
  have h := (Lib.Taylor.contDiff_gX (R.smooth t.2)).continuous_iteratedFDeriv (m := j) (by exact_mod_cast hj)
  exact (continuous_eval_const _).comp (h.comp (by fun_prop))

section Line

variable {c C : ℝ} (hdec : HasDecayOf R.a β c C) {j : ℕ} (hj : j < 3) (Q : Field ℤ (Lie N))
  {S : Finset (Link ℤ)} {B : Field ℤ (Lie N)} (hB : ∀ g ∉ S, B g = 0) (es : Fin j → Link ℤ)
  (Xs : Fin j → Lie N)

include hB in
theorem term_line (t : Pt ℤ × Finset (Link ℤ)) (hj : j < 3) :
    dirDeriv (R.term t) (Q + B) es Xs - dirDeriv (R.term t) Q es Xs =
      ∫ s in (0 : ℝ)..1, ∑ g ∈ S, dirDeriv (R.term t) (Q + s • B) (Fin.cons g es : Fin (j + 1) → Link ℤ)
        (Fin.cons (B g) Xs : Fin (j + 1) → Lie N) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => dirDeriv_line_hasDerivAt R hj t Q hB es Xs s)]
  · simp
  · exact (continuous_finsetSum _ fun g _ => continuous_dirDeriv_line R (by omega) t Q B _ _).intervalIntegrable _ _

include hdec hj hB in
/-- **The line formula.** -/
theorem line :
    (∑' t, (dirDeriv (R.term t) (Q + B) es Xs - dirDeriv (R.term t) Q es Xs) =
      ∫ s in (0 : ℝ)..1, ∑ g ∈ S, R.deriv (Q + s • B) (Fin.cons g es : Fin (j + 1) → Link ℤ)
        (Fin.cons (B g) Xs : Fin (j + 1) → Lie N)) ∧
    Summable fun t => dirDeriv (R.term t) (Q + B) es Xs - dirDeriv (R.term t) Q es Xs := by
  set φ : Pt ℤ × Finset (Link ℤ) → ℝ → ℝ := fun t s => ∑ g ∈ S,
    dirDeriv (R.term t) (Q + s • B) (Fin.cons g es : Fin (j + 1) → Link ℤ)
      (Fin.cons (B g) Xs : Fin (j + 1) → Lie N)
  have hc : ∀ t, Continuous (φ t) := fun t =>
    continuous_finsetSum _ fun g _ => continuous_dirDeriv_line R (by omega) t Q B _ _
  set K0 : ℝ≥0∞ := ∑ g ∈ S, (∏ i, ‖(Fin.cons (B g) Xs : Fin (j + 1) → Lie N) i‖ₑ) *
    ENNReal.ofReal (C * β ^ C)
  have hK0 : K0 ≠ ∞ := ENNReal.sum_ne_top.2 fun g _ =>
    ENNReal.mul_ne_top (Lib.Taylor.prod_enorm_ne_top _) ENNReal.ofReal_ne_top
  have hpt : ∀ s, ∑' t, ‖φ t s‖ₑ ≤ K0 := fun s => by
    refine (ENNReal.tsum_le_tsum fun t => enorm_sum_le _ _).trans ?_
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    exact Finset.sum_le_sum fun g _ => Lib.Taylor.tsum_enorm_dirDeriv_le R hdec hj _ _ _
  have hfin : ∑' t, ∫⁻ s in Set.Ioc (0 : ℝ) 1, ‖φ t s‖ₑ ≤ K0 := by
    rw [← lintegral_tsum fun t => (hc t).measurable.enorm.aemeasurable]
    calc _ ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) 1, K0 := lintegral_mono fun s => hpt s
      _ = K0 := by simp
  have hsumφ : ∀ s, ∑' t, φ t s = ∑ g ∈ S, R.deriv (Q + s • B)
      (Fin.cons g es : Fin (j + 1) → Link ℤ) (Fin.cons (B g) Xs : Fin (j + 1) → Lie N) := fun s =>
    Summable.tsum_finsetSum fun g _ => summable_deriv R hdec hj _ _ _
  have hterm : ∀ t, dirDeriv (R.term t) (Q + B) es Xs - dirDeriv (R.term t) Q es Xs =
      ∫ s in Set.Ioc (0 : ℝ) 1, φ t s := fun t => by
    rw [term_line R Q hB es Xs t hj, intervalIntegral.integral_of_le zero_le_one]
  constructor
  · simp_rw [hterm, ← hsumφ]
    rw [intervalIntegral.integral_of_le zero_le_one,
      integral_tsum (fun t => (hc t).aestronglyMeasurable) (ne_top_of_le_ne_top hK0 hfin)]
  · simp_rw [hterm]
    exact Summable.of_enorm (ne_top_of_le_ne_top hK0
      ((ENNReal.tsum_le_tsum fun t => enorm_integral_le_lintegral_enorm _).trans hfin))

end Line

/-- The line formula for the derivatives of order one and two. -/
theorem deriv_line {c C : ℝ} (hdec : HasDecayOf R.a β c C) {l' : ℕ} (hl : l' + 1 < 3)
    (Q : Field ℤ (Lie N)) {S : Finset (Link ℤ)} {B : Field ℤ (Lie N)} (hB : ∀ g ∉ S, B g = 0)
    (es : Fin (l' + 1) → Link ℤ) (Xs : Fin (l' + 1) → Lie N) :
    R.deriv (Q + B) es Xs - R.deriv Q es Xs =
      ∫ s in (0 : ℝ)..1, ∑ g ∈ S, R.deriv (Q + s • B) (Fin.cons g es : Fin (l' + 2) → Link ℤ)
        (Fin.cons (B g) Xs : Fin (l' + 2) → Lie N) := by
  rw [← (line R hdec hl Q hB es Xs).1]
  unfold WeaklyLocal.deriv
  rw [(summable_deriv R hdec (by omega) _ es Xs).tsum_sub (summable_deriv R hdec (by omega) _ es Xs)]

/-! ## The row norm of the difference -/

theorem tupleDiam_cons_le {l : ℕ} (e g : Link ℤ) (es : Fin l → Link ℤ) :
    tupleDiam (Fin.cons e es : Fin (l + 1) → Link ℤ) ≤
      tupleDiam (Fin.cons e (Fin.cons g es : Fin (l + 1) → Link ℤ) : Fin (l + 2) → Link ℤ) := by
  unfold tupleDiam
  refine Finset.sup_le fun p _ => ?_
  have hκ : ∀ i : Fin (l + 1), ∃ k : Fin (l + 2), (Fin.cons e es : Fin (l + 1) → Link ℤ) i =
      (Fin.cons e (Fin.cons g es : Fin (l + 1) → Link ℤ) : Fin (l + 2) → Link ℤ) k := by
    intro i
    refine Fin.cases ⟨0, rfl⟩ (fun i => ⟨i.succ.succ, rfl⟩) i
  obtain ⟨a, ha⟩ := hκ p.1
  obtain ⟨b, hb⟩ := hκ p.2
  rw [ha, hb]
  exact Finset.le_sup (f := fun st : Fin (l + 2) × Fin (l + 2) =>
    ldist ((Fin.cons e (Fin.cons g es : Fin (l + 1) → Link ℤ) : Fin (l + 2) → Link ℤ) st.1)
      ((Fin.cons e (Fin.cons g es : Fin (l + 1) → Link ℤ) : Fin (l + 2) → Link ℤ) st.2))
    (Finset.mem_univ (a, b))

theorem measurable_coordDerivMax_line {j : ℕ} (hj : j ≤ 3) (Q B : Field ℤ (Lie N))
    (es : Fin j → Link ℤ) :
    Measurable fun s : ℝ => coordDerivMax (fun Xs => R.deriv (Q + s • B) es Xs) := by
  unfold coordDerivMax
  refine Measurable.iSup fun as => ?_
  have hm : Measurable fun s : ℝ => R.deriv (Q + s • B) es (fun i => lieBasis N (as i)) :=
    Measurable.tsum fun t => (continuous_dirDeriv_line R hj t Q B _ _).measurable
  exact hm.nnnorm.coe_nnreal_ennreal

section Row

variable {c C : ℝ} (hdec : HasDecayOf R.a β c C) {l' : ℕ} (hl : l' + 1 < 3)
    (Q : Field ℤ (Lie N)) {S : Finset (Link ℤ)} {B : Field ℤ (Lie N)} (hB : ∀ g ∉ S, B g = 0)
    {M : ℝ} (hM : ∀ g, ‖B g‖ ≤ M)

include hdec hl hB hM in
theorem coordDerivMax_line (e : Link ℤ) (es : Fin l' → Link ℤ) :
    coordDerivMax (fun Xs => R.deriv (Q + B) (Fin.cons e es : Fin (l' + 1) → Link ℤ) Xs -
        R.deriv Q (Fin.cons e es : Fin (l' + 1) → Link ℤ) Xs) ≤
      ∫⁻ s in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (Fintype.card (LieIdx N) * M) * ∑ g ∈ S,
        coordDerivMax (fun Xs => R.deriv (Q + s • B)
          (Fin.cons e (Fin.cons g es : Fin (l' + 1) → Link ℤ) : Fin (l' + 2) → Link ℤ) Xs) := by
  rw [Lib.Gaussian.coordDerivMax_eq]
  refine iSup_le fun as => ?_
  rw [deriv_line R hdec hl Q hB, intervalIntegral.integral_of_le zero_le_one]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun s => ?_)
  refine (enorm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun g _ => enorm_deriv_cons_le R hdec hl _ g e es (hM g) as

include hdec hl hB hM in
/-- **The row norm of the difference** is at most `dim·M` times the bound of the next order. -/
theorem row_line (e : Link ℤ) {D : ℝ} (hD : 0 ≤ D) {T : ℝ≥0∞}
    (hT : ∀ s ∈ Set.Ioc (0 : ℝ) 1, wlRowNorm R (l' + 1) (Q + s • B) e D ≤ T) :
    coefRowNorm (l' := l') (fun es Xs => R.deriv (Q + B) es Xs - R.deriv Q es Xs) e D ≤
      ENNReal.ofReal (Fintype.card (LieIdx N) * M) * T := by
  set a := ENNReal.ofReal (Fintype.card (LieIdx N) * M)
  set w : (Fin l' → Link ℤ) → ℝ≥0∞ := fun es =>
    ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e es : Fin (l' + 1) → Link ℤ) : ℝ)) ^ D)
  set d : ℝ → Link ℤ → (Fin l' → Link ℤ) → ℝ≥0∞ := fun s g es =>
    coordDerivMax (fun Xs => R.deriv (Q + s • B)
      (Fin.cons e (Fin.cons g es : Fin (l' + 1) → Link ℤ) : Fin (l' + 2) → Link ℤ) Xs)
  have hdm : ∀ g es, Measurable fun s => d s g es := fun g es =>
    measurable_coordDerivMax_line R (by omega) Q B _
  have hm : ∀ es, Measurable fun s => a * ∑ g ∈ S, d s g es := fun es =>
    measurable_const.mul (Finset.measurable_fun_sum _ fun g _ => hdm g es)
  unfold coefRowNorm
  calc _ ≤ ∑' es, ∫⁻ s in Set.Ioc (0 : ℝ) 1, w es * (a * ∑ g ∈ S, d s g es) := by
        refine ENNReal.tsum_le_tsum fun es => ?_
        rw [lintegral_const_mul _ (hm es)]
        exact mul_le_mul_right (coordDerivMax_line R hdec hl Q hB hM e es) _
    _ = ∫⁻ s in Set.Ioc (0 : ℝ) 1, ∑' es, w es * (a * ∑ g ∈ S, d s g es) :=
        (lintegral_tsum fun es => ((hm es).const_mul _).aemeasurable).symm
    _ ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) 1, a * T := by
        refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
        simp_rw [mul_left_comm (w _) a]
        rw [ENNReal.tsum_mul_left]
        refine mul_le_mul_right (le_trans ?_ (hT s hs)) _
        unfold wlRowNorm coefRowNorm
        rw [Lib.Series.tsum_cons, ENNReal.tsum_comm]
        refine ENNReal.tsum_le_tsum fun es => ?_
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun g _ => ?_).trans (ENNReal.sum_le_tsum S)
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        refine Real.rpow_le_rpow (by positivity) ?_ hD
        have := tupleDiam_cons_le e g es
        have : (tupleDiam (Fin.cons e es : Fin (l' + 1) → Link ℤ) : ℝ) ≤ tupleDiam
          (Fin.cons e (Fin.cons g es : Fin (l' + 1) → Link ℤ) : Fin (l' + 2) → Link ℤ) := by
          exact_mod_cast this
        linarith
    _ = a * T := by simp

end Row

end YMFlow.M2.Proofs.Contraction
