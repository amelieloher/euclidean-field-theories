module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.Haar.Haar02
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Taylor.Taylor04
public import YMFlow.Lib.Taylor.Taylor13
public import YMFlow.Lib.Taylor.Taylor15

/-!
# YMFlow.Lib.Taylor.Taylor16

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.JetForm.Value`
- `YMFlow.M2.Proofs.Localisation.Meas`
- `YMFlow.M2.Proofs.Smoothing.Expect`
- `YMFlow.M2.Proofs.TaylorRules.PartB`
- `YMFlow.M2.Proofs.BypartsP.TermW`
- `YMFlow.M2.Proofs.CovOps.LinField`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The even orders of a sum over `k ≤ M`, reindexed by `k = 2i`. -/
theorem sum_range_even (M n : ℕ) (hM : M ≤ n) (g : ℕ → ℕ → ℝ) :
    ∑ k ∈ Finset.range (M + 1), (if 2 ∣ k then g (k / 2) (M - k) else 0) =
      ∑ i ∈ Finset.range (n + 1), if 2 * i ≤ M then g i (M - 2 * i) else 0 := by
  have h1 : ∀ k ∈ Finset.range (M + 1), (if 2 ∣ k then g (k / 2) (M - k) else 0) =
      ∑ i ∈ Finset.range (n + 1), if k = 2 * i then g i (M - 2 * i) else 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    split_ifs with h2
    · obtain ⟨i, rfl⟩ := h2
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'
        exact if_neg (by omega)
      · intro h
        exact absurd (Finset.mem_range.2 (by omega)) h
    · refine (Finset.sum_eq_zero fun i _ => if_neg ?_).symm
      rintro rfl
      exact h2 (dvd_mul_right 2 i)
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_range]
  split_ifs <;> first | rfl | omega

/-- The degree-`l` term of the jet side as the same finite sum. -/
theorem jet_term_eq {q : ℕ} (a : ℕ → ℝ) (W' : Fin (q + 1) → LocalAction N c Cj) (j l : ℕ)
    (B : Link ℤ →₀ Lie N) :
    ((l.factorial : ℝ))⁻¹ * (M2.jetComb q a (actionForms W') j l).evalFin (fun _ => B) =
      ∑ h ∈ Finset.range (q + 1), ∑ i ∈ Finset.range (j + 3),
        if 2 * h + 2 * i + l = j + 2 then M2.coupCoeff q a h i * Ecoef W' B h l else 0 := by
  unfold M2.jetComb
  split_ifs with hc
  · rw [evalFin_sum_smul, Finset.mul_sum, Finset.sum_comm]
    set H := (j + 2 - l) / 2 with hH
    have hi : ∀ i ∈ Finset.range (j + 3), (∑ h ∈ Finset.range (q + 1),
        if 2 * h + 2 * i + l = j + 2 then M2.coupCoeff q a h i * Ecoef W' B h l else 0) =
        if i ≤ H then M2.coupCoeff q a (H - i) i * Ecoef W' B (H - i) l else 0 := by
      intro i _
      split_ifs with hiH
      · by_cases hq : H - i < q + 1
        · rw [Finset.sum_eq_single (H - i)]
          · rw [if_pos (by omega)]
          · intro h _ hh
            exact if_neg (by omega)
          · intro h
            exact absurd (Finset.mem_range.2 hq) h
        · rw [Ecoef_of_lt W' B (by omega), mul_zero]
          refine Finset.sum_eq_zero fun h hh => if_neg ?_
          rw [Finset.mem_range] at hh
          omega
      · exact Finset.sum_eq_zero fun h _ => if_neg (by omega)
    rw [Finset.sum_congr rfl hi, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hf : (Finset.range (j + 3)).filter (fun i => i ≤ H) = Finset.range (H + 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Ecoef]
    ring
  · rw [YMFlow.Lib.Series.evalFin_zero, mul_zero]
    refine (Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun i _ => ?_).symm
    split_ifs with he
    · have hl : l = 0 := by omega
      rw [hl, Ecoef_zero_right, mul_zero]
    · rfl

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped ENNReal NNReal
open MeasureTheory
open YMFlow YMFlow.M2
variable {N : ℕ}
variable {β : ℝ} (R : WeaklyLocal N β)

theorem measurable_projF (t : Pt ℤ × Finset (Link ℤ)) : Measurable (projF (N := N) β t) :=
  measurable_pi_lambda _ fun l => by
    have h : Measurable fun A : Field ℤ (Lie N) => β ^ (-(1 : ℝ) / 2) • A (l.1.1 + t.1, l.1.2) :=
      (continuous_const_smul _).measurable.comp (measurable_pi_apply _)
    exact h

theorem measurable_dirDeriv_term {j : ℕ} (hj : j ≤ 3) (t : Pt ℤ × Finset (Link ℤ))
    (es : Fin j → Link ℤ) (Xs : Fin j → Lie N) :
    Measurable fun B => dirDeriv (R.term t) B es Xs := by
  simp_rw [dirDeriv_term_eq R hj t _ es Xs]
  have hc : Continuous fun y => iteratedFDeriv ℝ j (gX (R.a t.2) t.2) y
      (fun i => projF β t (atLink (es i) (Xs i))) :=
    (continuous_eval_const _).comp
      ((contDiff_gX (R.smooth t.2)).continuous_iteratedFDeriv (by exact_mod_cast hj))
  exact hc.measurable.comp (measurable_projF t)

/-- `A ↦ ‖D^l𝓡(A)‖_{e,D}` is measurable. -/
theorem measurable_wlRowNorm {l' : ℕ} (hl : l' < 3) (e : Link ℤ) (D : ℝ) :
    Measurable fun B => YMFlow.M2.wlRowNorm R l' B e D := by
  unfold YMFlow.M2.wlRowNorm YMFlow.M2.coefRowNorm
  refine Measurable.tsum fun es => measurable_const.mul ?_
  unfold coordDerivMax
  refine Measurable.iSup fun as => ?_
  have hm : Measurable fun B => R.deriv B (Fin.cons e es : Fin (l' + 1) → Link ℤ)
      (fun i => lieBasis N (as i)) :=
    Measurable.tsum fun t => measurable_dirDeriv_term R (by omega) t _ _
  exact hm.nnnorm.coe_nnreal_ennreal

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}
variable {β : ℝ} (R : WeaklyLocal N β)

theorem dirDeriv_term_smul {j : ℕ} (hj : j ≤ 3) (t : Pt ℤ × Finset (Link ℤ)) (B : Field ℤ (Lie N))
    (es : Fin j → Link ℤ) (c : Fin j → ℝ) (Ys : Fin j → Lie N) :
    dirDeriv (R.term t) B es (fun i => c i • Ys i) = (∏ i, c i) * dirDeriv (R.term t) B es Ys := by
  rw [dirDeriv_term_eq R hj, dirDeriv_term_eq R hj]
  have h : (fun i => projF β t (atLink (es i) (c i • Ys i))) =
      fun i => c i • projF β t (atLink (es i) (Ys i)) := by
    funext i l
    by_cases hl : ((l.1.1 + t.1, l.1.2) : Link ℤ) = es i
    · simp [projF, atLink, hl, smul_comm (β ^ (-(1 : ℝ) / 2)) (c i)]
    · simp [projF, atLink, hl]
  rw [h, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]

theorem enorm_dirDeriv_term_le {j : ℕ} (hj : j ≤ 3) (t : Pt ℤ × Finset (Link ℤ))
    (B : Field ℤ (Lie N)) (es : Fin j → Link ℤ) (Xs : Fin j → Lie N) :
    ‖dirDeriv (R.term t) B es Xs‖ₑ ≤ (∏ i, ‖Xs i‖ₑ) * dirDerivSup (R.term t) B es := by
  set Ys : Fin j → Lie N := fun i => ‖Xs i‖⁻¹ • Xs i
  have hX : Xs = fun i => ‖Xs i‖ • Ys i := by
    funext i
    by_cases h : Xs i = 0
    · simp [h]
    · simp [Ys, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h)]
  have hY : ∀ i, ‖Ys i‖ ≤ 1 := fun i => by
    by_cases h : Xs i = 0
    · simp [Ys, h]
    · simp [Ys, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
  calc ‖dirDeriv (R.term t) B es Xs‖ₑ
      = ‖(∏ i, ‖Xs i‖) * dirDeriv (R.term t) B es Ys‖ₑ := by
        conv_lhs => rw [hX]
        rw [dirDeriv_term_smul R hj]
    _ = (∏ i, ‖Xs i‖ₑ) * ‖dirDeriv (R.term t) B es Ys‖ₑ := by
        rw [enorm_mul, Real.enorm_eq_ofReal (Finset.prod_nonneg fun i _ => norm_nonneg _),
          ENNReal.ofReal_prod_of_nonneg fun i _ => norm_nonneg _]
        simp
    _ ≤ _ := by gcongr; exact enorm_dirDeriv_le _ _ _ _ hY

/-- (e.decay) with `R = 0`: the sum over the terms of the sizes of the derivatives at `es` is at most
`Cβ^C`, at every field. -/
theorem tsum_dirDerivSup_le {c C : ℝ} (hdec : HasDecayOf R.a β c C) {j' : ℕ} (hj : j' < 3)
    (B : Field ℤ (Lie N)) (es : Fin (j' + 1) → Link ℤ) :
    ∑' t, dirDerivSup (R.term t) B es ≤ ENNReal.ofReal (C * β ^ C) := by
  have h := hdec j' hj B (es 0) 0 le_rfl
  simp only [mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one] at h
  have hsupp : Function.support (fun t => dirDerivSup (R.term t) B es) ⊆
      {t : Pt ℤ × Finset (Link ℤ) | es 0 ∈ shiftLinks t.1 t.2 ∧
        ∃ f ∈ shiftLinks t.1 t.2, (0 : ℝ) ≤ (ldist (es 0) f : ℝ)} := by
    intro t ht
    have hmem : es 0 ∈ shiftLinks t.1 t.2 :=
      by_contra fun hn => ht (dirDerivSup_term_eq_zero R t B es 0 hn)
    exact ⟨hmem, es 0, hmem, Nat.cast_nonneg _⟩
  calc ∑' t, dirDerivSup (R.term t) B es
      = ∑' t : {t : Pt ℤ × Finset (Link ℤ) | es 0 ∈ shiftLinks t.1 t.2 ∧
          ∃ f ∈ shiftLinks t.1 t.2, (0 : ℝ) ≤ (ldist (es 0) f : ℝ)}, dirDerivSup (R.term t) B es :=
        (tsum_subtype_eq_of_support_subset hsupp).symm
    _ ≤ ∑' t : {t : Pt ℤ × Finset (Link ℤ) | es 0 ∈ shiftLinks t.1 t.2 ∧
          ∃ f ∈ shiftLinks t.1 t.2, (0 : ℝ) ≤ (ldist (es 0) f : ℝ)}, ∑' es' : Fin j' → Link ℤ,
          dirDerivSup (wlTerm R.a β t.1) B (Fin.cons (es 0) es') := by
        refine ENNReal.tsum_le_tsum fun t => ?_
        have hes : es = Fin.cons (es 0) (Fin.tail es) := (Fin.cons_self_tail es).symm
        calc dirDerivSup (R.term t.1) B es
            = dirDerivSup (wlTerm R.a β t.1) B (Fin.cons (es 0) (Fin.tail es)) := by
              rw [← hes]; rfl
          _ ≤ _ := ENNReal.le_tsum (f := fun es' : Fin j' → Link ℤ =>
              dirDerivSup (wlTerm R.a β t.1) B (Fin.cons (es 0) es')) (Fin.tail es)
    _ ≤ _ := h

/-- The sum over the terms of the sizes of the derivatives in the directions `Xs`. -/
theorem tsum_enorm_dirDeriv_le {c C : ℝ} (hdec : HasDecayOf R.a β c C) {j' : ℕ} (hj : j' < 3)
    (B : Field ℤ (Lie N)) (es : Fin (j' + 1) → Link ℤ) (Xs : Fin (j' + 1) → Lie N) :
    ∑' t, ‖dirDeriv (R.term t) B es Xs‖ₑ ≤ (∏ i, ‖Xs i‖ₑ) * ENNReal.ofReal (C * β ^ C) := by
  refine (ENNReal.tsum_le_tsum fun t => enorm_dirDeriv_term_le R (by omega) t B es Xs).trans ?_
  rw [ENNReal.tsum_mul_left]
  gcongr
  exact tsum_dirDerivSup_le R hdec hj B es

theorem prod_enorm_ne_top {j : ℕ} (Xs : Fin j → Lie N) : (∏ i, ‖Xs i‖ₑ) ≠ ∞ :=
  ENNReal.prod_ne_top fun _ _ => enorm_ne_top

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}
variable {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} {Z : Ω₀ → Field ℤ (Lie N)} {Γ : Kern}

theorem idK_act (A : Field ℤ (Lie N)) : Kern.idK.act A = A := by
  funext e
  simp [Kern.act, Kern.idK, ite_smul]

theorem prod_idK {l : ℕ} (e' es : Fin l → Link ℤ) :
    ∏ i, Kern.idK (e' i) (es i) = if e' = es then 1 else 0 := by
  split_ifs with h
  · subst h; simp [Kern.idK]
  · obtain ⟨i, hi⟩ : ∃ i, e' i ≠ es i := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Kern.idK, hi])

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}
variable {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} {Z : Ω₀ → Field ℤ (Lie N)} {Γ : Kern}
variable {β : ℝ} (R : WeaklyLocal N β)

theorem gaussDerivTerm_idK {l : ℕ} (A : Field ℤ (Lie N)) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N)
    (t : Pt ℤ × Finset (Link ℤ)) (e' : Fin l → Link ℤ) :
    gaussDerivTerm R Γ Kern.idK A es Xs t e' =
      if e' = es then gaussExpOn Γ (shiftLinks t.1 t.2) (fun Z' => dirDeriv (R.term t) (A + Z') es Xs)
      else 0 := by
  unfold gaussDerivTerm
  rw [prod_idK, idK_act]
  split_ifs with h
  · subst h; simp
  · simp

theorem injective_pairEs {l : ℕ} (es : Fin l → Link ℤ) :
    Function.Injective fun t : Pt ℤ × Finset (Link ℤ) => (t, es) :=
  fun _ _ h => (Prod.mk.inj h).1

theorem tsum_pairs_eq {l : ℕ} (es : Fin l → Link ℤ)
    (f : (Pt ℤ × Finset (Link ℤ)) × (Fin l → Link ℤ) → ℝ) (hf : ∀ p, p.2 ≠ es → f p = 0) :
    ∑' p, f p = ∑' t, f (t, es) := by
  refine ((injective_pairEs es).tsum_eq fun p hp => ?_).symm
  by_cases h : p.2 = es
  · exact ⟨p.1, Prod.ext rfl h.symm⟩
  · exact absurd (hf p h) hp

theorem summable_pairs_iff {l : ℕ} (es : Fin l → Link ℤ)
    (f : (Pt ℤ × Finset (Link ℤ)) × (Fin l → Link ℤ) → ℝ) (hf : ∀ p, p.2 ≠ es → f p = 0) :
    Summable f ↔ Summable fun t => f (t, es) := by
  refine ((injective_pairEs es).summable_iff fun p hp => ?_).symm
  by_cases h : p.2 = es
  · exact absurd ⟨p.1, Prod.ext rfl h.symm⟩ hp
  · exact hf p h

/-- The term `t` of `gaussDeriv` is `E_P[D𝔯_t(A + Z)]`. -/
theorem gaussExpOn_term_eq (hZ : IsCentredGaussianField P Z (scalarCov Γ)) {l : ℕ} (hl : l ≤ 3)
    (t : Pt ℤ × Finset (Link ℤ)) (A : Field ℤ (Lie N)) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) :
    gaussExpOn Γ (shiftLinks t.1 t.2) (fun Z' => dirDeriv (R.term t) (A + Z') es Xs) =
      ∫ ω, dirDeriv (R.term t) (A + Z ω) es Xs ∂P :=
  YMFlow.Lib.Haar.gaussExpOn_eq_integral hZ _ (g := fun X => dirDeriv (R.term t) X es Xs)
    (measurable_dirDeriv_term R hl t es Xs) (fun _ _ h => dirDeriv_term_congr R t h es Xs) A

/-- **`gaussDeriv` with the identity link is `E_P[D𝓡(A + Z)]`**, and the series of the expectations
converges absolutely. -/
theorem gaussDeriv_eq_integral [IsProbabilityMeasure P] (hZ : IsCentredGaussianField P Z (scalarCov Γ))
    {c C : ℝ} (hdec : HasDecayOf R.a β c C) {j' : ℕ} (hj : j' < 3) (A : Field ℤ (Lie N))
    (es : Fin (j' + 1) → Link ℤ) (Xs : Fin (j' + 1) → Lie N) :
    R.gaussDeriv Γ Kern.idK A es Xs = ∫ ω, R.deriv (A + Z ω) es Xs ∂P ∧
      GaussDerivSummable R Γ Kern.idK A es Xs := by
  have hm : ∀ t, Measurable fun ω => dirDeriv (R.term t) (A + Z ω) es Xs := fun t =>
    (measurable_dirDeriv_term R (by omega) t es Xs).comp ((YMFlow.Lib.Haar.measurable_add_field A).comp hZ.1)
  set K0 := (∏ i, ‖Xs i‖ₑ) * ENNReal.ofReal (C * β ^ C)
  have hK0 : K0 ≠ ∞ := ENNReal.mul_ne_top (prod_enorm_ne_top Xs) ENNReal.ofReal_ne_top
  have hsum : ∑' t, ∫⁻ ω, ‖dirDeriv (R.term t) (A + Z ω) es Xs‖ₑ ∂P ≤ K0 := by
    rw [← lintegral_tsum fun t => (hm t).enorm.aemeasurable]
    calc ∫⁻ ω, ∑' t, ‖dirDeriv (R.term t) (A + Z ω) es Xs‖ₑ ∂P ≤ ∫⁻ _, K0 ∂P :=
          lintegral_mono fun ω => tsum_enorm_dirDeriv_le R hdec hj _ es Xs
      _ = K0 := by simp
  have hterm := fun t => gaussExpOn_term_eq R hZ (by omega) t A es Xs
  refine ⟨?_, ?_⟩
  · unfold WeaklyLocal.gaussDeriv WeaklyLocal.deriv
    rw [tsum_pairs_eq es _ fun p hp => by simp [gaussDerivTerm_idK, hp], integral_tsum (fun t => (hm t).aestronglyMeasurable) (ne_top_of_le_ne_top hK0 hsum)]
    refine tsum_congr fun t => ?_
    simp only [gaussDerivTerm_idK, hterm, if_true]
  · unfold GaussDerivSummable
    rw [summable_pairs_iff es _ fun p hp => by simp [gaussDerivTerm_idK, hp]]
    have hle : ∀ t, ‖|gaussDerivTerm R Γ Kern.idK A es Xs t es|‖ₑ ≤
        ∫⁻ ω, ‖dirDeriv (R.term t) (A + Z ω) es Xs‖ₑ ∂P := fun t => by
      rw [Real.enorm_eq_ofReal_abs, abs_abs, ← Real.enorm_eq_ofReal_abs, gaussDerivTerm_idK,
        if_pos rfl, hterm]
      exact enorm_integral_le_lintegral_enorm _
    refine Summable.of_enorm ?_ (f := fun t => |gaussDerivTerm R Γ Kern.idK A es Xs t es|)
    exact ne_top_of_le_ne_top hK0 ((ENNReal.tsum_le_tsum hle).trans hsum)

/-- The domain `GaussDerivDomain` with `Γ` and the identity link, at every field. -/
theorem gaussDerivDomain_idK [IsProbabilityMeasure P] (hZ : IsCentredGaussianField P Z (scalarCov Γ))
    {c C : ℝ} (hdec : HasDecayOf R.a β c C) (A : Field ℤ (Lie N)) (es : Fin 3 → Link ℤ)
    (Xs : Fin 3 → Lie N) : YMFlow.M2.GaussDerivDomain R Γ Kern.idK A es Xs := by
  refine ⟨fun S => (YMFlow.Lib.Haar.map_coordOn hZ S).1, fun f => ?_, fun t fs => ?_,
    (gaussDeriv_eq_integral R hZ hdec (j' := 2) (by norm_num) A es Xs).2⟩
  · refine summable_of_ne_finset_zero (s := {f}) fun g hg => ?_
    have : f ≠ g := fun h => hg (by simp [h])
    simp [Kern.idK, this]
  · rw [idK_act]
    set K0 := (∏ i, ‖Xs i‖ₑ) * ENNReal.ofReal (C * β ^ C)
    have hK0 : K0 ≠ ∞ := ENNReal.mul_ne_top (prod_enorm_ne_top Xs) ENNReal.ofReal_ne_top
    have hmeas : Measurable fun x => dirDeriv (R.term t) (A + fieldOnCoord (shiftLinks t.1 t.2) x) fs Xs :=
      (measurable_dirDeriv_term R le_rfl t fs Xs).comp
        ((YMFlow.Lib.Haar.measurable_add_field A).comp (YMFlow.Lib.Haar.continuous_fieldOnCoord _).measurable)
    refine Integrable.of_bound hmeas.aestronglyMeasurable K0.toReal
      (Filter.Eventually.of_forall fun x => ?_)
    have h1 : ‖dirDeriv (R.term t) (A + fieldOnCoord (shiftLinks t.1 t.2) x) fs Xs‖ₑ ≤ K0 :=
      (ENNReal.le_tsum t).trans (tsum_enorm_dirDeriv_le R hdec (j' := 2) (by norm_num) _ fs Xs)
    rw [← toReal_enorm]
    exact ENNReal.toReal_mono hK0 h1

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow YMFlow.M2
variable {N : ℕ}

theorem taylorInsert_zero (G : Field ℤ (Lie N) → ℝ) (A : Field ℤ (Lie N)) :
    YMFlow.M2.taylorInsert G A 0 = G 0 := by
  simp [YMFlow.M2.taylorInsert, dirDeriv]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Nat ENNReal
open Set Metric
variable {N : ℕ}

/-- The fine and coarse fields. -/
abbrev EF (N : ℕ) (Lf Lc : ℕ+) : Type := Field (Torus Lf) (Lie N) × Field (Torus Lc) (Lie N)

/-- The direction of the fine link `e'`. -/
def iotaE {Lf : ℕ+} (Lc : ℕ+) (e' : Link (Torus Lf)) : Lie N →L[ℝ] EF N Lf Lc :=
  (ContinuousLinearMap.inl ℝ _ _).comp
    (ContinuousLinearMap.single ℝ (fun _ : Link (Torus Lf) => Lie N) e')

theorem iotaE_apply {Lf : ℕ+} (Lc : ℕ+) (e' : Link (Torus Lf)) (Z : Lie N) :
    iotaE Lc e' Z = (Pi.single e' Z, 0) := rfl

/-- The coordinates of the term `(x, X)`. -/
def piW {Lf Lc : ℕ+} (x : Pt (Torus Lf)) (X : Finset (Link ℤ)) : EF N Lf Lc →L[ℝ] (X → Lie N) :=
  ContinuousLinearMap.pi fun e : X =>
    ((ContinuousLinearMap.proj (YMFlow.Lib.SUChart.tau Lf x e.1) : Field (Torus Lf) (Lie N) →L[ℝ] Lie N)).comp
      (ContinuousLinearMap.fst ℝ _ _)

theorem piW_apply {Lf Lc : ℕ+} (x : Pt (Torus Lf)) (X : Finset (Link ℤ)) (Q : EF N Lf Lc) (e : X) :
    piW x X Q e = Q.1 (YMFlow.Lib.SUChart.tau Lf x e.1) := rfl

theorem norm_piW_le {Lf Lc : ℕ+} (x : Pt (Torus Lf)) (X : Finset (Link ℤ)) :
    ‖(piW x X : EF N Lf Lc →L[ℝ] (X → Lie N))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Q => ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun e => ?_
  rw [piW_apply]
  exact (norm_le_pi_norm Q.1 _).trans (norm_fst_le Q)

open Classical in
/-- The weight of the term `(x, X)` in the direction `e'`. -/
def lamW {Lf : ℕ+} (e' : Link (Torus Lf)) (x : Pt (Torus Lf)) (X : Finset (Link ℤ)) : ℝ :=
  if ∃ e ∈ X, YMFlow.Lib.SUChart.tau Lf x e = e' then 1 else 0

theorem lamW_nonneg {Lf : ℕ+} (e' : Link (Torus Lf)) (x : Pt (Torus Lf)) (X : Finset (Link ℤ)) :
    0 ≤ lamW e' x X := by
  unfold lamW; split_ifs <;> norm_num

theorem lamW_le_one {Lf : ℕ+} (e' : Link (Torus Lf)) (x : Pt (Torus Lf)) (X : Finset (Link ℤ)) :
    lamW e' x X ≤ 1 := by
  unfold lamW; split_ifs <;> norm_num

theorem norm_piW_iota_le {Lf Lc : ℕ+} (e' : Link (Torus Lf)) (x : Pt (Torus Lf)) (X : Finset (Link ℤ))
    (Z : Lie N) : ‖piW x X (iotaE Lc e' Z)‖ ≤ lamW e' x X * ‖Z‖ := by
  classical
  unfold lamW
  split_ifs with h
  · rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun e => ?_
    rw [piW_apply, iotaE_apply]
    by_cases he : YMFlow.Lib.SUChart.tau Lf x e.1 = e'
    · rw [he]; simp
    · simp [he]
  · rw [zero_mul]
    push Not at h
    refine le_of_eq (norm_eq_zero.2 ?_)
    funext e
    rw [piW_apply, iotaE_apply]
    simp [h e.1 e.2]

/-- The torus sum of the local terms, term by term in the coordinates. -/
theorem onTorus_eq {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) {Lf Lc : ℕ+} (Q : EF N Lf Lc) :
    W.onTorus (expField Q.1) = ∑ x, ∑' X, chart (W.a X) X 1 (piW x X Q) := by
  unfold LocalTerms.onTorus
  refine Finset.sum_congr rfl fun x _ => tsum_congr fun X => ?_
  apply W.dep X
  intro e he
  have he' : e ∈ X := Finset.mem_coe.1 he
  simp [translate, periodic, expField, expMul, extendZero, he', piW_apply, YMFlow.Lib.SUChart.tau]

/-- `Σ_X e^{c d(X)} ‖a_X‖_{C^n} ≤ C_n`, in the real numbers. -/
theorem tsum_weight_le {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (n : ℕ) :
    ∑' X : Finset (Link ℤ), Real.exp (c * dOrigin X) * (cNorm (W.a X) X n).toReal ≤
      (ENNReal.ofReal (Cj n)).toReal := by
  have hne : ∑' X : Finset (Link ℤ), ENNReal.ofReal (Real.exp (c * dOrigin X)) *
      cNorm (W.a X) X n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (W.summable n)
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (W.summable n)
  rw [ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hne)] at h1
  refine le_trans (le_of_eq (tsum_congr fun X => ?_)) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem tsum_card_le {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (n : ℕ) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ d : ℕ, ((4 * (2 * d + 1) ^ 4 : ℕ) : ℝ) ^ 1 ≤ K * Real.exp (c * d)) :
    ∑' X : Finset (Link ℤ), (cNorm (W.a X) X n).toReal * (X.card : ℝ) ≤
      K * (ENNReal.ofReal (Cj n)).toReal := by
  have hs := YMFlow.Lib.Graphs.summable_card_weight W 1 n
  simp only [pow_one] at hs
  have hle : ∀ X : Finset (Link ℤ), (cNorm (W.a X) X n).toReal * (X.card : ℝ) ≤
      K * (Real.exp (c * dOrigin X) * (cNorm (W.a X) X n).toReal) := by
    intro X
    have h1 : (X.card : ℝ) ≤ K * Real.exp (c * dOrigin X) := by
      refine le_trans ?_ (hK (dOrigin X))
      rw [pow_one]
      exact_mod_cast YMFlow.Lib.Graphs.card_le_dOrigin X
    calc (cNorm (W.a X) X n).toReal * (X.card : ℝ)
        ≤ (cNorm (W.a X) X n).toReal * (K * Real.exp (c * dOrigin X)) :=
          mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg
      _ = K * (Real.exp (c * dOrigin X) * (cNorm (W.a X) X n).toReal) := by ring
  refine (Summable.tsum_le_tsum hle hs ((YMFlow.Lib.OneStep.summable_cNorm_weight W n).mul_left K)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (tsum_weight_le W n) hK0

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ}

/-- The field `e ↦ exp(t θ(e) X)`. -/
def linF_CovOps (θ : Link ℤ → ℝ) (X : Lie N) (t : ℝ) : Field ℤ (SU N) := fun e => expSU ((t * θ e) • X)

/-- `x₀ (x₁ mod b)`, the exponent of the cell tree gauge of `U^{(s)}` (in units of `s`). -/
def phB (b : ℕ) (x : Pt ℤ) : ℝ := (x 0 : ℝ) * ((x 1 % (b : ℤ) : ℤ) : ℝ)

end YMFlow.Lib.Taylor
