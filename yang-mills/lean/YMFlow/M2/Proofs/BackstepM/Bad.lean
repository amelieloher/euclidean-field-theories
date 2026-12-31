module

public import YMFlow.Lib.Misc.Misc27
public import YMFlow.Lib.Misc.PJ1
public import YMFlow.Lib.OneStep.OneStep04
public import YMFlow.M2.Proofs.BackstepM.Cont

/-!
# BackstepM, helper: the bad event (Step 4, 12:180-190)

`badP S V` is the `P̃_V`-probability of the event that the fine field is not small; x.jensen bounds its norm on
`𝒰`. The replacement of `P(B_{m'})` by `χ Σ s^k f̃_k` costs `|P(B)|` times this probability and the error of
Step 2.
-/

public section

namespace YMFlow.M2.Proofs.BackstepM

open MeasureTheory YMFlow M2 YMFlow.Lib.Misc YMFlow.Lib.OneStep
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

variable {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ} {χ₀ : ℝ → ℝ}

/-- The conditional probability of the bad event. -/
@[expose] noncomputable def badP (S : EventSetting F m hm1 c₁ χ₀ 10)
    (V : Field (Torus (F.side (m + 1))) (SU N)) : ℝ :=
  (F.condAvgNN m hm1 (fun q => S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (q.1, V)) V).toReal

theorem bad_lintegral_le_one (hCL : CondLaw.PartA N ε K) (S : EventSetting F m hm1 c₁ χ₀ 10)
    (V : Field (Torus (F.side (m + 1))) (SU N)) :
    F.condAvgNN m hm1 (fun q => S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (q.1, V)) V ≤ 1 := by
  haveI := ((hCL F m hm1).2.1 V).1
  unfold Flow.condAvgNN
  refine (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) fun q => ?_).trans (by simp)
  exact Set.indicator_le_self' (fun _ _ => bot_le) _

theorem measurable_badP (hCL : CondLaw.PartA N ε K) (hc : LogRadius N c₁)
    (S : EventSetting F m hm1 c₁ χ₀ 10) : Measurable (badP S) := by
  have h4 := (hCL F m hm1).2.2.2.1 (fun p => S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (p.1.1, p.2))
    ((measurable_const.indicator (measurableSet_bad hc S)).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  exact h4.1.ennreal_toReal

/-- x.jensen for the bad event, as a bound of `‖·‖_{p,𝒰}`. -/
theorem normPU_badP_le (hJ : JensenP.PartBad N ε K) (hc : LogRadius N c₁) (χ₀ : ℝ → ℝ) :
    ∃ A₀ : ℝ, ∀ p : ℝ, 1 ≤ p → ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
      (S : EventSetting F m hm1 c₁ χ₀ 10), A₀ ≤ F.βs m →
      normPU (F.law (m + 1) hm1) S.𝒰 p (badP S) ≤ ENNReal.ofReal
        (Real.exp ((Real.log (F.βs m) ^ (10 : ℝ) - Real.log (F.βs m) ^ ((10 : ℝ) + 1)) * (1 / p))) := by
  obtain ⟨A₀, hA⟩ := hJ c₁ hc χ₀ 10 (by norm_num)
  refine ⟨A₀, fun p hp F m hm1 S hx => ?_⟩
  have hp0 : 0 < p := by linarith
  unfold normPU
  rw [Real.exp_mul, ← ENNReal.ofReal_rpow_of_pos (Real.exp_pos _)]
  refine ENNReal.rpow_le_rpow (le_trans ?_ (hA p hp F m hm1 S hx)) (by positivity)
  refine ENNReal.div_le_div_right (lintegral_mono fun V => ENNReal.rpow_le_rpow ?_ hp0.le) _
  unfold badP
  generalize F.condAvgNN m hm1 _ V = a
  rcases eq_or_ne a ⊤ with h | h
  · simp [h]
  · rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h]

/-- **The replacement of `P(B_{m'})` by the cut-off sum** (12:180-190), for `V ∈ 𝒰`. -/
theorem replace_le (hCL : CondLaw.PartA N ε K) (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀)
    (S : EventSetting F m hm1 c₁ χ₀ 10) (hL : 0 < Real.log (F.βs m))
    {f : Field (Torus (F.side m)) (SU N) → ℝ} (hf : Measurable f) {M b : ℝ} (hM : 0 ≤ M) (hb : 0 ≤ b)
    (hfM : ∀ U, |f U| ≤ M) {g : Field (Torus (F.side m)) (Lie N) → ℝ} (hg : Continuous g) {Mg : ℝ}
    (hgM : ∀ U V, |g (S.Afld U V)| ≤ Mg) (hfg : ∀ U V, S.chi U V ≠ 0 → |f U - g (S.Afld U V)| ≤ b)
    {V : Field (Torus (F.side (m + 1))) (SU N)} (hV : V ∈ S.𝒰) :
    |(∫ q, f q.1 ∂(F.condLaw m hm1 V)) - S.avg (fun A _ => g A) V| ≤ M * badP S V + b := by
  haveI := ((hCL F m hm1).2.1 V).1
  have hχm : Measurable fun q : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) => S.chi q.1 V :=
    (measurable_chi hc hχ.1.continuous S V).comp measurable_fst
  have h := split_cutoff (F.condLaw m hm1 V) (f := fun q => f q.1) (χ := fun q => S.chi q.1 V)
    (g := fun q => g (S.Afld q.1 V)) (hf.comp measurable_fst) hχm
    (hg.measurable.comp ((measurable_Afld hc S V).comp measurable_fst)) (fun q => hfM q.1)
    (fun q => ⟨YMFlow.Lib.Misc.chi_nonneg hχ S _ _, YMFlow.Lib.Misc.chi_le_one hχ S _ _⟩)
    (fun q => hgM q.1 V) hb (fun q hq => hfg q.1 V hq)
  have h1 := bad_lintegral_le_one hCL S V
  have h2 : ∫⁻ q, ENNReal.ofReal (1 - S.chi q.1 V) ∂(F.condLaw m hm1 V) ≤ ENNReal.ofReal (badP S V) := by
    unfold badP
    rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top h1)]
    exact lintegral_mono fun q => one_sub_chi_le_bad S hχ hL q.1 V hV
  have h3 := h.trans (add_le_add (mul_le_mul' le_rfl h2) le_rfl)
  have h0 : 0 ≤ badP S V := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_add (mul_nonneg hM h0) hb, ← ofReal_norm,
    Real.norm_eq_abs, ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hM h0) hb)] at h3
  exact h3

end YMFlow.M2.Proofs.BackstepM
