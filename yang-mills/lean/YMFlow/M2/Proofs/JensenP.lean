module

public import YMFlow.M2.Statements.OneStep
public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M1.Defs.GaussPoly
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.Analysis.Complex.ExponentialBounds
public import YMFlow.M1.Defs.Derivs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
import YMFlow.Lib.Misc.Misc07
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Misc.XS1
import YMFlow.Lib.Taylor.Taylor02
import YMFlow.Lib.Misc.XU3

/-!
# x.jensen (`YMFlow.M2.JensenP.Stmt`)

Jensen's inequality for the conditional law `P̃_V` (a probability measure or zero), the tower identity of
M1 `Jensen.Identity` for `X^p`; the bad event from M1 `Jensen.PartA` (`c^p ≤ c` for `c ≤ 1`); the
gradient from (e.smoothenergy) with the exponent `max p D'`.
Copied from the M1 proof `YMFlow/M1/Proofs/Jensen/{Ident,Major}.lean`: `measurable_fullMap`,
`fullJoint_map_fst`, `isProbabilityMeasure_law`, `le_law_𝒰`, `div_le_ofReal`, `exists_majorant`
(modified).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M2.Proofs.JensenP

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-! ## Jensen for the conditional law -/

/-- A normalised measure is zero or a probability measure. -/
private theorem normalize_cases {α : Type*} [MeasurableSpace α] (ν : Measure α) :
    (ν Set.univ)⁻¹ • ν = 0 ∨ IsProbabilityMeasure ((ν Set.univ)⁻¹ • ν) := by
  by_cases h0 : ν Set.univ = 0
  · left; rw [Measure.measure_univ_eq_zero.1 h0, smul_zero]
  by_cases ht : ν Set.univ = ⊤
  · left; rw [ht, ENNReal.inv_top, zero_smul]
  · right; constructor; rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 ht]

private theorem condLaw_cases (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (V : F.Coarse m) :
    F.condLaw m hm1 V = 0 ∨ IsProbabilityMeasure (F.condLaw m hm1 V) :=
  normalize_cases _

/-- `(∫⁻ f)^p = ∫⁻ f^p`-Jensen for a probability measure: `(∫⁻ f)^p ≤ ∫⁻ f^p`, `p ≥ 1`. -/
private theorem rpow_lintegral_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ≥0∞} (hf : Measurable f) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, f x ∂μ) ^ p ≤ ∫⁻ x, f x ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have h := eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (f := f) (p := 1) (q := ENNReal.ofReal p)
    (ENNReal.one_le_ofReal.2 hp) hf.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_enorm, eLpNorm_eq_lintegral_rpow_enorm_toReal
    (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le] at h
  simp only [enorm_eq_self] at h
  calc (∫⁻ x, f x ∂μ) ^ p ≤ ((∫⁻ x, f x ^ p ∂μ) ^ (1 / p)) ^ p := ENNReal.rpow_le_rpow h hp0.le
    _ = _ := by rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]

/-- Jensen for `𝓔_V`: `𝓔_V[f]^p ≤ 𝓔_V[f^p]`. -/
private theorem condAvgNN_rpow_le (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    {f : F.Fine m × Ω (F.side (m + 1)) → ℝ≥0∞} (hf : Measurable f) (V : F.Coarse m) {p : ℝ}
    (hp : 1 ≤ p) : F.condAvgNN m hm1 f V ^ p ≤ F.condAvgNN m hm1 (fun q => f q ^ p) V := by
  unfold Flow.condAvgNN
  rcases condLaw_cases F m hm1 V with h | h
  · rw [h, lintegral_zero_measure, ENNReal.zero_rpow_of_pos (by linarith)]
    exact bot_le
  · exact rpow_lintegral_le _ hf hp

/-! ## The inequality -/

/-- The inequality of x.jensen. -/
theorem ineq (hJ : Jensen.Stmt N ε K) : M2.JensenP.Ineq N ε K := by
  intro c₁ χ₀ D F m hm1 S X hX p hp
  have hXp : Measurable fun x => X x ^ p := hX.pow_const p
  have hid := (hJ.1 c₁ χ₀ D F m hm1 S _ hXp).1
  refine (ENNReal.div_le_div_right (lintegral_mono fun V => ?_) _).trans (le_of_eq hid)
  exact condAvgNN_rpow_le F m hm1 (hX.comp (measurable_id.prodMk measurable_const)) V hp

/-! ## The bad event -/

/-- x.jensen for the bad event. -/
theorem partBad (hJ : Jensen.Stmt N ε K) : M2.JensenP.PartBad N ε K := by
  intro c₁ hc χ₀ D hD
  obtain ⟨A₀, -, hA⟩ := hJ.2.1 c₁ hc χ₀ D hD
  refine ⟨A₀, fun p hp F m hm1 S hα => le_trans ?_ (hA F m hm1 S hα)⟩
  unfold EventSetting.mean1U
  refine ENNReal.div_le_div_right
    (lintegral_mono fun V => ENNReal.rpow_le_self_of_le_one ?_ hp) _
  calc _ ≤ ∫⁻ _, 1 ∂(F.condLaw m hm1 V) := lintegral_mono fun q => by
        unfold Set.indicator; split_ifs <;> simp
    _ ≤ 1 := by rw [lintegral_const, one_mul]; exact Lib.Misc.condLaw_univ_le F m hm1 V

/-! ## Laws and ratios (copied from the M1 proof of Jensen) -/

/-- `P[𝒰] ≥ exp(-(log α)^D)`. -/
private theorem le_law_𝒰 {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}
    (S : EventSetting F m hm1 c₁ χ₀ D) :
    ENNReal.ofReal (Real.exp (-(Real.log (F.βs m) ^ D))) ≤ F.law (m + 1) hm1 S.𝒰 := by
  have hne : F.law (m + 1) hm1 S.𝒰 ≠ ⊤ := by
    intro h
    have := S.prob
    rw [h, ENNReal.toReal_top] at this
    exact absurd this (not_le.2 (Real.exp_pos _))
  exact (ENNReal.ofReal_le_iff_le_toReal hne).2 S.prob

/-! ## The gradient -/

/-- A Borel majorant of `Σ_a ‖f_a‖ₑ`, a.e. equal to it. -/
private theorem exists_majorant {Ω₀ : Type*} [MeasurableSpace Ω₀] {ι : Type*} [Fintype ι]
    (μ : Measure Ω₀) {f : ι → Ω₀ → ℝ} (hf : ∀ a, AEStronglyMeasurable (f a) μ) :
    ∃ X : Ω₀ → ℝ≥0∞, Measurable X ∧ (∀ x, ∑ a, ‖f a x‖ₑ ≤ X x) ∧
      X =ᵐ[μ] fun x => ∑ a, ‖f a x‖ₑ := by
  have hm : ∀ a, Measurable ((hf a).mk (f a)) := fun a => (hf a).stronglyMeasurable_mk.measurable
  have hae : ∀ᵐ x ∂μ, ∀ a, f a x = (hf a).mk (f a) x := by
    rw [ae_all_iff]; exact fun a => (hf a).ae_eq_mk
  obtain ⟨T, hTs, hTm, hT0⟩ := exists_measurable_superset_of_null
    (s := {x | ¬ ∀ a, f a x = (hf a).mk (f a) x}) (by simpa [ae_iff] using hae)
  refine ⟨fun x => T.indicator (fun _ => ⊤) x + ∑ a, ‖(hf a).mk (f a) x‖ₑ,
    (measurable_const.indicator hTm).add (Finset.measurable_sum _ fun a _ => (hm a).enorm),
    fun x => ?_, ?_⟩
  · by_cases hx : x ∈ T
    · simp [Set.indicator_of_mem hx]
    · have : ∀ a, f a x = (hf a).mk (f a) x := by
        by_contra h
        exact hx (hTs h)
      simp [Set.indicator_of_notMem hx, this]
  · filter_upwards [hae, measure_eq_zero_iff_ae_notMem.1 hT0] with x hx hxT
    simp [Set.indicator_of_notMem hxT, hx]

/-- `‖Σ_a ‖f_a‖ₑ‖_p ≤ (card) B` if every `‖f_a‖_q ≤ B`, `1 ≤ p ≤ q`, probability measure. -/
private theorem eLpNorm_sum_enorm_le {Ω₀ : Type*} [MeasurableSpace Ω₀] {ι : Type*} [Fintype ι]
    (μ : Measure Ω₀) [IsProbabilityMeasure μ] {f : ι → Ω₀ → ℝ}
    (hf : ∀ a, AEStronglyMeasurable (f a) μ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) {B : ℝ≥0∞}
    (hB : ∀ a, eLpNorm (f a) q μ ≤ B) :
    eLpNorm (fun x => ∑ a, ‖f a x‖ₑ) p μ ≤ Fintype.card ι * B := by
  have h1 : (fun x => ∑ a, ‖f a x‖ₑ) = ∑ a, fun x => ‖f a x‖ₑ := by
    ext x; simp [Finset.sum_apply]
  rw [h1]
  refine (eLpNorm_sum_le (fun a _ => (hf a).enorm.aestronglyMeasurable) hp).trans ?_
  calc ∑ a, eLpNorm (fun x => ‖f a x‖ₑ) p μ ≤ ∑ _a : ι, B := Finset.sum_le_sum fun a _ => by
        rw [eLpNorm_enorm]; exact (eLpNorm_le_eLpNorm_of_exponent_le hpq (hf a)).trans (hB a)
    _ = _ := by simp

/-- `∫⁻ X^p = ‖X‖_p^p`. -/
private theorem lintegral_rpow_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) (X : α → ℝ≥0∞)
    {p : ℝ} (hp : 0 < p) : ∫⁻ x, X x ^ p ∂μ = eLpNorm X (ENNReal.ofReal p) μ ^ p := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp.ne',
    ENNReal.rpow_one]
  simp only [enorm_eq_self]

/-- `log β_m ≥ 1` (`β_m ≥ 3` by the admissible data). -/
private theorem one_le_log (F : Flow K) (m : ℕ) (hm : F.Def m) : 1 ≤ Real.log (F.βs m) := by
  have h3 : (3 : ℝ) ≤ F.βs m := (F.adm m hm).three_le
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

/-- The arithmetic of the gradient bound. -/
private theorem grad_arith {n : ℕ} {C L p r D' : ℝ} (hp : 1 ≤ p) (hL : 1 ≤ L) (hr : D' ≤ r) :
    ((n : ℝ≥0∞) * ENNReal.ofReal (C * Real.exp (-(L ^ r)))) ^ p ≤
      ENNReal.ofReal (((n : ℝ) * max C 0) ^ p * Real.exp (-(L ^ D'))) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hp0 : 0 ≤ p := by linarith
  have h1 : (n : ℝ≥0∞) * ENNReal.ofReal (C * Real.exp (-(L ^ r))) ≤
      ENNReal.ofReal (n * max C 0 * Real.exp (-(L ^ r))) := by
    rw [mul_assoc, ENNReal.ofReal_mul hn, ENNReal.ofReal_natCast]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)) _
  refine (ENNReal.rpow_le_rpow h1 hp0).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have hLr : L ^ D' ≤ L ^ r := Real.rpow_le_rpow_of_exponent_le hL hr
  have hpos : 0 ≤ L ^ r := Real.rpow_nonneg (by linarith) _
  nlinarith

/-- x.jensen for the gradient. -/
theorem partGrad (hJ : Jensen.Stmt N ε K) (hS : SmoothEnergy.Stmt N ε K) :
    M2.JensenP.PartGrad N ε K := by
  intro p hp D' hD'
  obtain ⟨C, hCb⟩ := hS.1 (max p D') (hD'.trans (le_max_right _ _))
  refine ⟨((Fintype.card (LieIdx N) : ℝ) * max C 0) ^ p, fun c₁ χ₀ D F m hm1 S e => ?_⟩
  have hm : F.Def m := hm1.prev
  haveI := Lib.Misc.isProbabilityMeasure_law F m hm
  have hmb := hCb F m hm
  let b := lieBasis N
  have hf : ∀ a, AEStronglyMeasurable
        (fun U => mixedDeriv (SmoothEnergy.gap F m hm) (fun _ : Fin 1 => atLink e (b a)) U)
        (F.law m hm) ∧
      eLpNorm (fun U => mixedDeriv (SmoothEnergy.gap F m hm) (fun _ : Fin 1 => atLink e (b a)) U)
        (ENNReal.ofReal (max p D')) (F.law m hm) ≤
        ENNReal.ofReal (SmoothEnergy.bound F m (max p D') C) :=
    fun a => hmb.2.1 1 le_rfl (by norm_num) (fun _ => e) (fun _ => atLink e (b a))
      fun _ => ⟨fun f hf => by simp [atLink, hf], by simp [atLink, b.norm_eq_one]⟩
  obtain ⟨X, hXm, hXle, hXae⟩ := exists_majorant (F.law m hm) (fun a => (hf a).1)
  have hp0 : 0 < p := by linarith
  have hnorm : eLpNorm X (ENNReal.ofReal p) (F.law m hm) ≤
      Fintype.card (LieIdx N) * ENNReal.ofReal (SmoothEnergy.bound F m (max p D') C) := by
    rw [eLpNorm_congr_ae hXae]
    exact eLpNorm_sum_enorm_le _ (fun a => (hf a).1) (ENNReal.one_le_ofReal.2 hp)
      (ENNReal.ofReal_le_ofReal (le_max_left _ _)) fun a => (hf a).2
  let Xt : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m → ℝ≥0∞ := fun x => X x.1.1
  have hXt : Measurable Xt := hXm.comp (measurable_fst.comp measurable_fst)
  have step1 : (∫⁻ V in S.𝒰, F.condAvgNN m hm1
        (fun q => ‖lieGrad (fun U => F.energyAt m hm1.prev U - F.S m hm1.prev U) q.1 e‖ₑ) V ^ p
        ∂(F.law (m + 1) hm1)) / F.law (m + 1) hm1 S.𝒰 ≤
      (∫⁻ V in S.𝒰, F.condAvgNN m hm1 (fun q => Xt (q, V)) V ^ p ∂(F.law (m + 1) hm1)) /
        F.law (m + 1) hm1 S.𝒰 := by
    refine ENNReal.div_le_div_right (lintegral_mono fun V =>
      ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) hp0.le) _
    exact (Lib.Taylor.enorm_lieGrad_le hmb.1 x.1 e b).trans (hXle x.1)
  have step3 : ∫⁻ x in Prod.snd ⁻¹' S.𝒰, Xt x ^ p ∂(F.fullJoint m hm1) ≤
      ((Fintype.card (LieIdx N) : ℝ≥0∞) *
        ENNReal.ofReal (SmoothEnergy.bound F m (max p D') C)) ^ p := by
    calc _ ≤ ∫⁻ x, Xt x ^ p ∂(F.fullJoint m hm1) := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ∫⁻ U, X U ^ p ∂(F.law m hm) := by
          rw [← Lib.Misc.fullJoint_map_fst F m hm1, lintegral_map (hXm.pow_const p) (by fun_prop)]
      _ = eLpNorm X (ENNReal.ofReal p) (F.law m hm) ^ p := lintegral_rpow_eq _ _ hp0
      _ ≤ _ := ENNReal.rpow_le_rpow hnorm hp0.le
  have h4 := grad_arith (n := Fintype.card (LieIdx N)) (C := C) (D' := D') hp
    (one_le_log F m hm) (le_max_right p D')
  refine step1.trans ((ineq hJ c₁ χ₀ D F m hm1 S Xt hXt p hp).trans
    ((Lib.Misc.div_le_ofReal (Real.exp_pos _) (step3.trans h4) (le_law_𝒰 S)).trans (le_of_eq ?_)))
  congr 1
  rw [mul_div_assoc, ← Real.exp_sub]
  congr 2
  ring

/-- **x.jensen**: the inequality, the gradient and the bad event. -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Jensen.Stmt N ε K) → (_root_.YMFlow.SmallFine.Stmt N ε K) →
    (_root_.YMFlow.SmoothEnergy.Stmt N ε K) → _root_.YMFlow.M2.JensenP.Stmt N ε K :=
  fun _ _ _ hJ _ hS => ⟨ineq hJ, partGrad hJ hS, partBad hJ⟩

end YMFlow.M2.Proofs.JensenP
