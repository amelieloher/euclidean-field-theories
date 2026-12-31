module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Moment estimates for the finite collection of removal ratios in
Step 2 of the proof of Proposition 10.4. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ.StationaryProof

public theorem moment_norm_bound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : AEMeasurable f P) {p : ℝ} (hp : 0 < p) {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (h : (∫⁻ ω, ENNReal.ofReal (|f ω| ^ p) ∂P) ≤ C) :
    MemLp f (ENNReal.ofReal p) P ∧ lpNorm f (ENNReal.ofReal p) P ≤ C.toReal ^ (1 / p) := by
  have hp₀ := (ENNReal.ofReal_pos.2 hp).ne'
  have he := eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ ENNReal.ofReal_ne_top hf.aestronglyMeasurable
  rw [ENNReal.toReal_ofReal hp.le] at he
  have heq (ω : Ω) : ‖f ω‖ₑ ^ p = ENNReal.ofReal (|f ω| ^ p) := by
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  simp_rw [heq] at he
  have hh : eLpNorm f (ENNReal.ofReal p) P ≤ C ^ (1 / p) :=
    he.trans_le (ENNReal.rpow_le_rpow h (by positivity))
  have htop : C ^ (1 / p) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hC
  refine ⟨hh.trans_lt (lt_top_iff_ne_top.mpr htop), ?_⟩
  rw [← toReal_eLpNorm, ENNReal.toReal_rpow]
  exact ENNReal.toReal_mono htop hh

private theorem abs_le_shift_exp {p : ℝ} (hp : 0 < p) (a c : ℝ) :
    |a| ≤ c + p * Real.exp ((|a| - c) / p) := by
  have h := Real.add_one_le_exp ((|a| - c) / p)
  have he := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_add, mul_one, mul_div_cancel₀ _ hp.ne'] at he
  linarith only [he, hp]

/-- A common envelope for finitely many variables of uniformly bounded
exponential moment, with a logarithmic dependence on the number of variables. -/
public theorem finite_exp_envelope {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] (R : ι → Ω → ℝ)
    (hR : ∀ i, AEMeasurable (R i) P) {C p : ℝ} (hC : 0 ≤ C) (hp : 1 ≤ p)
    (hmoment : ∀ i, (∫⁻ ω, ENNReal.ofReal (Real.exp |R i ω|) ∂P) ≤ ENNReal.ofReal C) :
    ∃ M : Ω → ℝ, MemLp M (ENNReal.ofReal p) P ∧
      (∀ i ω, |R i ω| ≤ M ω) ∧
      lpNorm M (ENNReal.ofReal p) P ≤ Real.log (Fintype.card ι) + p * C ^ (1 / p) := by
  classical
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := by
    dsimp only [n]
    exact_mod_cast (Fintype.card_pos (α := ι))
  let Q : Ω → ℝ := fun ω => (∑ i, Real.exp |R i ω|) / n
  let U : Ω → ℝ := fun ω => Q ω ^ (1 / p)
  have hQ₀ (ω : Ω) : 0 ≤ Q ω := div_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hn.le
  have hU₀ (ω : Ω) : 0 ≤ U ω := Real.rpow_nonneg (hQ₀ ω) _
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hExp (i : ι) : AEMeasurable (fun ω => Real.exp |R i ω|) P :=
    (continuous_abs.measurable.comp_aemeasurable (hR i)).exp
  have hQm : AEMeasurable Q P := by
    have hm := Finset.aemeasurable_sum Finset.univ (fun i _ => hExp i)
    simpa only [Q, Finset.sum_apply] using hm.div_const n
  have hUm : AEMeasurable U P := (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / p)).measurable.comp_aemeasurable hQm
  have hmoment' : (∫⁻ ω, ENNReal.ofReal (Q ω) ∂P) ≤ ENNReal.ofReal C := calc
    _ = (ENNReal.ofReal n)⁻¹ * ∑ i, ∫⁻ ω, ENNReal.ofReal (Real.exp |R i ω|) ∂P := by
      simp only [Q]
      simp_rw [div_eq_mul_inv, mul_comm _ n⁻¹,
        ENNReal.ofReal_mul (inv_nonneg.mpr hn.le), ENNReal.ofReal_inv_of_pos hn,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
      rw [lintegral_const_mul'', lintegral_finsetSum']
      · exact fun i _ => (hExp i).ennreal_ofReal
      · have heq : (fun ω => ∑ i, ENNReal.ofReal (Real.exp |R i ω|)) =
            ∑ i, (fun ω => ENNReal.ofReal (Real.exp |R i ω|)) := by ext ω; rw [Finset.sum_apply]
        rw [heq]
        exact Finset.aemeasurable_sum Finset.univ fun i _ => (hExp i).ennreal_ofReal
    _ ≤ (ENNReal.ofReal n)⁻¹ * (ENNReal.ofReal n * ENNReal.ofReal C) := by
      apply mul_le_mul_right
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_natCast, n] using
        (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hmoment i)
    _ = _ := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hn).ne' ENNReal.ofReal_ne_top, one_mul]
  have hUexp : (∫⁻ ω, ENNReal.ofReal (|U ω| ^ p) ∂P) ≤ ENNReal.ofReal C := by
    simp_rw [abs_of_nonneg (hU₀ _), U, ← Real.rpow_mul (hQ₀ _), one_div_mul_cancel hp₀.ne', Real.rpow_one]
    exact hmoment'
  obtain ⟨hUlp, hUnorm⟩ := moment_norm_bound hUm hp₀ ENNReal.ofReal_ne_top hUexp
  rw [ENNReal.toReal_ofReal hC] at hUnorm
  have hcn : 0 ≤ Real.log n := Real.log_nonneg (by
    dsimp only [n]
    exact_mod_cast (Fintype.card_pos (α := ι)))
  have hM : MemLp (fun ω => Real.log n + p * U ω) (ENNReal.ofReal p) P :=
    (memLp_const (Real.log n)).add (hUlp.const_mul p)
  refine ⟨_, hM, ?_, ?_⟩
  · intro i ω
    have hexp : Real.exp ((|R i ω| - Real.log n) / p) ≤ U ω := by
      rw [div_eq_mul_inv, Real.exp_mul, Real.exp_sub, Real.exp_log hn]
      simp only [U, one_div]
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      apply div_le_div_of_nonneg_right _ hn.le
      exact Finset.single_le_sum (f := fun j => Real.exp |R j ω|)
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ _)
    exact (abs_le_shift_exp hp₀ _ _).trans (add_le_add_right (mul_le_mul_of_nonneg_left hexp hp₀.le) _)
  · have hLp : 1 ≤ ENNReal.ofReal p := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
    change lpNorm ((fun _ => Real.log n) + p • U) _ _ ≤ _
    refine (lpNorm_add_le (memLp_const _) hLp).trans ?_
    rw [lpNorm_const' (ENNReal.ofReal_pos.2 hp₀).ne' ENNReal.ofReal_ne_top, lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hcn, abs_of_nonneg hp₀.le]
    have hP : P.real Set.univ = 1 := by simp [Measure.real]
    rw [hP, Real.one_rpow, mul_one]
    exact
      add_le_add_right (mul_le_mul_of_nonneg_left hUnorm hp₀.le) (Real.log n)

/-- Transfer a real moment estimate along an almost-sure pointwise majorant. -/
public theorem real_lp_domination {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} {p : ℝ≥0∞} (hf : AEMeasurable f P) (hg : MemLp g p P)
    (hfg : ∀ᵐ ω ∂P, |f ω| ≤ g ω) :
    MemLp f p P ∧ lpNorm f p P ≤ lpNorm g p P := by
  have he := eLpNorm_mono_ae_real (p := p) hf.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hfg)
  exact ⟨he.trans_lt hg.eLpNorm_lt_top, ENNReal.toReal_mono hg.eLpNorm_ne_top he⟩

/-- Raising a nonnegative random variable to a positive power, with real
exponents on both sides of the moment estimate. -/
public theorem lp_power {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {p a : ℝ} (hp : 0 < p) (ha : 0 < a) (hf₀ : ∀ ω, 0 ≤ f ω)
    (hf : MemLp f (ENNReal.ofReal (p * a)) P) :
    MemLp (fun ω => f ω ^ a) (ENNReal.ofReal p) P ∧
      lpNorm (fun ω => f ω ^ a) (ENNReal.ofReal p) P =
        (lpNorm f (ENNReal.ofReal (p * a)) P) ^ a := by
  have h := eLpNorm_norm_rpow f hf.aestronglyMeasurable ha (p := ENNReal.ofReal p)
  have he (ω : Ω) : ‖f ω‖ = f ω := by rw [Real.norm_eq_abs, abs_of_nonneg (hf₀ ω)]
  simp_rw [he] at h
  rw [← ENNReal.ofReal_mul hp.le] at h
  refine ⟨h.trans_lt (ENNReal.rpow_lt_top_of_nonneg ha.le hf.eLpNorm_ne_top), ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, h, ENNReal.toReal_rpow]

end KPZ.StationaryProof
