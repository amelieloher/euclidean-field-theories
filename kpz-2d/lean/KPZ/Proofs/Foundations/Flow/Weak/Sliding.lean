module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Averaging the errors of short steps in time

Errors at disjoint strips have a small mixed moment. The pairs with overlapping
strips occupy at most a strip of width twice the step size in the time square.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.Foundations

private theorem overlap_measure_le (r t ε : ℝ) (hε : 0 ≤ ε) :
    let Q : Measure ℝ := volume.restrict (Icc r t)
    (Q.prod Q).real {p : ℝ × ℝ | |p.1 - p.2| ≤ ε} ≤ Q.real univ * (2 * ε) := by
  dsimp only
  let Q : Measure ℝ := volume.restrict (Icc r t)
  let : IsFiniteMeasure Q :=
    ⟨by simpa only [Q, Measure.restrict_apply_univ] using isCompact_Icc.measure_lt_top (μ := volume)⟩
  let S : Set (ℝ × ℝ) := {p | |p.1 - p.2| ≤ ε}
  have hS : MeasurableSet S := (isClosed_le ((continuous_fst.sub continuous_snd).abs)
    continuous_const).measurableSet
  have he (q : ℝ) : Prod.mk q ⁻¹' S = Icc (q - ε) (q + ε) := by
    ext z
    change |q - z| ≤ ε ↔ q - ε ≤ z ∧ z ≤ q + ε
    rw [abs_le]
    constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]
  have hvol (q : ℝ) : Q (Icc (q - ε) (q + ε)) ≤ ENNReal.ofReal (2 * ε) := by
    exact (Measure.restrict_le_self _).trans_eq (by
      rw [Real.volume_Icc]
      congr 1
      ring)
  have hprod : Q.prod Q S ≤ Q univ * ENNReal.ofReal (2 * ε) := by
    rw [Measure.prod_apply hS]
    refine (lintegral_mono fun q => (he q).symm ▸ hvol q).trans_eq ?_
    rw [lintegral_const, mul_comm]
  change (Q.prod Q).real S ≤ _
  rw [Measure.real, Measure.real, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * ε),
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top) hprod

private theorem integrable_mix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q : Measure ℝ} [IsFiniteMeasure Q] {F : ℝ × Ω → ℝ}
    (hF : Measurable F) {V : ℝ}
    (hLp : ∀ᵐ q ∂Q, MemLp (fun ω => F (q, ω)) 2 P)
    (hV : ∀ᵐ q ∂Q, (∫ ω, F (q, ω) ^ 2 ∂P) ≤ V) :
    Integrable (fun p : (ℝ × ℝ) × Ω => F (p.1.1, p.2) * F (p.1.2, p.2))
      ((Q.prod Q).prod P) := by
  let G (p : (ℝ × ℝ) × Ω) := F (p.1.1, p.2) * F (p.1.2, p.2)
  have hG : Measurable G :=
    (hF.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hF.comp (measurable_fst.snd.prodMk measurable_snd))
  have hLpV : ∀ᵐ q ∂Q, MemLp (fun ω => F (q, ω)) 2 P ∧
      (∫ ω, F (q, ω) ^ 2 ∂P) ≤ V := hLp.and hV
  have ha : ∀ᵐ p ∂Q.prod Q, (MemLp (fun ω => F (p.1, ω)) 2 P ∧
      (∫ ω, F (p.1, ω) ^ 2 ∂P) ≤ V) ∧ (MemLp (fun ω => F (p.2, ω)) 2 P ∧
      (∫ ω, F (p.2, ω) ^ 2 ∂P) ≤ V) :=
    (Measure.quasiMeasurePreserving_fst.ae hLpV).and (Measure.quasiMeasurePreserving_snd.ae hLpV)
  refine (integrable_prod_iff hG.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [ha] with p hp
    exact hp.1.1.integrable_mul hp.2.1
  · refine Integrable.of_bound ((hG.norm.stronglyMeasurable.integral_prod_right'
      (ν := P)).aestronglyMeasurable) V ?_
    filter_upwards [ha] with p hp
    have h₁ := (memLp_two_iff_integrable_sq hp.1.1.aestronglyMeasurable).1 hp.1.1
    have h₂ := (memLp_two_iff_integrable_sq hp.2.1.aestronglyMeasurable).1 hp.2.1
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc
      _ ≤ ∫ ω, (F (p.1, ω) ^ 2 + F (p.2, ω) ^ 2) / 2 ∂P := by
        refine integral_mono (hp.1.1.integrable_mul hp.2.1).norm ((h₁.add h₂).div_const _) ?_
        intro ω
        dsimp only [G]
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by nlinarith only [sq_nonneg (F (p.1, ω) + F (p.2, ω))],
          by nlinarith only [sq_nonneg (F (p.1, ω) - F (p.2, ω))]⟩
      _ ≤ V := by
        rw [integral_div, integral_add h₁ h₂]
        linarith only [hp.1.2, hp.2.2]

/-- Covariance estimate for time averages, with generic near- and far-pair bounds. -/
public theorem flowWeak_time_average_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (r t ε : ℝ) (hε : 0 ≤ ε) {F : ℝ × Ω → ℝ}
    (hF : Measurable F) {U V : ℝ} (hU₀ : 0 ≤ U) (hV₀ : 0 ≤ V) :
    let Q : Measure ℝ := volume.restrict (Icc r t)
    (∀ᵐ q ∂Q, MemLp (fun ω => F (q, ω)) 2 P) →
    (∀ᵐ q ∂Q, (∫ ω, F (q, ω) ^ 2 ∂P) ≤ V) →
    (∀ᵐ p ∂Q.prod Q, ε < |p.1 - p.2| → (∫ ω, F (p.1, ω) * F (p.2, ω) ∂P) ≤ U) →
    Integrable (fun ω => (∫ q, F (q, ω) ∂Q) ^ 2) P ∧
    (∫ ω, (∫ q, F (q, ω) ∂Q) ^ 2 ∂P) ≤ U * (Q.real univ) ^ 2 + V * (Q.real univ * (2 * ε)) := by
  dsimp only
  intro hLp hV hU
  let Q : Measure ℝ := volume.restrict (Icc r t)
  let : IsFiniteMeasure Q :=
    ⟨by simpa only [Q, Measure.restrict_apply_univ] using isCompact_Icc.measure_lt_top (μ := volume)⟩
  let G (p : (ℝ × ℝ) × Ω) := F (p.1.1, p.2) * F (p.1.2, p.2)
  let S : Set (ℝ × ℝ) := {p | |p.1 - p.2| ≤ ε}
  have hS : MeasurableSet S :=
    (isClosed_le ((continuous_fst.sub continuous_snd).abs) continuous_const).measurableSet
  have hi : Integrable G ((Q.prod Q).prod P) := integrable_mix hF hLp hV
  have he (ω : Ω) : (∫ p, G (p, ω) ∂Q.prod Q) = (∫ q, F (q, ω) ∂Q) ^ 2 := by
    exact (integral_prod_mul (f := fun q => F (q, ω)) (g := fun q => F (q, ω))).trans
      ((pow_two _).symm)
  refine ⟨hi.integral_prod_right.congr (Eventually.of_forall he), ?_⟩
  change (∫ ω, (∫ q, F (q, ω) ∂Q) ^ 2 ∂P) ≤ _
  have hconn : (∫ ω, (∫ q, F (q, ω) ∂Q) ^ 2 ∂P) = ∫ p, ∫ ω, G (p, ω) ∂P ∂Q.prod Q := by
    simp_rw [← he]
    rw [← integral_prod_symm G hi, integral_prod G hi]
  have hLpV := hLp.and hV
  have ha : ∀ᵐ p ∂Q.prod Q, (MemLp (fun ω => F (p.1, ω)) 2 P ∧
      (∫ ω, F (p.1, ω) ^ 2 ∂P) ≤ V) ∧ (MemLp (fun ω => F (p.2, ω)) 2 P ∧
      (∫ ω, F (p.2, ω) ^ 2 ∂P) ≤ V) :=
    (Measure.quasiMeasurePreserving_fst.ae hLpV).and (Measure.quasiMeasurePreserving_snd.ae hLpV)
  have hb : ∀ᵐ p ∂Q.prod Q, (∫ ω, G (p, ω) ∂P) ≤ U + S.indicator (fun _ => V) p := by
    filter_upwards [ha, hU] with p hp hfar
    by_cases hpS : p ∈ S
    · rw [indicator_of_mem hpS]
      have h₁ := (memLp_two_iff_integrable_sq hp.1.1.aestronglyMeasurable).1 hp.1.1
      have h₂ := (memLp_two_iff_integrable_sq hp.2.1.aestronglyMeasurable).1 hp.2.1
      calc
        _ ≤ ∫ ω, (F (p.1, ω) ^ 2 + F (p.2, ω) ^ 2) / 2 ∂P := by
          refine integral_mono (hp.1.1.integrable_mul hp.2.1) ((h₁.add h₂).div_const 2) ?_
          intro ω
          dsimp only [G]
          nlinarith only [sq_nonneg (F (p.1, ω) - F (p.2, ω))]
        _ ≤ U + V := by
          rw [integral_div, integral_add h₁ h₂]
          linarith only [hU₀, hp.1.2, hp.2.2]
    · rw [indicator_of_notMem hpS, add_zero]
      exact hfar (lt_of_not_ge hpS)
  rw [hconn]
  refine (integral_mono_ae hi.integral_prod_left
    ((integrable_const U).add ((integrable_const V).indicator hS)) hb).trans ?_
  simp only [Pi.add_apply, integral_add (integrable_const U) ((integrable_const V).indicator hS),
    integral_const, integral_indicator_const V hS, smul_eq_mul]
  have hmass : (Q.prod Q).real univ = Q.real univ * Q.real univ := by
    rw [← univ_prod_univ, measureReal_prod_prod]
  rw [hmass, pow_two]
  have hn : (Q.prod Q).real S * V ≤ (Q.real univ * (2 * ε)) * V :=
    mul_le_mul_of_nonneg_right (overlap_measure_le r t ε hε) hV₀
  linarith only [hn]

end KPZ.Foundations
