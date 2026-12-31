module

public import SigmaModel.Defs.FieldLimit.Samples
public import SigmaModel.Proofs.Field.Reverse.WindowLaws
public import Mathlib.MeasureTheory.Function.Floor

/-! # Shift of the finite set of observations, L8179–L8185.

The integrable spin averaging argument adapts
SigmaModel/Proofs/Field/Laws/SpinPaths.lean from this repository.
-/

public section

open MeasureTheory
open scoped NNReal

namespace SigmaModel

private theorem measurable_rescaled_site (R : ℕ) (r : ℝ) :
    Measurable (rescaledSite R r) := by
  have hf (i : Fin 2) : Measurable fun x : E2 => ((⌊r * x i⌋ : ℤ) : ZMod R) :=
    (measurable_of_countable fun k : ℤ => (k : ZMod R)).comp
      (Int.measurable_floor.comp (by fun_prop))
  exact (hf 0).prodMk (hf 1)

private theorem measurable_spin_read {n R : ℕ} [NeZero R] (r : ℝ)
    (q : Config (Site R R) n) :
    Measurable fun x : E2 => (q (rescaledSite R r x) : Amb n) :=
  measurable_subtype_coe.comp ((measurable_of_countable q).comp (measurable_rescaled_site R r))

theorem continuous_fieldSpinValue {n R : ℕ} [NeZero R] (β r B : ℝ)
    {f : E2 → ℝ} (hf : Integrable f) :
    Continuous (fieldSpinValue β r B f : Config (Site R R) n → Amb n) := by
  let c := Real.sqrt (β / mobilityScale n β B)
  change Continuous fun q : Config (Site R R) n =>
    ∫ x, f x • (c • (q (rescaledSite R r x) : Amb n))
  refine continuous_of_dominated (bound := fun x => |f x| * |c|) ?_ ?_
    (hf.abs.mul_const _) ?_
  · intro q
    exact hf.1.smul ((measurable_spin_read r q).const_smul c).aestronglyMeasurable
  · intro q
    exact ae_of_all _ fun x => by simp [norm_smul]
  · exact ae_of_all _ fun x => by fun_prop

private theorem integrable_spin_value {n R : ℕ} [NeZero R] (β r B : ℝ)
    {f : E2 → ℝ} (hf : Integrable f) (q : Config (Site R R) n) :
    Integrable fun x => f x • rescaledField β r B (fun _ => q) 0 x := by
  let c := Real.sqrt (β / mobilityScale n β B)
  change Integrable fun x => f x • (c • (q (rescaledSite R r x) : Amb n))
  refine (hf.abs.mul_const |c|).mono
    (hf.1.smul ((measurable_spin_read r q).const_smul c).aestronglyMeasurable)
    (ae_of_all _ fun x => by simp [norm_smul])

/-- The microscopic anchored test reads only two time observations. -/
theorem fieldAnchoredValue_eq {n R : ℕ} [NeZero R] (β r B : ℝ) (h f : E2 → ℝ)
    (hf : Integrable f) (q : ℝ≥0 → Config (Site R R) n) (t : ℝ) :
    fieldAnchoredValue β r B h f q t =
      fieldSpinValue β r B f (q (t * r ^ 2 / β).toNNReal) -
        (∫ x, f x) • fieldSpinValue β r B h (q 0) := by
  unfold fieldAnchoredValue anchoredField
  have he : (fun x => f x • (rescaledField β r B q t x - anchor β r B h q)) =
      fun x => f x • rescaledField β r B (fun _ => q (t * r ^ 2 / β).toNNReal) 0 x -
        f x • fieldSpinValue β r B h (q 0) := by
    ext x i
    simp only [smul_sub, rescaledField, anchor, fieldSpinValue, zero_mul, zero_div,
      Real.toNNReal_zero]
  rw [he, integral_sub (integrable_spin_value β r B hf _) (hf.smul_const _), integral_smul_const]
  rfl

/-- The law of observations at any finite collection of times is invariant
under a nonnegative time shift. Two reflections of stationary finite windows
suffice, so no new construction of the process is needed. -/
theorem field_observation_shift {n R : ℕ} [NeZero R] (hn : 3 ≤ n) (hR : 3 ≤ R)
    {β : ℝ} (hβ : 0 < β) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q : ℝ≥0 → Ω → Config (Site R R) n}
    (hq : IsLangevin β R P q) {J : ℕ} (t : Fin J → ℝ≥0) (u s T : ℝ≥0)
    (ht : ∀ i, t i ≤ T) (hu : u ≤ T) :
    P.map (fun o => ((fun i => q (t i) o), q u o)) =
      P.map (fun o => ((fun i => q (t i + s) o), q (u + s) o)) := by
  rw [FieldReverse.reflected_map hn hR hβ hq T t u ht hu]
  rw [FieldReverse.reflected_map hn hR hβ hq (T + s) (fun i => T - t i) (T - u)
      (fun i => (tsub_le_self.trans (le_self_add))) (tsub_le_self.trans le_self_add)]
  have htime (v : ℝ≥0) (hv : v ≤ T) : T + s - (T - v) = v + s := by
    apply (tsub_eq_of_eq_add_rev ?_)
    calc
      T + s = (T - v + v) + s := by rw [tsub_add_cancel_of_le hv]
      _ = T - v + (v + s) := by rw [add_assoc]
  simp only [htime _ (ht _), htime _ hu]

/-- Measurable function of the spin configurations at the sample times and
the anchor time. -/
noncomputable def fieldSamplesOfObservations {n R J : ℕ} (β r B : ℝ)
    (h : E2 → ℝ) (f : Fin J → E2 → ℝ)
    (z : (Fin J → Config (Site R R) n) × Config (Site R R) n) :
    Amb n × EuclideanSpace ℝ (Fin J × Fin n) :=
  let a := fieldSpinValue β r B h z.2
  (‖a‖⁻¹ • a, WithLp.toLp 2 fun ij =>
    (fieldSpinValue β r B (f ij.1) (z.1 ij.1) - (∫ x, f ij.1 x) • a) ij.2)

theorem measurable_fieldSamplesOfObservations {n R J : ℕ} [NeZero R] (β r B : ℝ)
    {h : E2 → ℝ} {f : Fin J → E2 → ℝ}
    (hh : Integrable h) (hf : ∀ i, Integrable (f i)) :
    Measurable (fieldSamplesOfObservations (n := n) (R := R) β r B h f) := by
  let a := fun z : (Fin J → Config (Site R R) n) × Config (Site R R) n =>
    fieldSpinValue β r B h z.2
  have ha : Measurable a := (continuous_fieldSpinValue β r B hh).measurable.comp measurable_snd
  refine (ha.norm.inv.smul ha).prodMk ?_
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  apply measurable_pi_iff.mpr
  intro ij
  have hc : Measurable (fun z : (Fin J → Config (Site R R) n) × Config (Site R R) n =>
      fieldSpinValue β r B (f ij.1) (z.1 ij.1)) :=
    (continuous_fieldSpinValue β r B (hf ij.1)).measurable.comp
      ((measurable_pi_apply _).comp measurable_fst)
  exact (EuclideanSpace.proj ij.2).continuous.measurable.comp
    (hc.sub (ha.const_smul (∫ x, f ij.1 x)))

theorem fieldSamplesOfObservations_eq {n R J : ℕ} [NeZero R] (β r B : ℝ)
    (h : E2 → ℝ) (f : Fin J → E2 → ℝ) (τ : Fin J → ℝ)
    (hf : ∀ i, Integrable (f i)) (q : ℝ≥0 → Config (Site R R) n) :
    fieldSamplesOfObservations β r B h f
      ((fun i => q (τ i * r ^ 2 / β).toNNReal), q 0) =
        (anchorDir β r B h q, fieldSpinSamples β r B h f τ q) := by
  apply Prod.ext
  · simp only [fieldSamplesOfObservations, anchorDir, anchor, fieldSpinValue,
      rescaledField, zero_mul, zero_div, Real.toNNReal_zero]
  · ext ij
    simp only [fieldSamplesOfObservations, fieldSpinSamples, WithLp.ofLp_toLp]
    rw [fieldAnchoredValue_eq β r B h (f ij.1) (hf ij.1) q (τ ij.1)]

/-- Shifting the anchor and all spin samples together preserves their joint law. -/
theorem fieldSpinSamples_shift {n R J : ℕ} [NeZero R] (hn : 3 ≤ n) (hR : 3 ≤ R)
    {β : ℝ} (hβ : 0 < β) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q : ℝ≥0 → Ω → Config (Site R R) n}
    (hq : IsLangevin β R P q) (r B : ℝ) (h : E2 → ℝ) (f : Fin J → E2 → ℝ)
    (τ : Fin J → ℝ) (hh : Integrable h) (hf : ∀ i, Integrable (f i)) (s : ℝ≥0) :
    P.map (fun o => (anchorDir β r B h (fun u => q u o),
      fieldSpinSamples β r B h f τ (fun u => q u o))) =
    P.map (fun o => (anchorDir β r B h (fun u => q (u + s) o),
      fieldSpinSamples β r B h f τ (fun u => q (u + s) o))) := by
  let t : Fin J → ℝ≥0 := fun i => (τ i * r ^ 2 / β).toNNReal
  let T : ℝ≥0 := ∑ i, t i
  have hshift := field_observation_shift hn hR hβ hq t 0 s T
    (fun i => Finset.single_le_sum (fun i _ => bot_le (a := t i)) (Finset.mem_univ i)) bot_le
  let G := fieldSamplesOfObservations (n := n) (R := R) β r B h f
  have hG : Measurable G := measurable_fieldSamplesOfObservations β r B hh hf
  have h₁ : Measurable (fun o => ((fun i => q (t i) o), q 0 o)) :=
    (measurable_pi_iff.mpr fun i => hq.measurable _).prodMk (hq.measurable _)
  have h₂ : Measurable (fun o => ((fun i => q (t i + s) o), q (0 + s) o)) :=
    (measurable_pi_iff.mpr fun i => hq.measurable _).prodMk (hq.measurable _)
  have he := congrArg (Measure.map G) hshift
  rw [Measure.map_map hG h₁, Measure.map_map hG h₂] at he
  have hl : G ∘ (fun o => ((fun i => q (t i) o), q 0 o)) =
      fun o => (anchorDir β r B h (fun u => q u o),
        fieldSpinSamples β r B h f τ (fun u => q u o)) := by
    funext o
    exact fieldSamplesOfObservations_eq β r B h f τ hf (fun u => q u o)
  have hr : G ∘ (fun o => ((fun i => q (t i + s) o), q (0 + s) o)) =
      fun o => (anchorDir β r B h (fun u => q (u + s) o),
        fieldSpinSamples β r B h f τ (fun u => q (u + s) o)) := by
    funext o
    exact fieldSamplesOfObservations_eq β r B h f τ hf (fun u => q (u + s) o)
  rwa [hl, hr] at he

end SigmaModel
