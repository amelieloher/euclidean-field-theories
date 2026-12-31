module

public import KPZ.Defs.TrialOperators
public import KPZ.Statements.Sec05.Comparison
import KPZ.Proofs.Sec05.Trial.Signed
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-! Test duality for variation on the half-open representatives used in
Lemma 6.7. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Futures

public theorem measurable_project (l : ℝ≥0∞) (n : ℕ) :
    Measurable (projectPositions l (n := n)) := by
  refine measurable_pi_iff.mpr fun i => (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.mpr fun j => ?_)
  have hx : Measurable (fun X : Fin n → Plane => X i j) :=
    (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) j).measurable.comp
      (measurable_pi_apply i)
  have hcast : Measurable (fun z : ℤ => (z : ℝ)) := measurable_of_countable _
  exact hx.sub (measurable_const.mul (hcast.comp
    ((hx.div_const l.toReal).add_const (1 / 2)).floor))

public theorem project_add_period {l : ℝ≥0∞} (hl : l.toReal ≠ 0) {n : ℕ}
    (X β : Fin n → Plane) (hβ : ∀ i, β i ∈ lattice l) :
    projectPositions l (X + β) = projectPositions l X := by
  funext i
  obtain ⟨m, hm⟩ := hβ i
  ext j
  have hb : β i j = l.toReal * (m j : ℝ) := (congrArg (fun x : Plane => x j) hm).symm
  change X i j + β i j - l.toReal * (⌊(X i j + β i j) / l.toReal + 1 / 2⌋ : ℝ) =
    X i j - l.toReal * (⌊X i j / l.toReal + 1 / 2⌋ : ℝ)
  rw [hb, add_div, mul_comm l.toReal, mul_div_cancel_right₀ _ hl]
  rw [add_right_comm (X i j / l.toReal), Int.floor_add_intCast, Int.cast_add]
  ring

private theorem project_sub_mem_lattice (l : ℝ≥0∞) {n : ℕ}
    (X : Fin n → Plane) (i : Fin n) : (projectPositions l X - X) i ∈ lattice l := by
  refine ⟨fun j => -⌊X i j / l.toReal + 1 / 2⌋, ?_⟩
  ext j
  change l.toReal * ((-⌊X i j / l.toReal + 1 / 2⌋ : ℤ) : ℝ) =
    X i j - l.toReal * (⌊X i j / l.toReal + 1 / 2⌋ : ℝ) - X i j
  rw [Int.cast_neg]
  ring

public theorem periodic_comp_project {l : ℝ≥0∞} {n : ℕ}
    {f : (Fin n → Plane) → ℝ} (hf : IsPeriodicTest l f) :
    f ∘ projectPositions l = f := by
  funext X
  simpa only [Function.comp_apply, add_sub_cancel] using
    hf (projectPositions l X - X) (project_sub_mem_lattice l X) X

public theorem project_idem {l : ℝ≥0∞} (hl : l.toReal ≠ 0) {n : ℕ}
    (X : Fin n → Plane) : projectPositions l (projectPositions l X) = projectPositions l X := by
  simpa only [add_sub_cancel] using project_add_period hl X
    (projectPositions l X - X) (project_sub_mem_lattice l X)

public theorem projected_map {l : ℝ≥0∞} (hl : l.toReal ≠ 0) {n : ℕ}
    (ν : PositionMeasures n) : IsProjectedMeasure l (ν.map (projectPositions l)) := by
  ext S hS
  have hm := measurable_project l n
  rw [VectorMeasure.map_apply _ hm hS, VectorMeasure.map_apply _ hm (hm hS),
    VectorMeasure.map_apply _ hm hS]
  exact congrArg ν (Set.ext fun X => by simp only [mem_preimage, project_idem hl])

section Signed

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

public theorem signedIntegrable_bounded (ν : SignedMeasure A) {f : A → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    ν.Integrable f := by
  rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
  exact Trial.integrable_bounded hf hM

public theorem integrateSigned_map_bounded (ν : SignedMeasure A) {g : A → B}
    (hg : Measurable g) {f : B → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    integrateSigned (ν.map g) f = integrateSigned ν (f ∘ g) :=
  VectorMeasure.integral_map hg hf.aestronglyMeasurable
    (signedIntegrable_bounded ν (hf.comp hg) fun x => hM (g x))

public theorem integrateSigned_toMeasure (μ : Measure A) [IsFiniteMeasure μ] (f : A → ℝ) :
    integrateSigned μ.toSignedMeasure f = ∫ x, f x ∂μ := by
  have hmul : ContinuousLinearMap.mul ℝ ℝ = (ContinuousLinearMap.lsmul ℝ ℝ).flip := by
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro y
    change x * y = y * x
    exact mul_comm _ _
  unfold integrateSigned
  rw [hmul]
  exact VectorMeasure.integral_toSignedMeasure

public theorem integrateSigned_indicator (ν : SignedMeasure A) {S : Set A}
    (hS : MeasurableSet S) :
    integrateSigned ν (S.indicator (fun _ => 1)) = ν S := by
  let : IsFiniteMeasure ν.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  unfold integrateSigned
  rw [VectorMeasure.integral_indicator_const 1 hS]
  exact one_mul _

public theorem signedIntegrals_ext (ν σ : SignedMeasure A)
    (h : ∀ f : A → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
      integrateSigned ν f = integrateSigned σ f) : ν = σ := by
  classical
  ext S hS
  have hb (x : A) : |S.indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by
    by_cases hx : x ∈ S <;> simp [hx]
  simpa only [integrateSigned_indicator _ hS] using
    h _ (measurable_const.indicator hS) hb

public theorem signedIntegral_abs_bound (ν : SignedMeasure A) {f : A → ℝ} {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) :
    |integrateSigned ν f| ≤ M * ν.totalVariation.real univ := by
  let : IsFiniteMeasure ν.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  have h := VectorMeasure.norm_integral_le_of_norm_le_const
    (μ := ν) (B := ContinuousLinearMap.mul ℝ ℝ) (f := f)
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hM x))
  rw [Real.norm_eq_abs, ContinuousLinearMap.opNorm_mul, mul_one,
    ← SignedMeasure.totalVariation_eq_variation] at h
  exact h

private theorem hahnTest (ν : SignedMeasure A) :
    ∃ f : A → ℝ, Measurable f ∧ (∀ x, |f x| ≤ 1) ∧
      integrateSigned ν f = ν.totalVariation.real univ := by
  classical
  obtain ⟨S, hS, hpos, hneg, hp, hn⟩ := ν.toJordanDecomposition_spec
  let p := S.indicator (fun _ => (1 : ℝ))
  let m := Sᶜ.indicator (fun _ => (1 : ℝ))
  have hpm : Measurable p := measurable_const.indicator hS
  have hmm : Measurable m := measurable_const.indicator hS.compl
  have hb (R : Set A) (x : A) : |R.indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by
    by_cases hx : x ∈ R <;> simp [hx]
  refine ⟨p - m, hpm.sub hmm, fun x => ?_, ?_⟩
  · by_cases hx : x ∈ S <;> simp [p, m, hx]
  · have he : ν.totalVariation.real univ = ν S - ν Sᶜ := by
      rw [SignedMeasure.totalVariation, measureReal_add_apply, hp, hn,
        SignedMeasure.toMeasureOfZeroLE_real_apply _ _ _ MeasurableSet.univ,
        SignedMeasure.toMeasureOfLEZero_real_apply _ _ _ MeasurableSet.univ]
      simp only [inter_univ, sub_eq_add_neg]
    rw [he]
    change ν.integral (p - m) (ContinuousLinearMap.mul ℝ ℝ) = _
    rw [VectorMeasure.integral_sub (signedIntegrable_bounded ν hpm (hb S))
      (signedIntegrable_bounded ν hmm (hb Sᶜ))]
    change integrateSigned ν p - integrateSigned ν m = _
    rw [integrateSigned_indicator ν hS, integrateSigned_indicator ν hS.compl]

end Signed

public theorem variation_one {n : ℕ} (ν : PositionMeasures n) :
    weightedVariation 1 ν = ν.totalVariation univ := by
  simp [weightedVariation]

public theorem projected_variation_bound {l : ℝ≥0∞} (hl : l.toReal ≠ 0) {n : ℕ}
    (ν : PositionMeasures n) (hν : IsProjectedMeasure l ν) {E : ℝ≥0∞}
    (h : ∀ f ∈ unitTests l n, ENNReal.ofReal |integrateSigned ν f| ≤ E) :
    weightedVariation 1 ν ≤ E := by
  obtain ⟨f, hfm, hfb, hf⟩ := hahnTest ν
  let g := f ∘ projectPositions l
  have hg : g ∈ unitTests l n := ⟨hfm.comp (measurable_project l n),
    fun β hβ X => congrArg f (project_add_period hl X β hβ), fun X => hfb _⟩
  have he : integrateSigned ν g = integrateSigned ν f :=
    (integrateSigned_map_bounded ν (measurable_project l n) hfm hfb).symm.trans
      (congrArg (fun σ => integrateSigned σ f) hν)
  have hb := h g hg
  rw [he, hf, abs_of_nonneg measureReal_nonneg, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)] at hb
  rwa [variation_one]

end KPZ.Futures
