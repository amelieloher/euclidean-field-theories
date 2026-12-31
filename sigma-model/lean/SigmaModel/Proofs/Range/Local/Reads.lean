module

public import SigmaModel.Defs.Range.Local
public import SigmaModel.Proofs.Point.ConditionalWave.Restrictions
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Ambient fields from arrays of components

The continuous linear maps which read the fields `rangeOneForm` and `rangeTwoForm` at a label from the
array of components in the spins of `J`, and the `L²` norm of a field on labels.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.RangeLocal

open Bg FormCalc

variable {ι : Type} {n : ℕ} {J : Finset ι}

theorem component_arr {κ : Type} [Fintype κ] {p : ℕ} (V : Idx κ n p → ℂ) (I : Idx κ n p) :
    component (arr V) I = V I := by
  have h : ((√(p.factorial : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast p.factorial_pos)).ne'
  change ((√(p.factorial : ℝ) : ℝ) : ℂ) * ((((√(p.factorial : ℝ))⁻¹ : ℝ) : ℂ) * V I) = V I
  rw [Complex.ofReal_inv, mul_inv_cancel_left₀ h]

private theorem component_add {κ : Type} [Fintype κ] {p : ℕ} (u v : Arr ℂ κ n p) (I : Idx κ n p) :
    component (u + v) I = component u I + component v I := by
  simp [component, mul_add]

private theorem component_smul {κ : Type} [Fintype κ] {p : ℕ} (c : ℂ) (v : Arr ℂ κ n p) (I : Idx κ n p) :
    component (c • v) I = c * component v I := by
  simp [component, mul_left_comm]

/-- Read finitely many components, or zero. -/
private noncomputable def readMap {κ S : Type} [Fintype κ] [Fintype S] {p : ℕ} (P : Prop) [Decidable P]
    (e : P → S → Idx κ n p) : Arr ℂ κ n p →L[ℂ] EuclideanSpace ℂ S :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun i => if h : P then component v (e h i) else 0
      map_add' := fun u v => by
        apply PiLp.ext
        intro i
        by_cases h : P <;> simp [h, component_add]
      map_smul' := fun c v => by
        apply PiLp.ext
        intro i
        by_cases h : P <;> simp [h, component_smul] }

open Classical in
/-- The field of a one-form at the label `x`. -/
noncomputable def oneRead (J : Finset ι) (n : ℕ) (x : ι) : Arr ℂ J n 1 →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  readMap (x ∈ J) fun h i _ => (⟨x, h⟩, i)

open Classical in
/-- The field of a two-form at a pair of labels. -/
noncomputable def twoRead (J : Finset ι) (n : ℕ) (x : ι × ι) :
    Arr ℂ J n 2 →L[ℂ] EuclideanSpace ℂ (Fin n × Fin n) :=
  readMap (x.1 ∈ J ∧ x.2 ∈ J) fun h i => ![(⟨x.1, h.1⟩, i.1), (⟨x.2, h.2⟩, i.2)]

/-- The value of a function. -/
noncomputable def zeroRead (J : Finset ι) (n : ℕ) : Arr ℂ J n 0 →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => component v fun k => k.elim0
      map_add' := fun u v => component_add u v _
      map_smul' := fun c v => component_smul c v _ }

open Classical in
theorem oneRead_arr (V : Idx J n 1 → ℂ) (x : ι) :
    oneRead J n x (arr V) = WithLp.toLp 2 fun i => if h : x ∈ J then V (fun _ => (⟨x, h⟩, i)) else 0 := by
  apply PiLp.ext
  intro i
  change (if h : x ∈ J then component (arr V) _ else 0) = _
  simp only [component_arr]

open Classical in
theorem twoRead_arr (V : Idx J n 2 → ℂ) (x : ι × ι) :
    twoRead J n x (arr V) = WithLp.toLp 2 fun i => if h : x.1 ∈ J ∧ x.2 ∈ J then
      V ![(⟨x.1, h.1⟩, i.1), (⟨x.2, h.2⟩, i.2)] else 0 := by
  apply PiLp.ext
  intro i
  change (if h : x.1 ∈ J ∧ x.2 ∈ J then component (arr V) _ else 0) = _
  simp only [component_arr]

theorem zeroRead_arr (V : Idx J n 0 → ℂ) : zeroRead J n (arr V) = V fun k => k.elim0 :=
  component_arr V _

open Classical in
theorem oneRead_off {x : ι} (h : x ∉ J) : oneRead J n x = 0 := by
  ext v i
  change (if h : x ∈ J then component v _ else 0) = 0
  rw [dite_eq_right h]

open Classical in
theorem twoRead_off {x : ι × ι} (h : ¬(x.1 ∈ J ∧ x.2 ∈ J)) : twoRead J n x = 0 := by
  ext v i
  change (if h : x.1 ∈ J ∧ x.2 ∈ J then component v _ else 0) = 0
  rw [dite_eq_right h]

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S]
  {μ : Measure Ω} [SFinite μ]

omit [SFinite μ] [MeasurableSingletonClass S] in
/-- A property which holds almost surely at every label holds almost everywhere. -/
theorem ae_labels {p : Ω × S → Prop} (h : ∀ s, ∀ᵐ ω ∂μ, p (ω, s)) : ∀ᵐ z ∂μ.prod Measure.count, p z := by
  have h1 : {z : Ω × S | ¬p z} ⊆ ⋃ s, {ω | ¬p (ω, s)} ×ˢ {s} := by
    rintro ⟨ω, s⟩ hz
    exact Set.mem_iUnion.2 ⟨s, hz, rfl⟩
  refine measure_mono_null h1 (measure_iUnion_null fun s => ?_)
  rw [Measure.prod_prod, show μ {ω | ¬p (ω, s)} = 0 from h s, zero_mul]

omit [SFinite μ] in
/-- The square of the norm of a field on labels. -/
theorem field_norm_sq {E : Type*} [NormedAddCommGroup E] (d : Lp E 2 (μ.prod (Measure.count : Measure S))) :
    ENNReal.ofReal (‖d‖ ^ 2) = ∫⁻ ω, ∑' s, ENNReal.ofReal (‖d (ω, s)‖ ^ 2) ∂μ := by
  rw [ConditionalWave.lp_lintegral_sq, lintegral_prod _
    ((Lp.aestronglyMeasurable d).norm.aemeasurable.pow_const 2).ennreal_ofReal]
  simp_rw [lintegral_count]

end SigmaModel.RangeLocal
