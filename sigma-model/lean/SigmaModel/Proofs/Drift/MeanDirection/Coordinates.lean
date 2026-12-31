module

public import SigmaModel.Statements.Drift.MeanDirection
public import SigmaModel.Proofs.Bg.Gauss.Sphere.SphereChart
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Coordinates for the mean-direction formula (L2503–L2511) -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace SigmaModel.DriftMeanCoordinates

noncomputable section

def cons {d : ℕ} (r : ℝ) (u : Amb d) : Amb (d + 1) :=
  WithLp.toLp 2 (Fin.cons r fun j => u j)

def tail {d : ℕ} (v : Amb (d + 1)) : Amb d :=
  WithLp.toLp 2 fun j => v j.succ

@[simp] theorem cons_zero_coord {d : ℕ} (r : ℝ) (u : Amb d) : cons r u 0 = r := rfl

@[simp] theorem cons_succ_coord {d : ℕ} (r : ℝ) (u : Amb d) (j : Fin d) :
    cons r u j.succ = u j := rfl

@[simp] theorem tail_coord {d : ℕ} (v : Amb (d + 1)) (j : Fin d) :
    tail v j = v j.succ := rfl

@[simp] theorem tail_cons {d : ℕ} (r : ℝ) (u : Amb d) : tail (cons r u) = u := by
  ext j
  rfl

theorem cons_tail {d : ℕ} (v : Amb (d + 1)) : cons (v 0) (tail v) = v := by
  ext j
  exact Fin.cases rfl (fun _ => rfl) j

theorem continuous_coord {d : ℕ} (i : Fin d) : Continuous (fun v : Amb d => v i) :=
  (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)

theorem continuous_euclidean {d : ℕ} {X : Type*} [TopologicalSpace X] {f : X → Amb d}
    (hf : ∀ j, Continuous fun x => f x j) : Continuous f := by
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi hf)

theorem norm_cons_sq {d : ℕ} (r : ℝ) (u : Amb d) :
    ‖cons r u‖ ^ 2 = r ^ 2 + ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq u]
  simp [Real.norm_eq_abs, sq_abs]

def pole (d : ℕ) : Sph (d + 1) :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

@[simp] theorem inner_pole {d : ℕ} (v : Amb (d + 1)) :
    inner ℝ (pole d : Amb (d + 1)) v = v 0 := by
  rw [pole, EuclideanSpace.inner_single_left]
  simp

def tangentInclusion (d : ℕ) : Amb d →ₗᵢ[ℝ] Bg.SpinTangent (pole d) where
  toFun u := ⟨cons 0 u, by simp [Submodule.mem_orthogonal_singleton_iff_inner_right]⟩
  map_add' u v := by
    apply Subtype.ext
    ext j
    exact Fin.cases (by simp) (fun _ => rfl) j
  map_smul' r u := by
    apply Subtype.ext
    ext j
    exact Fin.cases (by simp) (fun _ => rfl) j
  norm_map' u := by
    change ‖cons 0 u‖ = ‖u‖
    have h := norm_cons_sq 0 u
    nlinarith [norm_nonneg (cons 0 u), norm_nonneg u]

def tangentEquiv (d : ℕ) : Amb d ≃ₗᵢ[ℝ] Bg.SpinTangent (pole d) :=
  LinearIsometryEquiv.ofSurjective (tangentInclusion d) fun v => by
    have hv : (v : Amb (d + 1)) 0 = 0 := by
      exact (inner_pole _).symm.trans
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property)
    refine ⟨tail v, Subtype.ext ?_⟩
    change cons 0 (tail v) = (v : Amb (d + 1))
    rw [← hv, cons_tail]

@[simp] theorem chart_first {d : ℕ} (u : Amb d) :
    driftChart u 0 = Real.sqrt (1 - ‖u‖ ^ 2) := rfl

@[simp] theorem chart_tail {d : ℕ} (u : Amb d) : tail (driftChart u) = u := tail_cons _ _

theorem continuous_chart {d : ℕ} : Continuous (@driftChart d) := by
  apply continuous_euclidean
  intro j
  refine Fin.cases ?_ (fun i => continuous_coord i) j
  change Continuous fun u : Amb d => Real.sqrt (1 - ‖u‖ ^ 2)
  fun_prop

theorem chart_norm {d : ℕ} (u : Amb d) (hu : ‖u‖ ≤ 1) : ‖driftChart u‖ = 1 := by
  change ‖cons (Real.sqrt (1 - ‖u‖ ^ 2)) u‖ = 1
  have h : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have he := norm_cons_sq (Real.sqrt (1 - ‖u‖ ^ 2)) u
  rw [Real.sq_sqrt h] at he
  nlinarith [norm_nonneg (cons (Real.sqrt (1 - ‖u‖ ^ 2)) u)]

theorem chart_tangent {d : ℕ} (u : Amb d) :
    Bg.spinGraphChart (pole d) (tangentEquiv d u) = driftChart u := by
  unfold Bg.spinGraphChart
  rw [LinearIsometryEquiv.norm_map]
  ext j
  change (Real.sqrt (1 - ‖u‖ ^ 2) • EuclideanSpace.single 0 1 + cons 0 u : Amb (d + 1)) j
    = cons (Real.sqrt (1 - ‖u‖ ^ 2)) u j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp
  · simp [Fin.succ_ne_zero]

variable {I E : Type*} [Fintype I] [Zero I] [DecidableEq I]

abbrev Free (I : Type*) [Zero I] (d : ℕ) := ({x : I // x ≠ 0} × Fin d) → ℝ

def setPin {d : ℕ} (z : Free I d) (x : I) : Amb d :=
  WithLp.toLp 2 fun j => if hx : x ≠ 0 then z (⟨x, hx⟩, j) else 0

omit [Fintype I] in
@[simp] theorem setPin_zero {d : ℕ} (z : Free I d) : setPin z 0 = 0 := by
  ext j
  simp [setPin]

omit [Fintype I] in
@[simp] theorem setPin_coord {d : ℕ} (z : Free I d) (x : I) (hx : x ≠ 0)
    (j : Fin d) : setPin z x j = z (⟨x, hx⟩, j) := dite_eq_left hx

def mean [AddCommGroup E] [Module ℝ E] (v : I → E) : E :=
  (Fintype.card I : ℝ)⁻¹ • ∑ x, v x

omit [DecidableEq I] in
private theorem card_pos : 0 < (Fintype.card I : ℝ) := by
  let : Nonempty I := ⟨0⟩
  exact_mod_cast Fintype.card_pos

omit [Zero I] [DecidableEq I] in
theorem mean_add [AddCommGroup E] [Module ℝ E] (u v : I → E) :
    mean (u + v) = mean u + mean v := by
  simp [mean, Finset.sum_add_distrib, smul_add]

omit [DecidableEq I] in
theorem mean_const [AddCommGroup E] [Module ℝ E] (b : E) :
    mean (fun _ : I => b) = b := by
  rw [mean, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ card_pos.ne', one_smul]

omit [DecidableEq I] in
theorem mean_sub_const [AddCommGroup E] [Module ℝ E] (u : I → E) (b : E) :
    mean (fun x => u x - b) = mean u - b := by
  change mean (u - fun _ => b) = _
  rw [sub_eq_add_neg, mean_add]
  change mean u + mean (fun _ : I => -b) = _
  rw [mean_const, sub_eq_add_neg]

omit [Zero I] [DecidableEq I] in
theorem continuous_mean [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous (mean : (I → E) → E) := by
  unfold mean
  fun_prop

omit [DecidableEq I] in
theorem norm_mean_le_one [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : I → E) (hu : ∀ x, ‖u x‖ ≤ 1) : ‖mean u‖ ≤ 1 := by
  rw [mean, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr card_pos.le)]
  calc
    _ ≤ (Fintype.card I : ℝ)⁻¹ * ∑ x, ‖u x‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr card_pos.le)
    _ ≤ (Fintype.card I : ℝ)⁻¹ * ∑ _ : I, (1 : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hu x) (inv_nonneg.mpr card_pos.le)
    _ = 1 := by simp [card_pos.ne']

def gauge {d : ℕ} (z : Free I d) (x : I) : Amb d :=
  setPin z x - mean (setPin z)

@[simp] theorem mean_gauge {d : ℕ} (z : Free I d) : mean (gauge z) = 0 := by
  change mean (fun x => setPin z x - mean (setPin z)) = 0
  rw [mean_sub_const, sub_self]

def gaugeEquiv (I : Type*) [Fintype I] [Zero I] [DecidableEq I] (d : ℕ) :
    (Free I d × Amb d) ≃ₗ[ℝ] (I → Amb d) where
  toFun p x := gauge p.1 x + p.2
  invFun u := (fun p => u p.1 p.2 - u 0 p.2, mean u)
  left_inv p := by
    apply Prod.ext
    · funext p'
      rcases p' with ⟨⟨x, hx⟩, j⟩
      change (gauge p.1 x + p.2) j - (gauge p.1 0 + p.2) j = p.1 (⟨x, hx⟩, j)
      simp [gauge, hx]
    · change mean (gauge p.1 + fun _ => p.2) = p.2
      rw [mean_add, mean_const, mean_gauge, zero_add]
  right_inv u := by
    let z : Free I d := fun p => u p.1 p.2 - u 0 p.2
    have hz (x : I) : setPin z x = u x - u 0 := by
      by_cases h : x = 0
      · simp [h]
      · ext j
        simp [setPin_coord, h, z]
    have hm : mean (setPin z) = mean u - u 0 := by
      rw [show setPin z = fun x => u x - u 0 from funext hz, mean_sub_const]
    funext x
    change setPin z x - mean (setPin z) + mean u = u x
    rw [hz, hm]
    abel
  map_add' p q := by
    have hp : setPin (p.1 + q.1) = setPin p.1 + setPin q.1 := by
      funext x
      by_cases h : x = 0
      · simp [h]
      · ext j
        simp [setPin_coord, h]
    funext x
    change setPin (p.1 + q.1) x - mean (setPin (p.1 + q.1)) + (p.2 + q.2) =
      setPin p.1 x - mean (setPin p.1) + p.2 + (setPin q.1 x - mean (setPin q.1) + q.2)
    rw [hp, mean_add]
    change setPin p.1 x + setPin q.1 x - _ + _ = _
    abel
  map_smul' r p := by
    have hp : setPin (r • p.1) = r • setPin p.1 := by
      funext x
      by_cases h : x = 0
      · simp [h]
      · ext j
        simp [setPin_coord, h]
    funext x
    change setPin (r • p.1) x - mean (setPin (r • p.1)) + r • p.2 =
      r • (setPin p.1 x - mean (setPin p.1) + p.2)
    rw [hp]
    simp [mean, Finset.smul_sum, smul_sub, smul_add, smul_comm r]

theorem continuous_gauge {d : ℕ} : Continuous (gauge : Free I d → I → Amb d) := by
  have h : Continuous (fun z : Free I d =>
      (gaugeEquiv I d).toContinuousLinearEquiv (z, (0 : Amb d))) :=
    (gaugeEquiv I d).toContinuousLinearEquiv.continuous.comp
      (continuous_id.prodMk continuous_const)
  refine h.congr ?_
  intro z
  funext x
  change gauge z x + 0 = _
  simp

theorem gaugeEquiv_apply {d : ℕ} (z : Free I d) (b : Amb d) (x : I) :
    gaugeEquiv I d (z, b) x = gauge z x + b := rfl

theorem mean_gaugeEquiv {d : ℕ} (z : Free I d) (b : Amb d) :
    mean (gaugeEquiv I d (z, b)) = b := by
  change mean (gauge z + fun _ => b) = b
  rw [mean_add, mean_gauge, mean_const, zero_add]

theorem gauge_site {d s : ℕ} [NeZero s] (z : Free (Site s s) d) :
    gauge z = driftMeanGauge z := by
  funext x
  ext j
  simp [driftMeanGauge, gauge, setPin, mean, Fintype.card_prod, ZMod.card, pow_two,
    WithLp.ofLp_sum, Finset.sum_apply]

theorem exists_integral_gaugeEquiv (I : Type*) [Fintype I] [Zero I] [DecidableEq I] (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : (I → Amb d) → ℝ,
      (∫ u, f u) = c * ∫ p : Free I d × Amb d, f (gaugeEquiv I d p) := by
  let L := (gaugeEquiv I d).toContinuousLinearEquiv
  let μ := (volume : Measure (I → Amb d)).map L.symm
  let ν := (volume : Measure (Free I d × Amb d))
  have : μ.IsAddHaarMeasure := L.symm.isAddHaarMeasure_map _
  have : ν.IsAddHaarMeasure := by
    change ((volume : Measure (Free I d)).prod (volume : Measure (Amb d))).IsAddHaarMeasure
    exact Measure.prod.instIsAddHaarMeasure _ _
  let c := Measure.addHaarScalarFactor μ ν
  have hc : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν
  refine ⟨c, by exact_mod_cast hc, fun f => ?_⟩
  have h : μ = (c : ℝ≥0∞) • ν := Measure.isAddLeftInvariant_eq_smul μ ν
  have hL : MeasurePreserving L.symm (volume : Measure (I → Amb d)) μ :=
    ⟨L.symm.continuous.measurable, rfl⟩
  calc
    _ = ∫ u, f (L (L.symm u)) := by simp
    _ = ∫ p, f (L p) ∂μ := hL.integral_comp
      L.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun p => f (L p))
    _ = _ := by rw [h, integral_smul_measure]; simp [L, ν, smul_eq_mul]

end

end SigmaModel.DriftMeanCoordinates

