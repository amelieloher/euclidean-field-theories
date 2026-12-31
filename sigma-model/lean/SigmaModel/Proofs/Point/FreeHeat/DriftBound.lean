module

public import SigmaModel.Proofs.Point.FreeHeat.Drift
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-! The weighted norm bounds the crossing-bond drift in PointFreeHeatApprox,
L7446–L7488 and survey §3.3. -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.FreeHeat

open Bg

noncomputable section

variable {n t w : ℕ} (I A : Finset (Site t w))

private theorem exterior_zero (x : I)
    (hx : ¬ ∃ z ∉ I, siteDist x z = 1) (q : Config (Site t w) n) :
    exteriorField I q x = 0 := by
  have hp (i : Fin 2) : (x : Site t w) + step t w i ∈ I := by
    by_contra h
    apply hx
    refine ⟨_, h, ?_⟩
    have hd : siteDist (x : Site t w) (x + step t w i) ≤ 1 :=
      PathGeometry.dist_step_le ((x : Site t w), i)
    have hne : siteDist (x : Site t w) (x + step t w i) ≠ 0 :=
      fun he => h (((PathGeometry.dist_zero_iff _ _).mp he) ▸ x.property)
    omega
  have hm (i : Fin 2) : (x : Site t w) - step t w i ∈ I := by
    by_contra h
    apply hx
    refine ⟨_, h, ?_⟩
    have hd : siteDist ((x : Site t w) - step t w i)
        ((x : Site t w) - step t w i + step t w i) ≤ 1 :=
      PathGeometry.dist_step_le ((x : Site t w) - step t w i, i)
    rw [sub_add_cancel, PathGeometry.dist_comm] at hd
    have hne : siteDist (x : Site t w) (x - step t w i) ≠ 0 :=
      fun he => h (((PathGeometry.dist_zero_iff _ _).mp he) ▸ x.property)
    omega
  simp [exteriorField, hp, hm]

private theorem weight_boundary {α b : ℝ} (hα : 0 ≤ α) (hA : A.Nonempty)
    (h : RangeCollar A I b) (x : I) (hx : ∃ z ∉ I, siteDist x z = 1) :
    Real.exp (α * b) - 1 ≤ rangeWeight A α x - 1 := by
  apply sub_le_sub_right
  unfold rangeWeight
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hα
  unfold rangeRadius
  rw [dite_eq_left hA]
  obtain ⟨y, hy, he⟩ := Finset.exists_mem_eq_inf' hA (siteDist (x : Site t w))
  rw [he, PathGeometry.dist_comm]
  exact h.2 y hy x x.property hx

variable {ν : Measure (Config I n)} [SFinite ν]

omit [SFinite ν] in
/-- Finite site weights act on L² fields by multiplication. -/
private theorem weighted_memLp (w : I → ℝ) (d : FormL2 ν) :
    MemLp (fun z : Config I n × I => w z.2 • d z) 2 (ν.prod Measure.count) := by
  let M := ∑ x : I, |w x|
  have hm : Measurable (fun z : Config I n × I => w z.2 • d z) :=
    ((measurable_of_countable w).comp measurable_snd).smul (Lp.stronglyMeasurable d).measurable
  apply ((Lp.memLp d).norm.const_mul M).mono' hm.aestronglyMeasurable
  refine Filter.Eventually.of_forall fun z => ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun x _ => abs_nonneg (w x)) (Finset.mem_univ z.2)) (norm_nonneg _)

private theorem slice_norm_le {X J E : Type*} [MeasurableSpace X] [MeasurableSpace J]
    [MeasurableSingletonClass J] [Countable J] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ρ : Measure X} [SFinite ρ] (x : J) (d : Lp E 2 (ρ.prod Measure.count)) :
    ‖slice x d‖ ≤ ‖d‖ := by
  have h := pullLp_norm_le (E := E) (r := fun q : X => (q, x))
    (measurable_id.prodMk measurable_const) (a := 1) zero_le_one
    (by simpa only [ENNReal.ofReal_one] using slice_map_le (μ := ρ) x) d
  have he : pullLp (measurable_id.prodMk measurable_const) ENNReal.ofReal_ne_top
      (show ρ.map (fun q => (q, x)) ≤ ENNReal.ofReal 1 • ρ.prod Measure.count from
        by simpa only [ENNReal.ofReal_one] using slice_map_le (μ := ρ) x) d = slice x d := by
    apply Lp.ext
    exact (pullLp_ae _ _ _ d).trans (slice_ae x d).symm
  rw [he, Real.sqrt_one, one_mul] at h
  exact h

variable {μ : Measure (Config (Site t w) n)} {a : ℝ}
    (ha : 0 ≤ a) (hle : μ.map I.restrict ≤ ENNReal.ofReal a • ν)

include ha in
/-- Estimate the drift by the gradient with the off-support weight. -/
theorem drift_weight_le {α b : ℝ} (hα : 0 ≤ α) (hA : A.Nonempty)
    (hcollar : RangeCollar A I b) (hW : 0 < Real.exp (α * b) - 1)
    (d : FormL2 ν) {R : ℝ} (hR : 0 ≤ R)
    (hd : rangeWeightedNorm (fun x : I => rangeWeight A α x - 1) d ^ 2 ≤
      ENNReal.ofReal (R ^ 2)) :
    ‖drift I ENNReal.ofReal_ne_top hle d‖ ≤
      (I.card : ℝ) * (4 / (Real.exp (α * b) - 1)) * Real.sqrt a * R := by
  let W := Real.exp (α * b) - 1
  let w (x : I) := rangeWeight A α x - 1
  let D := (weighted_memLp I w d).toLp _
  have hD : ‖D‖ ≤ R := by
    apply (sq_le_sq₀ (norm_nonneg _) hR).mp
    apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg R)).mp
    rw [ENNReal.ofReal_pow (norm_nonneg _) 2, Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), eLpNorm_congr_ae
        (weighted_memLp I w d).coeFn_toLp]
    exact hd
  have hsite (x : I) : ‖(driftSite_memLp I ENNReal.ofReal_ne_top hle x d).toLp _‖ ≤
      (4 / W) * Real.sqrt a * R := by
    let v := pullLp (Finset.measurable_restrict I) ENNReal.ofReal_ne_top hle (slice x D)
    have hv : v =ᵐ[μ] fun q => w x • d (I.restrict q, x) := by
      let hm : Measure.QuasiMeasurePreserving I.restrict μ ν :=
        ⟨Finset.measurable_restrict I, Measure.absolutelyContinuous_of_le_smul hle⟩
      have hD' := (Measure.ae_ae_of_ae_prod (weighted_memLp I w d).coeFn_toLp).mono
        fun _ hq => Measure.ae_count_iff.mp hq x
      exact (pullLp_ae _ _ _ _).trans (hm.ae_eq_comp ((slice_ae x D).trans hD'))
    let p := (driftSite_memLp I ENNReal.ofReal_ne_top hle x d).toLp _
    have hnorm : ‖p‖ ≤ ‖((4 / W : ℝ) : ℂ) • v‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [(driftSite_memLp I ENNReal.ofReal_ne_top hle x d).coeFn_toLp,
        hv, Lp.coeFn_smul ((4 / W : ℝ) : ℂ) v] with q hp hq hs
      change ‖p q‖ ≤ ‖(((4 / W : ℝ) : ℂ) • v) q‖
      rw [show p q = _ from hp, hs, Pi.smul_apply, hq, norm_smul, norm_smul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 4 / W)]
      by_cases hx : ∃ z ∉ I, siteDist x z = 1
      · have hw : W ≤ w x := weight_boundary I A hα hA hcollar x hx
        refine (driftSite_bound I x d q).trans ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (hW.le.trans hw), ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        rw [div_mul_eq_mul_div, le_div_iff₀ hW]
        linarith
      · rw [driftSite, exterior_zero I x hx, show complexVec (0 : Amb n) = 0 by
          apply norm_eq_zero.mp
          rw [complexVec_norm, norm_zero], inner_zero_left, norm_zero]
        positivity
    have hvn := pullLp_norm_le (Finset.measurable_restrict I) ha hle (slice x D)
    calc
      ‖p‖ ≤ ‖((4 / W : ℝ) : ℂ) • v‖ := hnorm
      _ = (4 / W) * ‖v‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      _ ≤ (4 / W) * (Real.sqrt a * R) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hvn.trans (mul_le_mul_of_nonneg_left
          ((slice_norm_le x D).trans hD) (Real.sqrt_nonneg _))
      _ = _ := by ring
  unfold drift
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _x : I, (4 / W) * Real.sqrt a * R := Finset.sum_le_sum fun x _ => hsite x
    _ = _ := by simp [W]; ring

end

end SigmaModel.FreeHeat
