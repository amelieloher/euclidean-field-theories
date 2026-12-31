module

public import KPZ.Defs.Bridge
import KPZ.Proofs.Foundations.BridgeTilt.Std
import KPZ.Proofs.Foundations.Bridge.Law
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Split.Gluing
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import KPZ.Proofs.Common.Bridge

/-!
# Coordinate increments of the bridge after subtracting the chord

The centered increment in the proof of Lemma 8.3 has variance
`(t - s) * (v - u) * (1 - (v - u))` on normalized times `0 ≤ u ≤ v ≤ 1`.
-/

open MeasureTheory ProbabilityTheory
open scoped unitInterval InnerProductSpace

namespace KPZ.SampledPath

open Foundations

@[expose] public def centeredPath (s t : ℝ) (x y : Plane) (X : Path) (u : ℝ) : Plane :=
  X (s + u * (t - s)) - x - u • (y - x)

private theorem centered_bridgePath {s t : ℝ} (hst : s < t) (x y : Plane)
    (b : C(unitInterval, Plane)) (u : unitInterval) :
    centeredPath s t x y (bridgePath s t x y b) u = Real.sqrt (t - s) • b u := by
  have he : (s + (u : ℝ) * (t - s) - s) / (t - s) = u := by
    field_simp [sub_ne_zero.mpr hst.ne']
    ring
  have hu : Set.projIcc 0 1 zero_le_one (u : ℝ) = u := by
    exact Set.projIcc_of_mem zero_le_one u.property
  unfold centeredPath
  change x + (_ : ℝ) • (y - x) + Real.sqrt (t - s) • b _ - x - (u : ℝ) • (y - x) = _
  rw [he, hu]
  abel

public theorem bridge_ae_ends {s t : ℝ} (hst : s < t) (x y : Plane) :
    ∀ᵐ X ∂bridge s t x y, X s = x ∧ X t = y := by
  have he : MeasurableSet {X : Path | X s = x ∧ X t = y} :=
    (measurableSet_eq_fun (ContinuousMap.measurable_eval s) measurable_const).inter
      (measurableSet_eq_fun (ContinuousMap.measurable_eval t) measurable_const)
  rw [bridge, ae_map_iff (KPZ.measurable_bridgePath_fixed s t x y).aemeasurable he]
  filter_upwards [split_bridge_endpoints] with b hb
  have hs := centered_bridgePath hst x y b 0
  have ht := centered_bridgePath hst x y b 1
  refine ⟨?_, ?_⟩
  · simpa [centeredPath, hb.1, sub_eq_zero] using hs
  · have hh : s + (1 : ℝ) * (t - s) = t := by ring
    change (bridgePath s t x y b) (s + (1 : ℝ) * (t - s)) - x -
      (1 : ℝ) • (y - x) = Real.sqrt (t - s) • b 1 at ht
    rw [hh, one_smul, hb.2, smul_zero] at ht
    exact sub_eq_zero.mp (by simpa only [sub_sub_sub_cancel_right] using ht)

private theorem std_coord_mean (u : unitInterval) (i : Fin 2) :
    (∫ b : C(unitInterval, Plane), b u i ∂stdBridge) = 0 := by
  have hi : ∀ j, Integrable (fun b : C(unitInterval, Plane) => b u j) stdBridge :=
    fun j => (BridgeTilt.memLp_coord Foundations.stdBridge u j).integrable one_le_two
  rw [← eval_integral_piLp hi, Foundations.stdBridge.integral_eval]
  rfl

private theorem std_increment_square (u w : unitInterval) (huw : u ≤ w) (i : Fin 2) :
    (∫ b : C(unitInterval, Plane), (b w i - b u i) ^ 2 ∂stdBridge) =
      ((w : ℝ) - u) * (1 - ((w : ℝ) - u)) := by
  have h := Foundations.stdBridge
  have hwu : (u : ℝ) ≤ w := huw
  have hi (a b : unitInterval) :
      Integrable (fun X : C(unitInterval, Plane) => X a i * X b i) stdBridge :=
    (BridgeTilt.memLp_coord h a i).integrable_mul (BridgeTilt.memLp_coord h b i)
  have he (b : C(unitInterval, Plane)) :
      (b w i - b u i) ^ 2 = b w i * b w i - 2 * (b u i * b w i) + b u i * b u i := by ring
  simp_rw [he]
  rw [integral_add (f := fun b => b w i * b w i - 2 * (b u i * b w i))
    ((hi w w).sub ((hi u w).const_mul 2)) (hi u u),
    integral_sub (hi w w) ((hi u w).const_mul 2), integral_const_mul,
    h.integral_coord_mul, h.integral_coord_mul, h.integral_coord_mul]
  simp only [ite_true, min_self, min_eq_left hwu]
  ring

public theorem bridge_centered_increment {s t : ℝ} (hst : s < t) (x y : Plane)
    (u w : unitInterval) (huw : u ≤ w) (i : Fin 2) :
    let D : Path → ℝ := fun X =>
      centeredPath s t x y X w i - centeredPath s t x y X u i
    (∫ X, D X ∂bridge s t x y) = 0 ∧
    (∫ X, D X ^ 2 ∂bridge s t x y) =
      (t - s) * ((w : ℝ) - u) * (1 - ((w : ℝ) - u)) := by
  intro D
  have hev (a : unitInterval) : Measurable (fun X : Path => centeredPath s t x y X a i) := by
    change Measurable (fun X : Path => (X (s + (a : ℝ) * (t - s))) i - x i - (a : ℝ) * (y i - x i))
    exact (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).measurable.comp
      (ContinuousMap.measurable_eval _)).sub_const _).sub_const _
  have hD : Measurable D := (hev w).sub (hev u)
  have he (b : C(unitInterval, Plane)) : D (bridgePath s t x y b) =
      Real.sqrt (t - s) * (b w i - b u i) := by
    simp only [D, centered_bridgePath hst, PiLp.smul_apply, smul_eq_mul, mul_sub]
  have hi (a : unitInterval) :
      Integrable (fun b : C(unitInterval, Plane) => b a i) stdBridge :=
    (BridgeTilt.memLp_coord Foundations.stdBridge a i).integrable one_le_two
  constructor
  · rw [bridge, integral_map (KPZ.measurable_bridgePath_fixed s t x y).aemeasurable
      hD.aestronglyMeasurable]
    simp_rw [he]
    rw [integral_const_mul, integral_sub (hi w) (hi u), std_coord_mean, std_coord_mean,
      sub_self, mul_zero]
  · have hs : Measurable (fun X => D X ^ 2) := hD.pow_const 2
    rw [bridge, integral_map (KPZ.measurable_bridgePath_fixed s t x y).aemeasurable
      hs.aestronglyMeasurable]
    simp_rw [he, mul_pow]
    rw [integral_const_mul, Real.sq_sqrt (sub_nonneg.mpr hst.le), std_increment_square u w huw i]
    ring

public theorem centered_increment_affine (s t : ℝ) (x y : Plane)
    (u w : ℝ) (i : Fin 2) (b : ℝ) :
    ∃ (r : Fin 2 → ℝ) (a : Fin 2 → Plane) (c₀ : ℝ), ∀ X : Path,
      c₀ + ∑ k, ⟪a k, X (r k)⟫_ℝ =
        b * (centeredPath s t x y X w i - centeredPath s t x y X u i) := by
  refine ⟨![s + w * (t - s), s + u * (t - s)],
    ![EuclideanSpace.single i b, EuclideanSpace.single i (-b)], -b * (w - u) * (y i - x i), ?_⟩
  intro X
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    EuclideanSpace.inner_single_left, RCLike.conj_to_real,
    centeredPath, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

end KPZ.SampledPath
