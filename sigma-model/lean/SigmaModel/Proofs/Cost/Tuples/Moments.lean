module

public import SigmaModel.Statements.Cost.Higher
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Moment estimates for `CostHigherSpatialRecurrence` (L4776–L4783). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostTuples

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem integrable_of_unit_bound {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable 1 <|
    .of_forall fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (hb x).1] using (hb x).2

theorem integral_pow_le_of_norm_le {s : ℕ} (hs : 0 < s) {f : Ω → ℝ}
    (hf : Measurable f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {A : ℝ} (hA : 0 ≤ A) (hn : eLpNorm f (s : ℝ≥0∞) μ ≤ ENNReal.ofReal A) :
    (∫ x, f x ^ s ∂μ) ≤ A ^ s := by
  have hm : MemLp f (s : ℝ≥0∞) μ :=
    MemLp.of_bound hf.aestronglyMeasurable 1 <|
      .of_forall fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (hb x).1] using (hb x).2
  have he := hm.eLpNorm_eq_integral_rpow_norm (by simpa using hs.ne') (by simp)
  simp only [ENNReal.toReal_natCast, Real.norm_eq_abs, abs_of_nonneg (hb _).1,
    Real.rpow_natCast] at he
  rw [he] at hn
  have hnon : 0 ≤ ∫ x, f x ^ s ∂μ := integral_nonneg fun x => pow_nonneg (hb x).1 _
  have hroot : (∫ x, f x ^ s ∂μ) ^ (s : ℝ)⁻¹ ≤ A := (ENNReal.ofReal_le_ofReal_iff hA).1 hn
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hnon _) hroot s
  rw [← Real.rpow_natCast _ s, ← Real.rpow_mul hnon,
    inv_mul_cancel₀ (by exact_mod_cast hs.ne' : (s : ℝ) ≠ 0), Real.rpow_one] at hpow
  exact hpow

variable {ι : Type*} [Fintype ι]

omit [MeasurableSpace Ω] in
theorem prod_unit_bound (f : ι → Ω → ℝ) (hb : ∀ i x, 0 ≤ f i x ∧ f i x ≤ 1) (x : Ω) :
    0 ≤ ∏ i, f i x ∧ ∏ i, f i x ≤ 1 :=
  ⟨Finset.prod_nonneg fun i _ => (hb i x).1,
    Finset.prod_le_one₀ (fun i _ => (hb i x).1) (fun i _ => (hb i x).2)⟩

theorem integral_product_le {s : ℕ} (hs : 0 < s) (f : Fin s → Ω → ℝ)
    (hf : ∀ i, Measurable (f i)) (hb : ∀ i x, 0 ≤ f i x ∧ f i x ≤ 1)
    {A : ℝ} (hA : 0 ≤ A)
    (hn : ∀ i, eLpNorm (f i) (s : ℝ≥0∞) μ ≤ ENNReal.ofReal A) :
    (∫ x, ∏ i, f i x ∂μ) ≤ A ^ s := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hw : ∑ _i : Fin s, (s : ℝ)⁻¹ = 1 := by simp [hsR.ne']
  have hp (i : Fin s) : Integrable (fun x => f i x ^ s) μ :=
    integrable_of_unit_bound ((hf i).pow_const s) fun x =>
      ⟨pow_nonneg (hb i x).1 _, pow_le_one₀ (hb i x).1 (hb i x).2⟩
  have hle (x : Ω) : (∏ i, f i x) ≤ ∑ i, (s : ℝ)⁻¹ * f i x ^ s := by
    have h := Real.geom_mean_le_arith_mean_weighted Finset.univ _
      (fun i : Fin s => f i x ^ s) (fun _ _ => inv_nonneg.mpr hsR.le) hw
      (fun i _ => pow_nonneg (hb i x).1 _)
    convert h using 3 with i hi
    rw [← Real.rpow_natCast _ s, ← Real.rpow_mul (hb i x).1,
      mul_inv_cancel₀ hsR.ne', Real.rpow_one]
  have hint : Integrable (fun x => ∏ i, f i x) μ :=
    integrable_of_unit_bound (Finset.measurable_prod _ fun i _ => hf i) (prod_unit_bound f hb)
  calc
    _ ≤ ∫ x, ∑ i, (s : ℝ)⁻¹ * f i x ^ s ∂μ :=
      integral_mono hint (integrable_finsetSum _ fun i _ => (hp i).const_mul _) hle
    _ ≤ _ := by
      rw [integral_finsetSum _ fun i _ => (hp i).const_mul _]
      simp_rw [integral_const_mul]
      calc
        _ ≤ ∑ _i : Fin s, (s : ℝ)⁻¹ * A ^ s := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (integral_pow_le_of_norm_le hs (hf i) (hb i) hA (hn i))
            (inv_nonneg.mpr hsR.le)
        _ = _ := by rw [← Finset.sum_mul, hw, one_mul]

theorem conditional_power_le {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} [IsProbabilityMeasure ν] {s : ℕ} {a : ℝ} (ha : 0 ≤ a)
    {f : Ω' → ℝ} (hf : Measurable f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (h : a ≤ ∫ x, f x ∂ν) : a ^ s ≤ ∫ x, f x ^ s ∂ν := by
  refine (pow_le_pow_left₀ ha h _).trans ?_
  exact (convexOn_pow s).map_integral_le (continuous_id.pow s).continuousOn isClosed_Ici
    (.of_forall fun x => (hb x).1) (integrable_of_unit_bound hf hb)
    (integrable_of_unit_bound (hf.pow_const s) fun x =>
      ⟨pow_nonneg (hb x).1 _, pow_le_one₀ (hb x).1 (hb x).2⟩)

theorem average_power_le {B : Type*} [Fintype B] (hB : 0 < Fintype.card B)
    (s : ℕ) (f : B → Ω → ℝ) (hf : ∀ i, Measurable (f i))
    (hb : ∀ i x, 0 ≤ f i x ∧ f i x ≤ 1)
    (close : (Fin s → B) → Prop) [DecidablePred close]
    (A D : ℝ) (hD : 0 ≤ D)
    (hclose : ∀ Z, close Z → (∫ x, ∏ i, f (Z i) x ∂μ) ≤ A ^ s)
    (hfar : ∀ Z, ¬close Z → (∫ x, ∏ i, f (Z i) x ∂μ) ≤ D ^ s) :
    let c := (Fintype.card B : ℝ)
    (∫ x, (c⁻¹ * ∑ i, f i x) ^ s ∂μ) ≤
      ((Finset.univ.filter close).card : ℝ) / c ^ s * A ^ s + D ^ s := by
  classical
  dsimp only
  let c : ℝ := Fintype.card B
  have hc : 0 < c := Nat.cast_pos.mpr hB
  have hprod (Z : Fin s → B) : Integrable (fun x => ∏ i, f (Z i) x) μ :=
    integrable_of_unit_bound (Finset.measurable_prod _ fun i _ => hf (Z i))
      (prod_unit_bound (fun i => f (Z i)) fun i => hb (Z i))
  have hpow (x : Ω) : (∑ i, f i x) ^ s = ∑ Z : Fin s → B, ∏ i, f (Z i) x := by
    simpa using (Finset.prod_univ_sum (fun _ : Fin s => (Finset.univ : Finset B))
      (fun _ i => f i x))
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin s → B)) close (fun Z => ∫ x, ∏ i, f (Z i) x ∂μ)
  have hsum :
      (∑ Z : Fin s → B, ∫ x, ∏ i, f (Z i) x ∂μ) ≤
        ((Finset.univ.filter close).card : ℝ) * A ^ s + c ^ s * D ^ s := by
    rw [← hsplit]
    refine add_le_add ?_ ?_
    · simpa using Finset.sum_le_sum (s := Finset.univ.filter close)
        (g := fun _ => A ^ s) fun Z hZ => hclose _ (Finset.mem_filter.mp hZ).2
    · have h := Finset.sum_le_sum (s := Finset.univ.filter (fun Z => ¬close Z))
        (g := fun _ => D ^ s) fun Z hZ => hfar _ (Finset.mem_filter.mp hZ).2
      refine h.trans ?_
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hcard := Finset.card_le_univ (Finset.univ.filter (fun Z => ¬close Z))
      gcongr
      dsimp [c]
      exact_mod_cast (by simpa [Fintype.card_fun] using hcard :
        (Finset.univ.filter (fun Z => ¬close Z)).card ≤ Fintype.card B ^ s)
  simp_rw [mul_pow, hpow]
  change (∫ x, c⁻¹ ^ s * ∑ Z : Fin s → B, ∏ i, f (Z i) x ∂μ) ≤ _
  rw [integral_const_mul, integral_finsetSum Finset.univ fun Z _ => hprod Z]
  calc
    _ ≤ c⁻¹ ^ s * (((Finset.univ.filter close).card : ℝ) * A ^ s + c ^ s * D ^ s) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by
      change _ = ((Finset.univ.filter close).card : ℝ) / c ^ s * A ^ s + D ^ s
      rw [inv_pow, mul_add, ← mul_assoc (c ^ s)⁻¹ (c ^ s) (D ^ s),
        inv_mul_cancel₀ (pow_ne_zero _ hc.ne'), one_mul, div_eq_mul_inv]
      ring

end SigmaModel.CostTuples
