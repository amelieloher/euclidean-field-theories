module

import KPZ.Proofs.Common.CellTests
public import KPZ.Proofs.Sec05.Comparison.Bump
public import KPZ.Proofs.Sec05.Comparison.Tail
import KPZ.Proofs.Sec08.Resolvent.Weight
import KPZ.Proofs.Foundations.Maps.Torus
import KPZ.Proofs.Foundations.FeynmanKac.PiSplit
import KPZ.Proofs.Foundations.Weight.Lattice
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import KPZ.Proofs.Sec09a.LocalTest.TorusPacking
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smooth product tests for the comparison supremum

A product of periodic bumps localizes each position separately. The star
norm controls the variation of a test across the support of this product.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace KPZ.Comparison

/-- Product of bumps centered at the given positions. -/
@[expose] public noncomputable def bumpProduct (l : ℝ≥0∞) (r : ℝ) {k : ℕ}
    (Y X : Fin k → Plane) : ℝ :=
  ∏ i, localBump l r (X i - Y i)

public theorem bumpProduct_contDiff {l : ℝ≥0∞} (hl : 0 < l) {r : ℝ} (hr : 0 < r)
    {k : ℕ} (Y : Fin k → Plane) : ContDiff ℝ 1 (bumpProduct l r Y) := by
  apply contDiff_prod
  intro i _
  exact ((localBump_smooth hl hr).of_le (by norm_num)).comp
    ((contDiff_apply ℝ Plane i).sub contDiff_const)

public theorem bumpProduct_joint_measurable {l : ℝ≥0∞} (hl : 0 < l) {r : ℝ} (hr : 0 < r)
    (k : ℕ) : Measurable (fun p : (Fin k → Plane) × (Fin k → Plane) => bumpProduct l r p.1 p.2) := by
  apply Finset.measurable_prod
  intro i _
  exact (localBump_smooth hl hr).continuous.measurable.comp
    (((measurable_pi_apply i).comp measurable_snd).sub ((measurable_pi_apply i).comp measurable_fst))

public theorem bumpProduct_periodic (l : ℝ≥0∞) (r : ℝ) {k : ℕ} (Y : Fin k → Plane) :
    IsPeriodicTest l (bumpProduct l r Y) := by
  intro β hβ X
  unfold bumpProduct
  apply Finset.prod_congr rfl
  intro i _
  simpa only [Pi.add_apply, add_sub_right_comm] using localBump_periodic l r (X i - Y i) (hβ i)

public theorem bumpProduct_range {l : ℝ≥0∞} {r : ℝ}
    (hr : 0 < r) (hrl : 2 * r < l.toReal) {k : ℕ} (Y X : Fin k → Plane) :
    0 ≤ bumpProduct l r Y X ∧ bumpProduct l r Y X ≤ 1 :=
  ⟨Finset.prod_nonneg fun _ _ => (localBump_range hr hrl _).1,
    Finset.prod_le_one₀ (fun _ _ => (localBump_range hr hrl _).1)
      (fun _ _ => (localBump_range hr hrl _).2)⟩

private theorem torusNorm_sub_le (l : ℝ≥0∞) (x y : Plane) :
    torusNorm l x ≤ torusNorm l y + ‖x - y‖ := by
  have H := (lipschitz_infDist_pt (lattice l)).dist_le_mul x y
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at H
  exact sub_le_iff_le_add.mp ((le_abs_self _).trans H) |>.trans_eq (add_comm _ _)

public theorem bumpProduct_near {l : ℝ≥0∞} {r : ℝ} (hr : 0 < r) {k : ℕ}
    {X Y : Fin k → Plane} (h : bumpProduct l r Y X ≠ 0) :
    ∃ β : Fin k → Plane, (∀ i, β i ∈ lattice l) ∧ ‖X - (Y + β)‖ ≤ r := by
  have hnon (i : Fin k) : localBump l r (X i - Y i) ≠ 0 := by
    intro hi
    apply h
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  choose β hβ hdist using fun i => localBump_lift hr (hnon i)
  refine ⟨β, hβ, (pi_norm_le_iff_of_nonneg hr.le).2 fun i => ?_⟩
  change ‖X i - (Y i + β i)‖ ≤ r
  rw [← sub_sub]
  exact (hdist i).le

public theorem bumpProduct_support {l : ℝ≥0∞} {r R : ℝ} (hr : 0 < r) {k : ℕ}
    {X Y : Fin k → Plane} (h : bumpProduct l r Y X ≠ 0) (hY : Y ∈ torusBox l k R) :
    X ∈ torusBox l k (R + r) := by
  intro i
  have hnon : localBump l r (X i - Y i) ≠ 0 := by
    intro hi
    exact h (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  obtain ⟨β,hβ,hβ'⟩ := localBump_lift hr hnon
  have hnear : torusNorm l (X i - Y i) ≤ r :=
    (infDist_le_dist_of_mem hβ).trans (by simpa only [dist_eq_norm] using hβ'.le)
  calc
    _ = torusNorm l ((X i - Y i) + Y i) := by rw [sub_add_cancel]
    _ ≤ _ := (LocalTest.local_torusNorm_add_le l _ _).trans (by
      linarith only [hnear, hY i])

private theorem coordinate_derivative {l : ℝ≥0∞} {r B : ℝ} {k : ℕ}
    (hl : 0 < l) (hr : 0 < r) (hB : 0 ≤ B)
    (hb : ∀ z, ‖fderiv ℝ (localBump l r) z‖ ≤ B / r)
    (X Y : Fin k → Plane) (i : Fin k) :
    ‖fderiv ℝ (fun Z : Fin k → Plane => localBump l r (Z i - Y i)) X‖ ≤ B / r := by
  let L : (Fin k → Plane) →L[ℝ] Plane := ContinuousLinearMap.proj i
  have hL := L.hasFDerivAt.sub_const (Y i) (x := X)
  have he := ((localBump_smooth hl hr).differentiable (by norm_num) (X i - Y i)).hasFDerivAt.comp X hL
  have hder := he.fderiv
  simp only [Function.comp_def, L, ContinuousLinearMap.proj_apply] at hder
  rw [hder]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hp : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Z => by
    simpa only [L, ContinuousLinearMap.proj_apply, one_mul] using norm_le_pi_norm Z i
  exact (mul_le_mul (hb _) hp (norm_nonneg _) (div_nonneg hB hr.le)).trans_eq (mul_one _)

/-- Uniform derivative bound for the localized product tests. -/
public theorem bumpProduct_derivative (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l : ℝ≥0∞} {r : ℝ}, 0 < r → 4 * r < l.toReal →
      ∀ X Y : Fin k → Plane, ‖fderiv ℝ (bumpProduct l r Y) X‖ ≤ C / r := by
  obtain ⟨B,hB,h⟩ := localBump_derivativeBound
  refine ⟨k * B, by positivity, ?_⟩
  intro l r hr hrl X Y
  have hl : 0 < l := ENNReal.toReal_pos_iff.mp
    ((mul_pos (by norm_num) hr).trans hrl) |>.1
  have hrl' : 2 * r < l.toReal := by linarith
  let g (i : Fin k) (Z : Fin k → Plane) := localBump l r (Z i - Y i)
  have hd (i : Fin k) : DifferentiableAt ℝ (g i) X := by
    apply ((localBump_smooth hl hr).differentiable (by norm_num)).differentiableAt.comp
    fun_prop
  change ‖fderiv ℝ (fun Z => ∏ i, g i Z) X‖ ≤ _
  rw [fderiv_finsetProd (u := Finset.univ) (g := g) (fun i _ => hd i)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin k, B / r := by
      apply Finset.sum_le_sum
      intro i _
      have h₀ : 0 ≤ ∏ j ∈ Finset.univ.erase i, g j X :=
        Finset.prod_nonneg fun _ _ => (localBump_range hr hrl' _).1
      have h₁ : ∏ j ∈ Finset.univ.erase i, g j X ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => (localBump_range hr hrl' _).1)
          (fun _ _ => (localBump_range hr hrl' _).2)
      rw [norm_smul, Real.norm_of_nonneg h₀]
      exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans
        (coordinate_derivative hl hr hB (h hr hrl) X Y i)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_assoc]

private theorem derivative_le_sum {k : ℕ} (L : (Fin k → Plane) →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ i, ‖L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin k => Plane) i)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro X
  have he : (∑ i, ContinuousLinearMap.single ℝ (fun _ : Fin k => Plane) i (X i)) = X := by
    classical
    ext j
    simp [ContinuousLinearMap.single, Finset.sum_apply, Pi.single_apply]
  conv_lhs => arg 1; arg 2; rw [← he]
  rw [map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  let Li := L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin k => Plane) i)
  exact (Li.le_opNorm (X i)).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm X i) (norm_nonneg _))

private theorem star_derivative_le {l : ℝ≥0∞} {k : ℕ} {f : (Fin k → Plane) → ℝ}
    (hf : f ∈ starTests l k) (X : Fin k → Plane) :
    ‖fderiv ℝ f X‖ ≤ k * (1 + ∑ i, torusNorm l (X i)) := by
  let L := fderiv ℝ f X
  let s := Real.sqrt (∑ i, ‖L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin k => Plane) i)‖ ^ 2)
  let t := 1 + ∑ i, torusNorm l (X i)
  have ht : 0 < t := by
    dsimp [t]
    exact zero_lt_one.trans_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => infDist_nonneg))
  have hs : ENNReal.ofReal s / ENNReal.ofReal t ≤ 1 := by
    exact (le_iSup (fun X => ENNReal.ofReal (Real.sqrt (∑ i,
      ‖(fderiv ℝ f X).comp (ContinuousLinearMap.single ℝ (fun _ : Fin k => Plane) i)‖ ^ 2)) /
        ENNReal.ofReal (1 + ∑ i, torusNorm l (X i))) X).trans
      ((le_add_of_nonneg_left bot_le).trans hf.2.2)
  have hst : s ≤ t := (ENNReal.ofReal_le_ofReal_iff ht.le).mp (by
    have H := (ENNReal.div_le_iff (ENNReal.ofReal_ne_zero_iff.mpr ht)
      (ENNReal.ofReal_ne_top : ENNReal.ofReal t ≠ ⊤)).mp hs
    simpa only [one_mul] using H)
  calc
    _ ≤ ∑ i, ‖L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin k => Plane) i)‖ :=
      derivative_le_sum L
    _ ≤ ∑ _ : Fin k, t := by
      apply Finset.sum_le_sum
      intro i _
      let z (j : Fin k) := ‖L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin k => Plane) j)‖
      have hz : z i ^ 2 ≤ ∑ j, z j ^ 2 :=
        Finset.single_le_sum (f := fun j => z j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact ((Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _) ).2 hz).trans hst
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, t]

/-- On the support of the averaging bump, values of a star test differ by at
most the width times the local derivative bound. -/
public theorem bumpProduct_oscillation {l : ℝ≥0∞} {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    {k : ℕ} {f : (Fin k → Plane) → ℝ} (hf : f ∈ starTests l k)
    {X Y : Fin k → Plane} (h : bumpProduct l r Y X ≠ 0) (hX : X ∈ torusBox l k R) :
    |f Y - f X| ≤ k * (1 + k * (R + r)) * r := by
  obtain ⟨β,hβ,hnear⟩ := bumpProduct_near hr h
  have hd : Y + β ∈ closedBall X r := by
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact hnear
  have hder (Z : Fin k → Plane) (hZ : Z ∈ closedBall X r) :
      ‖fderiv ℝ f Z‖ ≤ k * (1 + k * (R + r)) := by
    have hZ' := (pi_norm_le_iff_of_nonneg hr.le).mp (show ‖Z - X‖ ≤ r from
      by simpa only [mem_closedBall, dist_eq_norm] using hZ)
    refine (star_derivative_le hf Z).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right ?_ _) (Nat.cast_nonneg _))
    calc
      _ ≤ ∑ _ : Fin k, (R + r) := Finset.sum_le_sum fun i _ =>
        (torusNorm_sub_le l (Z i) (X i)).trans (add_le_add (hX i) (hZ' i))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have he := (convex_closedBall X r).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.1.differentiable one_ne_zero z) hder (mem_closedBall_self hr.le) hd
  rw [hf.2.1 β hβ Y, Real.norm_eq_abs, norm_sub_rev] at he
  exact he.trans (mul_le_mul_of_nonneg_left hnear (by positivity))

/-- The measure on bump centers, cut off in the centered cell coordinatewise. -/
@[expose] public noncomputable def centerMeasure (l : ℝ≥0∞) (k : ℕ) (R : ℝ) :
    Measure (Fin k → Plane) :=
  Measure.pi fun _ => volume.restrict (cell l ∩ closedBall 0 R)

public noncomputable instance centerMeasure_finite (l : ℝ≥0∞) (k : ℕ) (R : ℝ) :
    IsFiniteMeasure (centerMeasure l k R) := by
  let _ : IsFiniteMeasure (volume.restrict (cell l ∩ closedBall (0 : Plane) R)) :=
    ⟨(by rw [Measure.restrict_apply_univ]; exact
      (measure_mono inter_subset_right).trans_lt (isCompact_closedBall _ _).measure_lt_top)⟩
  unfold centerMeasure
  infer_instance

public theorem centerMeasure_ae (l : ℝ≥0∞) (k : ℕ) (R : ℝ) :
    ∀ᵐ Y ∂centerMeasure l k R, Y ∈ torusBox l k R := by
  have hm : MeasurableSet (cell l ∩ closedBall (0 : Plane) R) :=
    (Maps.measurableSet_cell l).inter isClosed_closedBall.measurableSet
  have h (i : Fin k) : ∀ᵐ Y ∂centerMeasure l k R, Y i ∈ cell l ∩ closedBall (0 : Plane) R :=
    (Measure.quasiMeasurePreserving_eval _ i).ae (ae_restrict_mem hm)
  filter_upwards [ae_all_iff.2 h] with Y hY i
  have hnorm : torusNorm l (Y i) ≤ ‖Y i‖ := by
    change infDist (Y i) (lattice l) ≤ _
    exact (infDist_le_dist_of_mem (WeightAux.zero_mem_lattice l)).trans_eq (dist_zero_right _)
  exact hnorm.trans (mem_closedBall_zero_iff.1 (hY i).2)

public theorem centerMeasure_mass {l : ℝ≥0∞} {k : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    centerMeasure l k R univ ≤
      (ENNReal.ofReal (R ^ 2) * volume (ball (0 : Plane) 1)) ^ k := by
  rw [centerMeasure, Measure.pi_univ]
  simp only [Measure.restrict_apply_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  apply pow_le_pow_left'
  refine (measure_mono inter_subset_right).trans_eq ?_
  rw [Measure.addHaar_closedBall volume _ hR]
  congr 2
  simp [Plane]

/-- The full mass of the product averaging kernel. -/
@[expose] public noncomputable def productBumpMass (k : ℕ) (r : ℝ) : ℝ :=
  (r ^ 2 * bumpMass) ^ k

public theorem productBumpMass_pos (k : ℕ) {r : ℝ} (hr : 0 < r) :
    0 < productBumpMass k r := by
  dsimp [productBumpMass]
  positivity [bumpMass_pos]

private theorem coordinate_mass {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {r R : ℝ} (hr : 0 < r) (x : Plane) :
    let M := (volume : Measure Plane).restrict (cell l ∩ closedBall 0 (R + r))
    let J := ∫⁻ y, ENNReal.ofReal (localBump l r (x - y)) ∂M
    J ≤ ENNReal.ofReal (r ^ 2 * bumpMass) ∧
      (torusNorm l x ≤ R → J = ENNReal.ofReal (r ^ 2 * bumpMass)) := by
  intro M J
  have hb := localBump_lintegral hl hlt hr x
  have hμ : M ≤ volume.restrict (cell l) := Measure.restrict_mono inter_subset_left le_rfl
  refine ⟨(lintegral_mono' hμ le_rfl).trans_eq hb, fun hx => ?_⟩
  let f (y : Plane) := ENNReal.ofReal (localBump l r (x - y))
  have hK : MeasurableSet (closedBall (0 : Plane) (R + r)) := isClosed_closedBall.measurableSet
  change (∫⁻ y, f y ∂M) = _
  rw [← hb]
  have hM : M = (volume.restrict (cell l)).restrict (closedBall 0 (R + r)) := by
    change volume.restrict (cell l ∩ closedBall 0 (R + r)) = _
    rw [Measure.restrict_restrict hK, inter_comm]
  rw [hM, ← lintegral_indicator hK]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (Maps.measurableSet_cell l)] with y hy
  by_cases h : y ∈ closedBall (0 : Plane) (R + r)
  · exact indicator_of_mem h _
  · rw [indicator_of_notMem h]
    by_contra! hne
    obtain ⟨β,hβ,hβ'⟩ := localBump_lift (l := l) (x := x - y) hr (fun hz => hne (by rw [hz, ENNReal.ofReal_zero]))
    have hdist : torusNorm l (x - y) ≤ r :=
      (infDist_le_dist_of_mem hβ).trans (by simpa only [dist_eq_norm] using hβ'.le)
    have hy' : torusNorm l y ≤ R + r := by
      have H := LocalTest.local_torusNorm_add_le l (-(x - y)) x
      rw [show -(x - y) + x = y by abel, resolvent_torusNorm_neg] at H
      linarith only [H, hdist, hx]
    exact h (mem_closedBall_zero_iff.mpr
      ((KPZ.torusNorm_eq_norm_on_cell hl hlt hy).symm.trans_le hy'))

public theorem bumpProduct_mass {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {r R : ℝ} (hr : 0 < r) (hrl : 2 * r < l.toReal) {k : ℕ} (X : Fin k → Plane) :
    let J := ∫⁻ Y, ENNReal.ofReal (bumpProduct l r Y X) ∂centerMeasure l k (R + r)
    J ≤ ENNReal.ofReal (productBumpMass k r) ∧
      (X ∈ torusBox l k R → J = ENNReal.ofReal (productBumpMass k r)) := by
  intro J
  let ρ := (volume : Measure Plane).restrict (cell l ∩ closedBall 0 (R + r))
  let f (i : Fin k) (y : Plane) := ENNReal.ofReal (localBump l r (X i - y))
  have hm i : Measurable (f i) := ((localBump_smooth hl hr).continuous.measurable.comp
    (measurable_const.sub measurable_id)).ennreal_ofReal
  have hJ : J = ∏ i, ∫⁻ y, f i y ∂ρ := by
    change (∫⁻ Y, ENNReal.ofReal (bumpProduct l r Y X) ∂Measure.pi fun _ => ρ) = _
    simp only [bumpProduct, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (localBump_range hr hrl _).1)]
    exact Foundations.FeynmanKac.lintegral_fin_prod f hm
  have hc : ENNReal.ofReal (productBumpMass k r) =
      ∏ _ : Fin k, ENNReal.ofReal (r ^ 2 * bumpMass) := by
    simp only [productBumpMass, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow (show 0 ≤ r ^ 2 * bumpMass from mul_nonneg (sq_nonneg _) bumpMass_pos.le) k]
  rw [hJ, hc]
  refine ⟨Finset.prod_le_prod (fun i _ => (coordinate_mass hl hlt hr (X i)).1), fun hX => ?_⟩
  exact Finset.prod_congr rfl fun i _ => (coordinate_mass hl hlt hr (X i)).2 (hX i)

end KPZ.Comparison
