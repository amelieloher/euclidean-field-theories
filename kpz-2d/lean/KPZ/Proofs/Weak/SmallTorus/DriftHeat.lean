module

public import KPZ.Proofs.Sec08.MomentKernels.HeatCell
import KPZ.Proofs.Sec08.MomentKernels.LineGaussian
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import KPZ.Proofs.Sanity
import Mathlib.Analysis.Real.Pi.Bounds
import KPZ.Proofs.Weak.SmallTorus.HeatBounds

/-!
# Heat integrals along a drift

Copy of `lean/KPZ/Proofs/Sec08/MomentKernels/DriftHeat.lean` (original paper)
for tori of side `1 ≤ l` in place of `4 ≤ l`, in the namespace `KPZ.SmallTorus` under the
same names, for paper 1, Lemma A.4 (`l.de.pairs`). The
hypothesis on `l` enters only through `KPZ.SmallTorus.resolvent_shifted_heat_bounds`
(`Proofs/Weak/SmallTorus/HeatBounds.lean`), which has the same conclusion for `1 ≤ l`.

The dyadic interval estimate in Step 5 of the proof of Lemma 8.4. For a fast drift,
integrate the Gaussian in a coordinate carrying a fixed fraction of the speed.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SmallTorus

private def moments_latticePoint (L : ℝ) (m : Fin 2 → ℤ) : Plane :=
  L • WithLp.toLp 2 (fun i => (m i : ℝ))

private theorem moments_latticePoint_injective {L : ℝ} (hL : L ≠ 0) :
    Function.Injective (moments_latticePoint L) := by
  intro m n h
  funext i
  have hi := congrArg (fun x : Plane => x i) h
  change L * (m i : ℝ) = L * (n i : ℝ) at hi
  exact_mod_cast mul_left_cancel₀ hL hi

private theorem moments_heat_coordinates {a : ℝ} (ha : 0 < a) (x : Plane) :
    ENNReal.ofReal (heatKernel (4 * a) x) =
      ENNReal.ofReal (8 * Real.pi * a)⁻¹ *
        moments_lineGaussian a (x 0) * moments_lineGaussian a (x 1) := by
  have hnorm : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have h (u w : ℝ) : -(u + w) / (2 * (4 * a)) = -u / (8 * a) + -w / (8 * a) := by
    field_simp
    ring
  unfold heatKernel moments_lineGaussian
  have hfac : (2 * Real.pi * (4 * a))⁻¹ = (8 * Real.pi * a)⁻¹ := by ring
  rw [hnorm, h, Real.exp_add, hfac, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc]

private theorem moments_heat_factor {l : ℝ≥0∞} (hl : 1 ≤ l) {a : ℝ}
    (ha : 0 < a) (x : Plane) :
    moments_cellHeat l (4 * a) x =
      ENNReal.ofReal (8 * Real.pi * a)⁻¹ *
        moments_linePeriodized a l.toReal (x 0) * moments_linePeriodized a l.toReal (x 1) := by
  by_cases hlt : l = ⊤
  · subst l
    rw [moments_cellHeat_ofReal hl (by positivity), periodize_top]
    simpa only [ENNReal.toReal_top, moments_linePeriodized, ↓reduceIte] using moments_heat_coordinates ha x
  have hL : l.toReal ≠ 0 := (ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt).ne'
  let e : (ℤ × ℤ) ≃ lattice l :=
    (finTwoArrowEquiv ℤ).symm.trans (Equiv.ofInjective _
      (moments_latticePoint_injective hL))
  change (∑' β : lattice l, ENNReal.ofReal (heatKernel (4 * a) (x + β))) = _
  rw [← e.tsum_eq]
  have he (m : ℤ × ℤ) (i : Fin 2) :
      ((e m : lattice l) : Plane) i = l.toReal * ((finTwoArrowEquiv ℤ).symm m i : ℝ) := rfl
  have hcoords (m : ℤ × ℤ) :
      ENNReal.ofReal (heatKernel (4 * a) (x + (e m : Plane))) =
        ENNReal.ofReal (8 * Real.pi * a)⁻¹ *
          moments_lineGaussian a (x 0 + (m.1 : ℝ) * l.toReal) *
          moments_lineGaussian a (x 1 + (m.2 : ℝ) * l.toReal) := by
    rw [moments_heat_coordinates ha]
    simp only [PiLp.add_apply, he, finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [mul_comm l.toReal, mul_comm l.toReal]
  simp_rw [hcoords, moments_linePeriodized, ite_eq_right hL, ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]

private theorem moments_heat_on_dyadic {l : ℝ≥0∞} {a s : ℝ} (ha : 0 < a)
    (has : a ≤ s) (hsa : s ≤ 2 * a) (x : Plane) :
    moments_cellHeat l (2 * s) x ≤ 2 * moments_cellHeat l (4 * a) x := by
  change (∑' β : lattice l, ENNReal.ofReal (heatKernel (2 * s) (x + β))) ≤
    2 * ∑' β : lattice l, ENNReal.ofReal (heatKernel (4 * a) (x + β))
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro β
  let z : Plane := x + β
  have hh : heatKernel (2 * s) z ≤ 2 * heatKernel (4 * a) z := by
    unfold heatKernel
    rw [show 2 * ((2 * Real.pi * (4 * a))⁻¹ * Real.exp (-‖z‖ ^ 2 / (2 * (4 * a)))) =
      (2 * (2 * Real.pi * (4 * a))⁻¹) * Real.exp (-‖z‖ ^ 2 / (2 * (4 * a))) by ring]
    have h₀ : (2 * Real.pi * (2 * s))⁻¹ ≤ 2 * (2 * Real.pi * (4 * a))⁻¹ := by
      have hs := ha.trans_le has
      field_simp
      nlinarith only [has]
    have hs := ha.trans_le has
    have he : Real.exp (-‖z‖ ^ 2 / (2 * (2 * s))) ≤ Real.exp (-‖z‖ ^ 2 / (2 * (4 * a))) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    exact mul_le_mul h₀ he (Real.exp_pos _).le (by positivity)
  have he : ENNReal.ofReal (2 * heatKernel (4 * a) z) = 2 * ENNReal.ofReal (heatKernel (4 * a) z) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  exact (ENNReal.ofReal_le_ofReal hh).trans_eq he

public theorem moments_heat_pointwise_le {l : ℝ≥0∞} (hl : 1 ≤ l) {s : ℝ}
    (hs : 0 < s) (hs₄ : s ≤ 4) (x : Plane) :
    periodize l (heatKernel (2 * s)) x ≤ 7 / s := by
  refine (resolvent_shifted_heat_bounds hl hs x).2.trans ?_
  have hπ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hπs : s ≤ Real.pi * s := le_mul_of_one_le_left hs.le hπ
  have h₁ : 1 / (4 * Real.pi * s) ≤ 1 / s := by
    apply one_div_le_one_div_of_le hs
    rw [mul_assoc]
    exact hπs.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hr := Real.sqrt_pos.2 hs
  have h₂ : 1 / Real.sqrt (Real.pi * s) ≤ 2 / s := calc
    _ ≤ 1 / Real.sqrt s := one_div_le_one_div_of_le hr (Real.sqrt_le_sqrt hπs)
    _ ≤ _ := by
      apply (div_le_div_iff₀ hr hs).mpr
      rw [one_mul]
      have h := Real.sqrt_le_sqrt hs₄
      rw [show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
      exact (Real.sq_sqrt hs.le).symm.trans_le (by rw [pow_two]; exact mul_le_mul_of_nonneg_right h hr.le)
  calc
    _ ≤ 1 / s + 2 / s + 4 / s := add_le_add (add_le_add h₁ h₂)
      ((le_div_iff₀ hs).mpr (by simpa only [one_mul] using hs₄))
    _ = _ := by ring

private theorem moments_linePeriodized_one_le (a L : ℝ) :
    1 ≤ moments_linePeriodized a L 0 := by
  by_cases h : L = 0
  · simp [moments_linePeriodized, moments_lineGaussian, h]
  · have H := ENNReal.le_tsum (f := fun k : ℤ =>
      moments_lineGaussian a (0 + (k : ℝ) * L)) 0
    simpa [moments_linePeriodized, moments_lineGaussian, h] using H

private theorem moments_linePeriodized_bound {l : ℝ≥0∞} (hl : 1 ≤ l) {a : ℝ}
    (ha : 0 < a) (ha₂ : a ≤ 2) (x : ℝ) :
    moments_linePeriodized a l.toReal x ≤ 128 := by
  let z : Plane := EuclideanSpace.single (0 : Fin 2) x
  have hz₀ : z 0 = x := by simp [z]
  have hz₁ : z 1 = 0 := by simp [z]
  have h := (ENNReal.ofReal_le_ofReal (moments_heat_pointwise_le hl
    (by positivity : 0 < 2 * a) (by linarith : 2 * a ≤ 4) z))
  rw [show (2 : ℝ) * (2 * a) = 4 * a by ring, ← moments_cellHeat_ofReal hl (by positivity),
    moments_heat_factor hl ha, hz₀, hz₁] at h
  have hπ : 0 < Real.pi := Real.pi_pos
  let P := ENNReal.ofReal ((8 * Real.pi * a)⁻¹)
  have he : P * ENNReal.ofReal (8 * Real.pi * a) = 1 := by
    change ENNReal.ofReal ((8 * Real.pi * a)⁻¹) * ENNReal.ofReal (8 * Real.pi * a) = _
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  have hW : P * moments_linePeriodized a l.toReal x ≤ ENNReal.ofReal (7 / (2 * a)) :=
    (le_mul_of_one_le_right' (moments_linePeriodized_one_le a l.toReal)).trans h
  have hh := mul_le_mul' hW (show ENNReal.ofReal (8 * Real.pi * a) ≤ _ from le_rfl)
  rw [mul_right_comm P, he, one_mul, ← ENNReal.ofReal_mul (by positivity)] at hh
  refine hh.trans ?_
  rw [show (128 : ℝ≥0∞) = ENNReal.ofReal 128 by norm_num]
  apply ENNReal.ofReal_le_ofReal
  have H : (7 / (2 * a)) * (8 * Real.pi * a) = 28 * Real.pi := by field_simp; ring
  rw [H]
  linarith [Real.pi_lt_four]

private theorem moments_fast_coordinate (α : Plane) :
    ∃ i : Fin 2, ‖α‖ ≤ 2 * |α i| := by
  have hnorm : ‖α‖ ^ 2 = (α 0) ^ 2 + (α 1) ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  by_cases h : |α 0| ≤ |α 1|
  · use 1
    have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, sq_abs] at hh
    by_contra! hbad
    have := pow_lt_pow_left₀ hbad (by positivity) (by norm_num : (2 : ℕ) ≠ 0)
    rw [mul_pow, sq_abs, hnorm] at this
    nlinarith only [hh, this, sq_nonneg (α 1)]
  · use 0
    have hh := pow_le_pow_left₀ (abs_nonneg _) (le_of_not_ge h) 2
    rw [sq_abs, sq_abs] at hh
    by_contra! hbad
    have := pow_lt_pow_left₀ hbad (by positivity) (by norm_num : (2 : ℕ) ≠ 0)
    rw [mul_pow, sq_abs, hnorm] at this
    nlinarith only [hh, this, sq_nonneg (α 0)]

private theorem moments_torusNorm_period {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l ≠ ⊤) (x : Plane) :
    torusNorm l x ≤ 2 * l.toReal := by
  let L := l.toReal
  have hL : 0 < L := ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt
  let m (i : Fin 2) : ℤ := ⌊x i / L⌋
  let z := moments_latticePoint L m
  have hz : z ∈ lattice l := ⟨m, rfl⟩
  have hdist : torusNorm l x ≤ ‖x - z‖ := by
    simpa only [torusNorm, dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := x) hz
  refine hdist.trans ?_
  have hcoord (i : Fin 2) : |(x - z) i| ≤ L := by
    have h₁ := (le_div_iff₀ hL).mp (Int.floor_le (x i / L))
    have h₂ := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (x i / L))
    change |x i - L * (m i : ℝ)| ≤ _
    rw [abs_le]
    exact ⟨by linarith only [h₁, hL], by linarith only [h₂]⟩
  by_contra! hbad
  have H := pow_lt_pow_left₀ hbad (by positivity) (by norm_num : (2 : ℕ) ≠ 0)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs] at H
  nlinarith only [H, pow_le_pow_left₀ (abs_nonneg _) (hcoord 0) 2,
    pow_le_pow_left₀ (abs_nonneg _) (hcoord 1) 2, sq_nonneg L]

private theorem moments_heat_slow_drift {l : ℝ≥0∞} (hl : 1 ≤ l) {a : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (x α : Plane) (hu : 0 < torusNorm l x)
    (hslow : 4 * a * ‖α‖ ≤ torusNorm l x) :
    (∫⁻ s in Ioo a (2 * a), moments_cellHeat l (2 * s) (x + s • α)) ≤
      ENNReal.ofReal (2048 * Real.sqrt a / torusNorm l x) := by
  let u := torusNorm l x
  let p := 14 / a * Real.exp (-(u / 2) ^ 2 / (16 * a))
  have hp (s : ℝ) (hs : s ∈ Ioo a (2 * a)) :
      moments_cellHeat l (2 * s) (x + s • α) ≤ ENNReal.ofReal p := by
    have hs₀ := ha.trans hs.1
    rw [moments_cellHeat_ofReal hl (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hdist : u / 2 ≤ torusNorm l (x + s • α) := by
      have hh := Metric.infDist_le_infDist_add_dist (x := x) (y := x + s • α) (s := lattice l)
      rw [dist_eq_norm, show x - (x + s • α) = -(s • α) by abel,
        norm_neg, norm_smul, Real.norm_of_nonneg hs₀.le] at hh
      change u ≤ torusNorm l (x + s • α) + s * ‖α‖ at hh
      linarith only [hh, hslow, mul_le_mul_of_nonneg_right hs.2.le (norm_nonneg α)]
    have hheat := resolvent_periodize_heat_decay hl hs₀ (x + s • α)
    refine hheat.trans ?_
    have h₁ : periodize l (heatKernel (2 * (2 * s))) (x + s • α) ≤ 7 / a :=
      (moments_heat_pointwise_le hl (by positivity) (by linarith [hs.2]) _).trans
        (div_le_div_of_nonneg_left (by norm_num) ha (by linarith [hs.1]))
    have h₂ : Real.exp (-(torusNorm l (x + s • α)) ^ 2 / (8 * s)) ≤
        Real.exp (-(u / 2) ^ 2 / (16 * a)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [hs.2])).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hdist 2) (by positivity))
    have hpos : 0 ≤ periodize l (heatKernel (2 * (2 * s))) (x + s • α) :=
      tsum_nonneg fun _ => by unfold heatKernel; positivity
    calc
      _ ≤ 2 * Real.exp (-(u / 2) ^ 2 / (16 * a)) * (7 / a) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by norm_num)) h₁ hpos (by positivity)
      _ = p := by dsimp only [p]; ring
  refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono hp)).trans ?_
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by dsimp only [p]; positivity)]
  have he : p * (2 * a - a) = 14 * Real.exp (-(u / 2) ^ 2 / (16 * a)) := by
    dsimp only [p]
    field_simp
    ring
  rw [he]
  apply ENNReal.ofReal_le_ofReal
  let z := u / (8 * Real.sqrt a)
  have hz : 0 < z := by dsimp only [z, u]; positivity
  have hz' : z ≤ Real.exp (z ^ 2) := by
    have h := Real.add_one_le_exp (z ^ 2)
    nlinarith only [h, sq_nonneg (z - 1)]
  have hq : Real.exp (-(u / 2) ^ 2 / (16 * a)) ≤ 8 * Real.sqrt a / u := by
    have heq : -(u / 2) ^ 2 / (16 * a) = -(z ^ 2) := by
      dsimp only [z]
      simp only [div_pow, mul_pow, Real.sq_sqrt ha.le]
      ring
    rw [heq, Real.exp_neg, ← inv_div]
    exact inv_anti₀ hz hz'
  calc
    _ ≤ 14 * (8 * Real.sqrt a / u) := mul_le_mul_of_nonneg_left hq (by norm_num)
    _ ≤ _ := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith only [Real.sqrt_nonneg a]) hu.le

private theorem moments_heat_fast_drift {l : ℝ≥0∞} (hl : 1 ≤ l) {a : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (x α : Plane) (hu : 0 < torusNorm l x)
    (hfast : torusNorm l x < 4 * a * ‖α‖) :
    (∫⁻ s in Ioo a (2 * a), moments_cellHeat l (2 * s) (x + s • α)) ≤
      ENNReal.ofReal (2048 * Real.sqrt a / torusNorm l x) := by
  obtain ⟨i, hi⟩ := moments_fast_coordinate α
  let L := l.toReal
  let b := α i
  let u := torusNorm l x
  have hb : 0 < |b| := by
    have H := hfast.trans_le (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 4 * a))
    have HB : u < 8 * a * |b| := by exact H.trans_eq (by ring)
    by_contra! h
    linarith only [HB, hu, mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 8 * a) h]
  have hib : |b|⁻¹ ≤ 8 * a / u := by
    have H := hfast.trans_le (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 4 * a))
    rw [← one_div, div_le_div_iff₀ hb hu, one_mul]
    linarith only [H]
  have hL : a / L ≤ 2 * a / u := by
    by_cases hlt : l = ⊤
    · simp only [L, hlt, ENNReal.toReal_top, div_zero]
      exact div_nonneg (by positivity) hu.le
    · have hLp : 0 < L := ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt
      apply (div_le_div_iff₀ hLp hu).mpr
      have hh := mul_le_mul_of_nonneg_left (moments_torusNorm_period hl hlt x) ha.le
      linarith only [hh]
  have hFactor (z : Plane) :
      moments_cellHeat l (4 * a) z ≤ ENNReal.ofReal ((8 * Real.pi * a)⁻¹) * 128 *
        moments_linePeriodized a L (z i) := by
    rw [moments_heat_factor hl ha]
    fin_cases i
    · rw [mul_right_comm _ 128]
      exact mul_le_mul' le_rfl (moments_linePeriodized_bound hl ha (by linarith) (z 1))
    · exact mul_le_mul' (mul_le_mul' le_rfl
        (moments_linePeriodized_bound hl ha (by linarith) (z 0))) le_rfl
  have hlhs (s : ℝ) (hs : s ∈ Ioo a (2 * a)) :
      moments_cellHeat l (2 * s) (x + s • α) ≤
        ENNReal.ofReal (32 / a) * moments_linePeriodized a L (x i + b * s) := by
    refine (moments_heat_on_dyadic ha hs.1.le hs.2.le _).trans ?_
    have h := mul_le_mul' (show (2 : ℝ≥0∞) ≤ 2 from le_rfl) (hFactor (x + s • α))
    simp only [← mul_assoc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
    rw [mul_comm (α i) s]
    refine h.trans ?_
    apply mul_le_mul' _ le_rfl
    have he : (2 : ℝ≥0∞) * ENNReal.ofReal (8 * Real.pi * a)⁻¹ * 128 =
        ENNReal.ofReal (32 / (Real.pi * a)) := by
      simpa only [ENNReal.ofReal_ofNat] using (show
        ENNReal.ofReal 2 * ENNReal.ofReal ((8 * Real.pi * a)⁻¹) * ENNReal.ofReal 128 =
          ENNReal.ofReal (32 / (Real.pi * a)) by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        ring)
    rw [he]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by norm_num) ha
      (le_mul_of_one_le_left ha.le (by linarith [Real.pi_gt_three])))
  refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono hlhs)).trans ?_
  have hme : Measurable (fun s : ℝ => moments_linePeriodized a L (x i + b * s)) :=
    (moments_linePeriodized_measurable a L).comp (by fun_prop)
  rw [lintegral_const_mul _ hme]
  refine (mul_le_mul' le_rfl (moments_linePeriodized_drift a ha ENNReal.toReal_nonneg (x i)
    (abs_pos.mp hb))).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hr : Real.sqrt (Real.pi * (8 * a)) ≤ 6 * Real.sqrt a := by
    rw [← mul_assoc, Real.sqrt_mul (by positivity : 0 ≤ Real.pi * 8)]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    have h : Real.pi * 8 ≤ 6 ^ 2 := by linarith [Real.pi_lt_four]
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)] using Real.sqrt_le_sqrt h
  have hnon : 0 ≤ 1 + a * |b| / L := by
    exact add_nonneg zero_le_one (div_nonneg (by positivity) ENNReal.toReal_nonneg)
  calc
    _ ≤ (32 / a) * (|b|⁻¹ * (6 * Real.sqrt a) * (1 + a * |b| / L)) := by gcongr
    _ = (192 * Real.sqrt a / a) * (|b|⁻¹ + a / L) := by
      by_cases hL₀ : L = 0
      · simp only [hL₀, div_zero, add_zero, mul_one]
        ring
      · field_simp [hb.ne', hL₀]
        ring
    _ ≤ (192 * Real.sqrt a / a) * (8 * a / u + 2 * a / u) :=
      mul_le_mul_of_nonneg_left (add_le_add hib hL) (by positivity)
    _ = 1920 * Real.sqrt a / u := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith only [Real.sqrt_nonneg a]) hu.le

public theorem moments_heat_drift_dyadic {l : ℝ≥0∞} (hl : 1 ≤ l) {a : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (x α : Plane) (hu : 0 < torusNorm l x) :
    (∫⁻ s in Ioo a (2 * a), moments_cellHeat l (2 * s) (x + s • α)) ≤
      ENNReal.ofReal (2048 * Real.sqrt a / torusNorm l x) := by
  by_cases h : 4 * a * ‖α‖ ≤ torusNorm l x
  · exact moments_heat_slow_drift hl ha ha₁ x α hu h
  · exact moments_heat_fast_drift hl ha ha₁ x α hu (lt_of_not_ge h)

end KPZ.SmallTorus
