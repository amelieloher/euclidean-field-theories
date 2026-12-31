module

public import Phi44.Proofs.S1011.Block.QuadratureKernel
import Phi44.Proofs.S1011.Block.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # The lattice and continuum quartic block integrals

Line 3719 compares the rescaled Green function and the continuum kernel
on the cells. The resulting uniform difference is multiplied by three
decaying factors when their fourth powers are compared.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal Pointwise

namespace Phi44.Proofs.BlockCells

private abbrev Point := Fin 4 → ℝ

private def psi (u : Point) : ℝ := ∫ y in unitCube, continuumKernel (u - y)

private def stepKernel (s : ℝ) (u y : Point) : ℝ :=
  s ^ 2 * smoothedGreen (blockCellSite s u - blockCellSite s y)

private def stepAverage (s : ℝ) (u : Point) : ℝ := ∫ y in unitCube, stepKernel s u y

private theorem dim_point : Module.finrank ℝ Point = 4 := by simp [Point]

private theorem measurable_cube : MeasurableSet unitCube := measurableSet_Icc

private theorem measure_cube : volume unitCube = 1 := by rw [unitCube, Real.volume_Icc_pi]; norm_num

private theorem mem_cube_norm {y : Point} (hy : y ∈ unitCube) : ‖y‖ ≤ 1 / 2 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  exact fun i => abs_le.mpr ⟨hy.1 i, hy.2 i⟩

private def invPower (k : ℕ) (u : Point) : ℝ := (‖u‖ ^ k)⁻¹

private theorem invPower_nonneg (k : ℕ) (u : Point) : 0 ≤ invPower k u := by
  unfold invPower
  positivity

private theorem invPower_integrable_ball {k : ℕ} (hk : k < 4) (r : ℝ) :
    IntegrableOn (invPower k) (ball (0 : Point) r) := by
  refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1) (α := (k : ℝ))
    (by rw [dim_point]; norm_num) (by rw [dim_point]; exact_mod_cast hk) ?_
    (by unfold invPower; fun_prop)
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (invPower_nonneg _ _), invPower, one_mul, Real.rpow_neg (norm_nonneg _),
    Real.rpow_natCast]

private theorem invPower_translated_ball {k : ℕ} (hk : k < 4) (u : Point) (r : ℝ) :
    IntegrableOn (fun y => invPower k (u - y)) (ball u r) ∧
      (∫ y in ball u r, invPower k (u - y)) = ∫ y in ball (0 : Point) r, invPower k y := by
  have hp : MeasurePreserving (fun y : Point => y - u) volume volume :=
    measurePreserving_add_right volume (-u)
  have he := (MeasurableEquiv.subRight u).measurableEmbedding
  have hpre : (fun y : Point => y - u) ⁻¹' ball 0 r = ball u r := by
    ext y
    simp only [mem_preimage, mem_ball, dist_eq_norm, sub_zero]
  have hi := (hp.integrableOn_comp_preimage he).mpr (invPower_integrable_ball hk r)
  have hI := (hp.restrict_preimage_emb he (ball (0 : Point) r)).integral_comp he (invPower k)
  rw [hpre] at hi hI
  have hswap (y : Point) : invPower k (y - u) = invPower k (u - y) := by
    rw [invPower, norm_sub_rev]
    rfl
  change IntegrableOn (fun y => invPower k (y - u)) (ball u r) at hi
  simpa only [hswap] using And.intro hi hI

private theorem invSquare_ball_scaling {r : ℝ} (hr : 0 < r) :
    (∫ y in ball (0 : Point) r, invPower 2 y) =
      r ^ 2 * ∫ y in ball (0 : Point) 1, invPower 2 y := by
  have h := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure Point))
    (invPower 2) (ball (0 : Point) 1) hr
  rw [smul_unitBall_of_pos hr, dim_point, smul_eq_mul] at h
  have he (y : Point) : invPower 2 (r • y) = (r ^ 2)⁻¹ * invPower 2 y := by
    rw [invPower, norm_smul, Real.norm_of_nonneg hr.le, mul_pow, mul_inv, invPower]
  simp_rw [he] at h
  rw [integral_const_mul] at h
  apply mul_left_cancel₀ (show (r ^ 4)⁻¹ ≠ 0 by positivity)
  rw [← h]
  field_simp

private theorem volume_ball_real {r : ℝ} (hr : 0 < r) (u : Point) :
    volume.real (ball u r) = (2 * r) ^ 4 := by
  have he : ball u r = univ.pi (fun i => Ioo (u i - r) (u i + r)) := by
    ext y
    rw [mem_ball, dist_eq_norm, pi_norm_lt_iff hr, mem_univ_pi]
    refine forall_congr' fun i => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt]
    constructor <;> rintro ⟨hl, hh⟩ <;> constructor <;> linarith only [hl, hh]
  rw [he, measureReal_def, Real.volume_pi_Ioo]
  have hwidth (i : Fin 4) : u i + r - (u i - r) = 2 * r := by ring
  simp only [hwidth, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity), ENNReal.toReal_ofReal (by positivity)]

private theorem invCube_uniform :
    ∃ B ≥ (0 : ℝ), ∀ u : Point, IntegrableOn (fun y => invPower 3 (u - y)) unitCube ∧
      (∫ y in unitCube, invPower 3 (u - y)) ≤ B := by
  let B := ∫ y in ball (0 : Point) 2, invPower 3 y
  have hB : 0 ≤ B := integral_nonneg (invPower_nonneg 3)
  refine ⟨B + 8, by linarith only [hB], fun u => ?_⟩
  have hsubset (r : ℝ) (hr : ‖u‖ + 1 ≤ r) : unitCube ⊆ ball u r := by
    intro y hy
    rw [mem_ball, dist_eq_norm]
    linarith only [norm_sub_le y u, mem_cube_norm hy, hr]
  have hI := (invPower_translated_ball (k := 3) (by decide) u (‖u‖ + 1)).1.mono_set
    (hsubset _ le_rfl)
  refine ⟨hI, ?_⟩
  by_cases hu : ‖u‖ ≤ 1
  · have hb := invPower_translated_ball (k := 3) (by decide) u 2
    have hc := (setIntegral_mono_set hb.1 (Filter.Eventually.of_forall fun _ => invPower_nonneg _ _)
      (Filter.Eventually.of_forall (hsubset 2 (by linarith only [hu])))).trans_eq hb.2
    exact hc.trans (le_add_of_nonneg_right (by norm_num))
  · have hb (y : Point) (hy : y ∈ unitCube) : invPower 3 (u - y) ≤ 8 := by
      have hh := norm_add_le (u - y) y
      rw [sub_add_cancel] at hh
      have hv : (1 / 2 : ℝ) ≤ ‖u - y‖ := by linarith only [hh, lt_of_not_ge hu, mem_cube_norm hy]
      rw [invPower, ← show ((1 / 2 : ℝ) ^ 3)⁻¹ = 8 by norm_num]
      exact inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hv 3)
    refine (setIntegral_mono_on hI (integrableOn_const ?_) measurable_cube hb).trans ?_
    · rw [measure_cube]; exact ENNReal.one_lt_top.ne
    · rw [setIntegral_const, measureReal_def, measure_cube, ENNReal.toReal_one, one_smul]
      exact le_add_of_nonneg_left hB

private theorem measurable_stepKernel (s : ℝ) (u : Point) : Measurable (stepKernel s u) := by
  have h : Measurable smoothedGreen := measurable_of_countable _
  exact (h.comp (measurable_const.sub (measurable_blockCellSite s))).const_mul _

private theorem stepKernel_integrable (h : LatticeGreen.asymptotics.Stmt) (s : ℝ) (u : Point) :
    IntegrableOn (stepKernel s u) unitCube := by
  obtain ⟨C, hC, hbound, _⟩ := smoothedGreen_bound h
  have hc : IntegrableOn (fun _ : Point => s ^ 2 * C) unitCube :=
    integrableOn_const (by rw [measure_cube]; exact ENNReal.one_lt_top.ne)
  refine hc.mono' (measurable_stepKernel s u).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun y => ?_
  rw [stepKernel, norm_mul,
    Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hbound _) (sq_nonneg _)

private theorem stepAverage_eq_difference (h : LatticeGreen.asymptotics.Stmt) :
    ∃ C > (0 : ℝ), ∀ (s : ℝ) (u : Point), 1 ≤ s → |stepAverage s u - psi u| ≤ C * s⁻¹ := by
  obtain ⟨A, hA, hglobal, _⟩ := smoothedGreen_bound h
  obtain ⟨E, hE, hfar⟩ := blockCell_far_error h
  obtain ⟨B, hB, hcube⟩ := invCube_uniform
  let K := (4 * Real.pi ^ 2)⁻¹
  let J := ∫ y in ball (0 : Point) 1, invPower 2 y
  have hJ : 0 ≤ J := integral_nonneg (invPower_nonneg 2)
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨10000 * A + 25 * K * J + E * B, by positivity, ?_⟩
  intro s u hs
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  let d := s⁻¹
  have hd : 0 < d := inv_pos.mpr hs₀
  let U := ball u (5 * d)
  let near : Point → ℝ := fun y => s ^ 2 * A + K * invPower 2 (u - y)
  let far : Point → ℝ := fun y => E * d * invPower 3 (u - y)
  have hnear : IntegrableOn near U :=
    (integrableOn_const measure_ball_ne_top).add
      ((invPower_translated_ball (k := 2) (by decide) u (5 * d)).1.const_mul K)
  have hfarI : IntegrableOn far unitCube := (hcube u).1.const_mul (E * d)
  have hni : Integrable (U.indicator near) :=
    (integrable_indicator_iff measurableSet_ball).2 hnear
  have hbound (y : Point) : |stepKernel s u y - continuumKernel (u - y)| ≤ U.indicator near y + far y := by
    have hf : 0 ≤ far y := mul_nonneg (by positivity) (invPower_nonneg _ _)
    by_cases hy : y ∈ U
    · rw [indicator_of_mem hy]
      refine le_trans ?_ (le_add_of_nonneg_right hf)
      have hk : 0 ≤ continuumKernel (u - y) := by unfold continuumKernel; positivity
      have hh : |stepKernel s u y| ≤ s ^ 2 * A := by
        rw [stepKernel, abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hglobal _) (sq_nonneg _)
      have ht := abs_sub_le (stepKernel s u y) 0 (continuumKernel (u - y))
      rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg hk] at ht
      exact ht.trans (add_le_add hh (continuumKernel_le _))
    · rw [indicator_of_notMem hy, zero_add]
      have hR : 5 * d ≤ ‖u - y‖ := by
        change y ∉ ball u (5 * d) at hy
        simpa only [mem_ball, dist_eq_norm, not_lt, norm_sub_rev y u] using hy
      exact hfar s u y hs₀ (by linarith only [hd, hR])
  have hni₀ : ∀ y, 0 ≤ U.indicator near y := fun y =>
    indicator_nonneg (fun z _ => add_nonneg (by positivity)
      (mul_nonneg hK (invPower_nonneg _ _))) y
  have hnear_integral :
      (∫ y in U, near y) = (5 * d * 2) ^ 4 * (s ^ 2 * A) + K * ((5 * d) ^ 2 * J) := by
    have h := (invPower_translated_ball (k := 2) (by decide) u (5 * d)).2
    change (∫ y in ball u (5 * d), s ^ 2 * A + K * invPower 2 (u - y)) = _
    have hc : IntegrableOn (fun _ : Point => s ^ 2 * A) (ball u (5 * d)) :=
      integrableOn_const measure_ball_ne_top
    rw [integral_add hc ((invPower_translated_ball (k := 2) (by decide) u (5 * d)).1.const_mul K),
      setIntegral_const, smul_eq_mul, volume_ball_real (by positivity),
      integral_const_mul, h, invSquare_ball_scaling (by positivity)]
    ring
  have hd₁ : d ≤ 1 := inv_le_one_of_one_le₀ hs
  have hd₂ : d ^ 2 ≤ d := by nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr hd₁)]
  have hnear_bound : (∫ y in U, near y) ≤ (10000 * A + 25 * K * J) * d := by
    rw [hnear_integral, show (5 * d * 2) ^ 4 * (s ^ 2 * A) + K * ((5 * d) ^ 2 * J) =
        (10000 * A + 25 * K * J) * d ^ 2 by
          unfold d
          field_simp
          ring]
    exact mul_le_mul_of_nonneg_left hd₂ (by positivity)
  have hfar_bound : (∫ y in unitCube, far y) ≤ E * d * B := by
    rw [show (∫ y in unitCube, far y) = E * d * ∫ y in unitCube, invPower 3 (u - y) from
      integral_const_mul _ _]
    exact mul_le_mul_of_nonneg_left (hcube u).2 (by positivity)
  have hstep := stepKernel_integrable h s u
  have hpsi : IntegrableOn (fun y => continuumKernel (u - y)) unitCube :=
    blockIntegral_isFinitePositive.1 u
  calc
    |stepAverage s u - psi u| = |∫ y in unitCube, stepKernel s u y - continuumKernel (u - y)| := by
      rw [integral_sub hstep hpsi]; rfl
    _ ≤ ∫ y in unitCube, |stepKernel s u y - continuumKernel (u - y)| := abs_integral_le_integral_abs
    _ ≤ ∫ y in unitCube, U.indicator near y + far y :=
      integral_mono (hstep.sub hpsi).abs (hni.integrableOn.add hfarI) hbound
    _ ≤ (∫ y in U, near y) + ∫ y in unitCube, far y := by
      rw [integral_add hni.integrableOn hfarI, ← integral_indicator measurableSet_ball]
      exact add_le_add (setIntegral_le_integral hni (Filter.Eventually.of_forall hni₀)) le_rfl
    _ ≤ (10000 * A + 25 * K * J + E * B) * d := by
      have hh := add_le_add hnear_bound hfar_bound
      linarith only [hh]

/-- The block convolution `h(x)` of line 3787 at side `s`. -/
@[expose] public def blockGreenProfile (s : ℕ) (x : Site) : ℝ :=
  (s : ℝ)⁻¹ ^ 3 * ∑ z ∈ centredBlock s, smoothedGreen (x - z)

private theorem stepAverage_eq_profile {s : ℕ} (hs : Odd s) (hpos : 0 < s) (u : Point) :
    stepAverage s u = (s : ℝ) * blockGreenProfile s (blockCellSite s u) := by
  have he := integral_blockCellSite hs hpos
    (fun z => (s : ℝ) ^ 2 * smoothedGreen (blockCellSite s u - z))
  change stepAverage s u = _ at he
  rw [he, ← Finset.mul_sum, blockGreenProfile]
  have hsr : (s : ℝ) ≠ 0 := (Nat.cast_pos.mpr hpos).ne'
  field_simp

private theorem stepAverage_stronglyMeasurable {s : ℕ} (hs : Odd s) (hpos : 0 < s) :
    StronglyMeasurable (stepAverage s) := by
  rw [funext (stepAverage_eq_profile hs hpos)]
  have h : Measurable (blockGreenProfile s) := measurable_of_countable _
  exact ((h.comp (measurable_blockCellSite s)).const_mul _).stronglyMeasurable

private def weight (u : Point) : ℝ := ((1 + ‖u‖) ^ 2)⁻¹

private theorem weight_nonneg (u : Point) : 0 ≤ weight u := by unfold weight; positivity

private theorem weight_integrable_pow {k : ℕ} (hk : 4 < 2 * k) :
    Integrable (fun u => weight u ^ k) := by
  have h := integrable_one_add_norm (μ := (volume : Measure Point)) (r := (2 * k : ℕ))
    (by rw [dim_point]; exact_mod_cast hk)
  refine h.congr (Filter.Eventually.of_forall fun u => ?_)
  change (1 + ‖u‖) ^ (-(↑(2 * k : ℕ) : ℝ)) = (((1 + ‖u‖) ^ 2)⁻¹) ^ k
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, pow_mul, inv_pow]

private theorem stepAverage_decay (h : LatticeGreen.asymptotics.Stmt) :
    ∃ C > (0 : ℝ), ∀ (s : ℝ) (u : Point), 1 ≤ s →
      max |stepAverage s u| |psi u| ≤ C * weight u := by
  obtain ⟨A, hA, hdiff⟩ := stepAverage_eq_difference h
  obtain ⟨B, hB, hpsi⟩ := blockIntegral_profile_decay
  obtain ⟨E, hE, hfar⟩ := blockCell_far_decay h
  let C := 25 * (A + B) + E
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, fun s u hs => max_le ?_ ?_⟩
  · by_cases hu : 4 ≤ ‖u‖
    · have hkernel (y : Point) (hy : y ∈ unitCube) :
          |stepKernel s u y| ≤ E * weight u := hfar s u y hs hu (mem_cube_norm hy)
      calc
        |stepAverage s u| ≤ ∫ y in unitCube, |stepKernel s u y| := abs_integral_le_integral_abs
        _ ≤ ∫ _ in unitCube, E * weight u :=
          setIntegral_mono_on (stepKernel_integrable h s u).abs
            (integrableOn_const (by rw [measure_cube]; exact ENNReal.one_lt_top.ne))
            measurable_cube hkernel
        _ = E * weight u := by
          rw [setIntegral_const, measureReal_def, measure_cube, ENNReal.toReal_one, one_smul]
        _ ≤ C * weight u := mul_le_mul_of_nonneg_right (by unfold C; linarith only [hA, hB])
          (weight_nonneg _)
    · have hψ : |psi u| ≤ B * weight u := hpsi u
      have hw₁ : weight u ≤ 1 := inv_le_one_of_one_le₀ (by
        nlinarith only [norm_nonneg u, sq_nonneg ‖u‖])
      have hw₂ : (1 / 25 : ℝ) ≤ weight u := by
        unfold weight
        rw [show (1 / 25 : ℝ) = (25 : ℝ)⁻¹ by norm_num]
        refine inv_anti₀ (by positivity) ?_
        exact (pow_le_pow_left₀ (by positivity) (show 1 + ‖u‖ ≤ 5 by linarith only [lt_of_not_ge hu]) 2)
          |>.trans_eq (by norm_num)
      calc
        |stepAverage s u| ≤ |stepAverage s u - psi u| + |psi u| := by
          simpa only [sub_add_cancel] using abs_add_le (stepAverage s u - psi u) (psi u)
        _ ≤ A * s⁻¹ + B * weight u := add_le_add (hdiff s u hs) hψ
        _ ≤ A + B := by
          exact add_le_add (mul_le_of_le_one_right hA.le (inv_le_one_of_one_le₀ hs))
            (mul_le_of_le_one_right hB.le hw₁)
        _ ≤ (25 * (A + B)) * weight u := by
          have hp := mul_le_mul_of_nonneg_left hw₂ (show 0 ≤ 25 * (A + B) by positivity)
          linarith only [hp]
        _ ≤ C * weight u :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hE.le) (weight_nonneg _)
  · exact (hpsi u).trans (mul_le_mul_of_nonneg_right
      (by unfold C; linarith only [hA, hB, hE]) (weight_nonneg _))

/-- The quartic lattice sum exists and differs from the continuum integral by
at most a constant times the mesh width, as in line 3791. -/
public theorem blockGreen_fourth_compare (h : LatticeGreen.asymptotics.Stmt) :
    ∃ C > (0 : ℝ), ∀ s : ℕ, Odd s → 0 < s →
      Summable (fun x => blockGreenProfile s x ^ 4) ∧
        |(∑' x, blockGreenProfile s x ^ 4) - blockIntegral| ≤ C / s := by
  obtain ⟨A, hA, hdiff⟩ := stepAverage_eq_difference h
  obtain ⟨B, hB, hdecay⟩ := stepAverage_decay h
  have hweight3 := weight_integrable_pow (k := 3) (by decide)
  have hweight4 := weight_integrable_pow (k := 4) (by decide)
  let J := ∫ u, weight u ^ 3
  have hJ : 0 ≤ J := integral_nonneg fun u => pow_nonneg (weight_nonneg u) 3
  refine ⟨4 * A * B ^ 3 * J + 1, by positivity, ?_⟩
  intro s hs hs₀
  have hsr : 0 < (s : ℝ) := Nat.cast_pos.mpr hs₀
  have hs₁ : 1 ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hI : Integrable (fun u => stepAverage s u ^ 4) := by
    refine (hweight4.const_mul (B ^ 4)).mono'
      ((stepAverage_stronglyMeasurable hs hs₀).measurable.pow_const 4).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun u => ?_
    rw [Real.norm_eq_abs, abs_pow, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((le_max_left _ _).trans (hdecay s u hs₁)) 4
  have hsum : HasSum (fun x => blockGreenProfile s x ^ 4) (∫ u, stepAverage s u ^ 4) := by
    have hIso (u : Point) : stepAverage s u ^ 4 =
      ((s : ℝ) * blockGreenProfile s (blockCellSite s u)) ^ 4 := by
      rw [stepAverage_eq_profile hs hs₀]
    simp_rw [hIso] at hI ⊢
    have hs' := hasSum_blockCellSite (F := fun x => ((s : ℝ) * blockGreenProfile s x) ^ 4) hsr hI
    have he (x : Site) : (s : ℝ)⁻¹ ^ 4 * ((s : ℝ) * blockGreenProfile s x) ^ 4 =
        blockGreenProfile s x ^ 4 := by
      rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hsr.ne', one_pow, one_mul]
    simpa only [he] using hs'
  refine ⟨hsum.summable, ?_⟩
  have hpsi : Integrable (fun u => psi u ^ 4) := blockIntegral_isFinitePositive.2.1
  have hb (u : Point) :
      |stepAverage s u ^ 4 - psi u ^ 4| ≤ (4 * A * B ^ 3 / s) * weight u ^ 3 := by
    have hP := abs_pow_sub_pow_le (stepAverage s u) (psi u) 4
    norm_num only [Nat.cast_ofNat] at hP
    refine hP.trans ?_
    calc
      _ ≤ (A * (s : ℝ)⁻¹) * 4 * (B * weight u) ^ 3 := by
        have hmul := mul_le_mul_of_nonneg_right (hdiff s u hs₁) (show 0 ≤ (4 : ℝ) by norm_num)
        exact mul_le_mul hmul (pow_le_pow_left₀ ((abs_nonneg _).trans (le_max_left _ _))
          (hdecay s u hs₁) 3) (by positivity) (by positivity)
      _ = _ := by rw [mul_pow, div_eq_mul_inv]; ring
  rw [hsum.tsum_eq]
  change |(∫ u, stepAverage s u ^ 4) - ∫ u, psi u ^ 4| ≤ _
  rw [← integral_sub hI hpsi]
  calc
    _ ≤ ∫ u, |stepAverage s u ^ 4 - psi u ^ 4| := abs_integral_le_integral_abs
    _ ≤ ∫ u, (4 * A * B ^ 3 / s) * weight u ^ 3 :=
      integral_mono (hI.sub hpsi).abs (hweight3.const_mul _) hb
    _ = (4 * A * B ^ 3 * J) / s := by rw [integral_const_mul]; unfold J; ring
    _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hsr.le

end Phi44.Proofs.BlockCells
