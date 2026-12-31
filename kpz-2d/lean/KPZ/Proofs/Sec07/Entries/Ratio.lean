module

import KPZ.Proofs.Common.CellTests
public import KPZ.Defs.Observations
public import KPZ.Defs.MatrixMeasurements
public import KPZ.Proofs.Sec07.Entries.Numerator
import KPZ.Proofs.Sec07.Tests.Cell
import KPZ.Proofs.Sec06.Analysis.HeatRatio
import KPZ.Proofs.Sec05.ContactSquare.PeriodicPotential
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Sec07.Covariance.CellFourier
import KPZ.Proofs.Foundations.Maps.Torus
import KPZ.Proofs.Foundations.Profile.Periodization
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sanity
import KPZ.Proofs.Sec07.Covariance.TestTransform

/-! Plane and torus ratios for the centred matrix tests of the proof of Lemma 6.12. -/

public noncomputable section

open MeasureTheory Set Function
open scoped ENNReal

namespace KPZ.MatrixEntryProof

@[expose] def testRatio (l : ℝ≥0∞) (f : Plane → ℝ) (x : Plane) : ℝ :=
  periodize l f x / periodize l (heatKernel 1) x

private theorem heat_pos (x : Plane) : 0 < heatKernel 1 x := by
  unfold heatKernel
  positivity

private def heatMin : ℝ := (2 * Real.pi)⁻¹ * Real.exp (-1)

private theorem heatMin_pos : 0 < heatMin := by unfold heatMin; positivity

private theorem heat_lower {x : Plane} (hx : ‖x‖ ≤ 5 / 16) :
    heatMin ≤ heatKernel 1 x := by
  unfold heatMin heatKernel
  rw [mul_one, mul_one]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
  have hn := pow_le_pow_left₀ (norm_nonneg x) hx 2
  linarith

private theorem ratio_bound_of_bound {f : Plane → ℝ}
    (hs : support f ⊆ Metric.closedBall 0 (5 / 16)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x, |f x| ≤ B) :
    ∀ x, |f x / heatKernel 1 x| ≤ B / heatMin := by
  intro x
  by_cases hx : x ∈ support f
  · rw [abs_div, abs_of_pos (heat_pos x)]
    exact div_le_div_of_nonneg_right (hb x) (heat_pos x).le |>.trans
      (div_le_div_of_nonneg_left hB heatMin_pos (heat_lower
        (by simpa only [Metric.mem_closedBall, dist_zero_right] using hs hx)))
  · rw [notMem_support.mp hx, zero_div, abs_zero]
    exact div_nonneg hB heatMin_pos.le

private theorem test_ratio_meas_periodic {f : Plane → ℝ} {l : ℝ≥0∞}
    (hl : 1 ≤ l) (hlt : l < ⊤) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : support f ⊆ Metric.closedBall 0 (5 / 16)) :
    Measurable (testRatio l f) ∧ IsPeriodic l (testRatio l f) := by
  have ha := ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne
  refine ⟨?_, ?_⟩
  · have hc := Foundations.Profile.contDiff_periodize (zero_lt_one.trans_le hl) hf
      (R := 5 / 16) (fun x hx => notMem_support.mp fun hx' =>
        hx.not_ge (by simpa only [Metric.mem_closedBall, dist_zero_right] using hs hx'))
    exact hc.continuous.measurable.div
      (freeHeat_periodized_spatial ha.ne' one_pos).1.continuous.measurable
  · intro a ha x
    simp only [testRatio, WeightAux.periodize_add_lattice l _ x ha]

private theorem test_ratio_centred {f : Plane → ℝ} {l : ℝ≥0∞}
    (hl : 1 ≤ l) (hlt : l < ⊤) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : support f ⊆ Metric.closedBall 0 (5 / 16)) (hz : ∫ x, f x = 0)
    {B : ℝ} (hb : ∀ x, |testRatio l f x| ≤ B) :
    (∫ x, testRatio l f x ∂observationFreeLaw 0 1) = 0 := by
  have hl₀ := zero_lt_one.trans_le hl
  have hL := ENNReal.toReal_pos hl₀.ne' hlt.ne
  obtain ⟨hm, hp⟩ := test_ratio_meas_periodic hl hlt hf hs
  have hk : Measurable (heatKernel 1) := by unfold heatKernel; fun_prop
  unfold observationFreeLaw
  rw [ite_eq_right (show (1 : Fin 4) ≠ 0 by decide)]
  rw [integral_withDensity_eq_integral_toReal_smul hk.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul]
  simp_rw [fun x => ENNReal.toReal_ofReal (heat_pos x).le]
  rw [NormalizedTest.cell_heat_integral hl₀ hlt hm hp hb]
  have he (x : Plane) : periodize l (heatKernel 1) x * testRatio l f x = periodize l f x := by
    rw [testRatio, mul_div_cancel₀ _ (freeHeat_periodized_pos hL.ne' one_pos x).ne']
  simp_rw [he]
  rw [← hz, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := cell l)
    (f := f) (fun _ hx => notMem_support.mp fun hx' => hx (KPZ.cell_contains_test hl hlt hs hx'))]
  exact setIntegral_congr_fun (Maps.measurableSet_cell l) fun _ hx =>
    KPZ.periodize_eq_on_cell hl hlt hs hx

/-- Cutoff and period errors of the heat-normalised tests. The spatial factor allows
the comparison on the plane, including all Gaussian-weighted lifts. -/
private theorem ratio_approximation {f : ℝ → Plane → ℝ} {g : Plane → ℝ}
    (hf : ∀ d ∈ Ioc (0 : ℝ) 1, Continuous (f d))
    (hfs : ∀ d ∈ Ioc (0 : ℝ) 1, support (f d) ⊆ Metric.closedBall 0 (5 / 16))
    (hgc : Continuous g) (hgs : support g ⊆ Metric.closedBall 0 (5 / 16))
    {B : ℝ} (hB : 0 ≤ B) (hcut : ∀ d ∈ Ioc (0 : ℝ) 1, ∀ x, |f d x - g x| ≤ B * d) :
    ∃ U M : ℝ, 1 ≤ U ∧ 0 ≤ M ∧ (∀ x, |g x / heatKernel 1 x| ≤ U) ∧
      ∀ d ∈ Ioc (0 : ℝ) 1, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
        (∀ x, |testRatio l (f d) x| ≤ U) ∧
          ∀ x, |testRatio l (f d) x - g x / heatKernel 1 x| ≤
            M * (d + l.toReal⁻¹) * (1 + ‖x‖) := by
  have hgc' : HasCompactSupport g := HasCompactSupport.intro'
    (isCompact_closedBall _ _) Metric.isClosed_closedBall fun _ hx =>
      notMem_support.mp fun hs => hx (hgs hs)
  obtain ⟨G, hG⟩ := (hgc'.isCompact_range hgc).isBounded.exists_norm_le
  have hG₀ : 0 ≤ G := (norm_nonneg _).trans (hG _ ⟨0, rfl⟩)
  let U := 1 + (B + G) / heatMin
  have hU : 1 ≤ U := le_add_of_nonneg_right (div_nonneg (add_nonneg hB hG₀) heatMin_pos.le)
  have hg (x : Plane) : |g x / heatKernel 1 x| ≤ U :=
    (ratio_bound_of_bound hgs (add_nonneg hB hG₀)
      (fun x => (hG _ ⟨x, rfl⟩).trans (le_add_of_nonneg_left hB)) x).trans
      (le_add_of_nonneg_left zero_le_one)
  obtain ⟨c, C, hc, hC, hratio⟩ := periodisedHeatRatio_partComparison
  let M := 8 * U + (C * U) / c + B / heatMin
  have hU₀ := zero_le_one.trans hU
  have hheat := heatMin_pos
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  refine ⟨U, M, hU, hM, hg, ?_⟩
  intro d hd l hl hlt
  let L := l.toReal
  have hL : 1 ≤ L := by simpa using ENNReal.toReal_mono hlt.ne hl
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hd₀ := hd.1.le
  have hinv := (inv_pos.mpr hL₀).le
  let F := fun x => f d x / heatKernel 1 x
  have hfm : Measurable F := (hf d hd).measurable.div (by unfold heatKernel; fun_prop)
  have hfb (x : Plane) : |F x| ≤ U := by
    refine (ratio_bound_of_bound (hfs d hd) (add_nonneg hB hG₀) (fun y => ?_) x).trans
      (le_add_of_nonneg_left zero_le_one)
    calc
      _ ≤ |f d y - g y| + |g y| := by simpa using abs_sub_le (f d y) (g y) 0
      _ ≤ B + G := add_le_add ((hcut d hd y).trans (mul_le_of_le_one_right hB hd.2))
        (hG _ ⟨y, rfl⟩)
  have hh := hratio l hl hlt 1 ⟨le_rfl, by norm_num⟩ U (zero_le_one.trans hU) F hfm hfb
  have he : (fun y => heatKernel 1 y * F y) = f d :=
    funext fun y => mul_div_cancel₀ _ (heat_pos y).ne'
  simp only [he] at hh
  refine ⟨hh.1, fun x => ?_⟩
  change _ ≤ M * (d + L⁻¹) * (1 + ‖x‖)
  by_cases hx : ‖x‖ ≤ L / 4
  · have hcut' : |F x - g x / heatKernel 1 x| ≤ B / heatMin * d := by
      by_cases hs : x ∈ Metric.closedBall (0 : Plane) (5 / 16)
      · rw [Metric.mem_closedBall, dist_zero_right] at hs
        change |f d x / heatKernel 1 x - g x / heatKernel 1 x| ≤ _
        rw [← sub_div, abs_div, abs_of_pos (heat_pos x)]
        exact (div_le_div_of_nonneg_right (hcut d hd x) (heat_pos x).le).trans
          ((div_le_div_of_nonneg_left (mul_nonneg hB hd.1.le) heatMin_pos (heat_lower hs)).trans_eq
            (by ring))
      · change |f d x / heatKernel 1 x - g x / heatKernel 1 x| ≤ _
        rw [notMem_support.mp (fun h => hs (hfs d hd h)),
          notMem_support.mp (fun h => hs (hgs h)), zero_div, sub_self, abs_zero]
        positivity
    have hExp : Real.exp (-c * L ^ 2) ≤ (1 / c) * L⁻¹ := by
      rw [show -c * L ^ 2 = -(c * L ^ 2) by ring, Real.exp_neg, ← div_eq_mul_inv]
      apply (le_div_iff₀ hL₀).2
      rw [inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
      have h := Real.add_one_le_exp (c * L ^ 2)
      have hp := mul_le_mul_of_nonneg_left (show L ≤ L ^ 2 by nlinarith) hc.le
      rw [one_div, inv_mul_eq_div]
      apply (le_div_iff₀ hc).2
      nlinarith only [h, hp]
    have hn : 0 ≤ C * U := by positivity
    calc
      _ ≤ |testRatio l (f d) x - F x| + |F x - g x / heatKernel 1 x| := abs_sub_le _ _ _
      _ ≤ (C * U) / c * L⁻¹ + B / heatMin * d :=
        add_le_add ((hh.2 x hx).trans ((mul_le_mul_of_nonneg_left hExp hn).trans_eq (by ring))) hcut'
      _ ≤ M * (d + L⁻¹) := by
        have h₁ : (C * U) / c ≤ M := by dsimp only [M]; linarith [show 0 ≤ B / heatMin by positivity]
        have h₂ : B / heatMin ≤ M := by dsimp only [M]; linarith [show 0 ≤ C * U / c by positivity]
        rw [mul_add M d L⁻¹, add_comm (M * d)]
        exact add_le_add (mul_le_mul_of_nonneg_right h₁ hinv) (mul_le_mul_of_nonneg_right h₂ hd₀)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (norm_nonneg _))
  · have hfar : 1 ≤ 4 * L⁻¹ * (1 + ‖x‖) := by
      rw [show 4 * L⁻¹ * (1 + ‖x‖) = (4 * (1 + ‖x‖)) / L by ring, le_div_iff₀ hL₀]
      linarith [lt_of_not_ge hx]
    have h₈ : 8 * U ≤ M := le_add_of_nonneg_right (by positivity : 0 ≤ C * U / c) |>.trans
      (le_add_of_nonneg_right (div_nonneg hB hheat.le))
    calc
      _ ≤ |testRatio l (f d) x| + |g x / heatKernel 1 x| := by
        simpa only [sub_zero, zero_sub, abs_neg] using
          abs_sub_le (testRatio l (f d) x) 0 (g x / heatKernel 1 x)
      _ ≤ U + U := add_le_add (hh.1 x) (hg x)
      _ ≤ (U + U) * (4 * L⁻¹ * (1 + ‖x‖)) := le_mul_of_one_le_right (by positivity) hfar
      _ = 8 * U * L⁻¹ * (1 + ‖x‖) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hd.1.le

/-- The radial test is indexed by `none` and the two derivatives by their coordinates. -/
@[expose] def matrixNumerator (η : Mollifier) (ψ : MatrixBump) (d : ℝ) :
    Option (Fin 2) → Plane → ℝ
  | none => radialTestNumerator ψ
  | some i => directionalTestNumerator η ψ d i

@[expose] def matrixPlaneNumerator (ψ : MatrixBump) : Option (Fin 2) → Plane → ℝ
  | none => radialTestNumerator ψ
  | some i => planeDirectionalNumerator ψ i

@[expose] def matrixTest (η : Mollifier) (ψ : MatrixBump) (U d : ℝ) (l : ℝ≥0∞)
    (r : Option (Fin 2)) (x : Plane) : ℝ :=
  testRatio l (matrixNumerator η ψ d r) x / U

@[expose] def matrixPlaneTest (ψ : MatrixBump) (U : ℝ) (r : Option (Fin 2)) (x : Plane) : ℝ :=
  (matrixPlaneNumerator ψ r x / heatKernel 1 x) / U

private theorem matrix_numerator_data (η : Mollifier) (ψ : MatrixBump)
    (r : Option (Fin 2)) {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) :
    ContDiff ℝ (⊤ : ℕ∞) (matrixNumerator η ψ d r) ∧
      support (matrixNumerator η ψ d r) ⊆ Metric.closedBall 0 (5 / 16) ∧
      (∫ x, matrixNumerator η ψ d r x) = 0 := by
  cases r with
  | none =>
    exact ⟨(KPZ.Covariance.radial_regular ψ).1, (KPZ.Covariance.radial_support ψ).trans
      (Metric.closedBall_subset_closedBall (by norm_num)), radial_integral_zero ψ⟩
  | some i => exact ⟨(test_regular η ψ hd.1 i).1, test_support η ψ hd.1 hd.2 i,
      directional_integral_zero η ψ hd.1 i⟩

private theorem matrix_plane_data (ψ : MatrixBump) (r : Option (Fin 2)) :
    Continuous (matrixPlaneNumerator ψ r) ∧
      support (matrixPlaneNumerator ψ r) ⊆ Metric.closedBall 0 (5 / 16) := by
  cases r with
  | none =>
    exact ⟨(KPZ.Covariance.radial_regular ψ).1.continuous, (KPZ.Covariance.radial_support ψ).trans
      (Metric.closedBall_subset_closedBall (by norm_num))⟩
  | some i =>
    exact ⟨(plane_directional_regular ψ i).1.continuous, (plane_directional_support ψ i).trans
      (Metric.closedBall_subset_closedBall (by norm_num))⟩

theorem matrix_test_data (η : Mollifier) (ψ : MatrixBump) :
    ∃ U M : ℝ, 1 ≤ U ∧ 0 ≤ M ∧
      (∀ r, Measurable (matrixPlaneTest ψ U r) ∧ ∀ x, |matrixPlaneTest ψ U r x| ≤ 1) ∧
      ∀ d ∈ Ioc (0 : ℝ) 1, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ → ∀ r,
        (Measurable (matrixTest η ψ U d l r) ∧ IsPeriodic l (matrixTest η ψ U d l r) ∧
          ∀ x, |matrixTest η ψ U d l r x| ≤ 1) ∧
        (∀ T γ, γ ≠ 0 → ∫ x, matrixTest η ψ U d l r x ∂observationFreeLaw T γ = 0) ∧
        ∀ x, |matrixTest η ψ U d l r x - matrixPlaneTest ψ U r x| ≤
          M * (d + l.toReal⁻¹) * (1 + ‖x‖) := by
  classical
  have hex (r : Option (Fin 2)) : ∃ U M : ℝ, 1 ≤ U ∧ 0 ≤ M ∧
      (∀ x, |matrixPlaneNumerator ψ r x / heatKernel 1 x| ≤ U) ∧
      ∀ d ∈ Ioc (0 : ℝ) 1, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
        (∀ x, |testRatio l (matrixNumerator η ψ d r) x| ≤ U) ∧
        ∀ x, |testRatio l (matrixNumerator η ψ d r) x - matrixPlaneNumerator ψ r x / heatKernel 1 x| ≤
          M * (d + l.toReal⁻¹) * (1 + ‖x‖) := by
    have hcut : ∃ B : ℝ, 0 ≤ B ∧ ∀ d ∈ Ioc (0 : ℝ) 1, ∀ x,
        |matrixNumerator η ψ d r x - matrixPlaneNumerator ψ r x| ≤ B * d := by
      cases r with
      | none => exact ⟨0, le_rfl, fun _ _ _ => by simp [matrixNumerator, matrixPlaneNumerator]⟩
      | some i =>
        obtain ⟨B, hB, hh⟩ := cutoff_approximation η ψ i
        exact ⟨B, hB, fun d hd => hh d hd.1⟩
    obtain ⟨B, hB, hc⟩ := hcut
    exact ratio_approximation (fun d hd => (matrix_numerator_data η ψ r hd).1.continuous)
      (fun d hd => (matrix_numerator_data η ψ r hd).2.1) (matrix_plane_data ψ r).1
      (matrix_plane_data ψ r).2 hB hc
  choose U M hU hM hg hf using hex
  let V := 1 + ∑ r, U r
  let N := ∑ r, M r
  have hVr (r : Option (Fin 2)) : U r ≤ V :=
    (Finset.single_le_sum (f := U) (fun j _ => zero_le_one.trans (hU j)) (Finset.mem_univ r)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hNr (r : Option (Fin 2)) : M r ≤ N :=
    Finset.single_le_sum (f := M) (fun j _ => hM j) (Finset.mem_univ r)
  have hV : 1 ≤ V := (hU none).trans (hVr none)
  have hV₀ := zero_lt_one.trans_le hV
  refine ⟨V, N, hV, (hM none).trans (hNr none), ?_, ?_⟩
  · intro r
    have hk : Measurable (heatKernel 1) := by unfold heatKernel; fun_prop
    refine ⟨((matrix_plane_data ψ r).1.measurable.div hk).div_const _, fun x => ?_⟩
    rw [matrixPlaneTest, abs_div, abs_of_pos hV₀, div_le_one hV₀]
    exact (hg r x).trans (hVr r)
  · intro d hd l hl hlt r
    obtain ⟨hs, hc, hz⟩ := matrix_numerator_data η ψ r hd
    obtain ⟨hm, hp⟩ := test_ratio_meas_periodic hl hlt hs hc
    obtain ⟨hb, hdiff⟩ := hf r d hd l hl hlt
    refine ⟨⟨hm.div_const _, fun a ha x => congrArg (· / V) (hp a ha x), fun x => ?_⟩, ?_, ?_⟩
    · rw [matrixTest, abs_div, abs_of_pos hV₀, div_le_one hV₀]
      exact (hb x).trans (hVr r)
    · intro T γ hγ
      have he : observationFreeLaw T γ = observationFreeLaw 0 1 := by
        unfold observationFreeLaw
        rw [ite_eq_right hγ, ite_eq_right (show (1 : Fin 4) ≠ 0 by decide)]
      rw [he]
      simp only [matrixTest, integral_div, test_ratio_centred hl hlt hs hc hz hb, zero_div]
    · intro x
      simp only [matrixTest, matrixPlaneTest, ← sub_div, abs_div, abs_of_pos hV₀]
      have hnon : 0 ≤ d + l.toReal⁻¹ := add_nonneg hd.1.le (inv_nonneg.mpr ENNReal.toReal_nonneg)
      exact (div_le_self (abs_nonneg _) hV).trans ((hdiff x).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hNr r) hnon)
          (by positivity)))

private theorem product_difference {n : ℕ} (f g : Fin n → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) (hdiff : ∀ i, |f i - g i| ≤ D) :
    |(∏ i, f i) - ∏ i, g i| ≤ n * D := by
  classical
  have h (S : Finset (Fin n)) :
      |(∏ i ∈ S, f i) - ∏ i ∈ S, g i| ≤ S.card * D := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add]
      let a := ∏ j ∈ S, f j
      let b := ∏ j ∈ S, g j
      have hb : |b| ≤ 1 := by
        rw [show b = ∏ j ∈ S, g j by rfl, Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => hg j
      calc
        _ = |f i * (a - b) + (f i - g i) * b| := by congr 1; ring
        _ ≤ |f i * (a - b)| + |(f i - g i) * b| := abs_add_le _ _
        _ ≤ 1 * (S.card * D) + D * 1 := by
          simp only [abs_mul]
          exact add_le_add (mul_le_mul (hf i) ih (abs_nonneg _) zero_le_one)
            (mul_le_mul (hdiff i) hb (abs_nonneg _) hD)
        _ = _ := by push_cast; ring
  simpa only [Finset.card_univ, Fintype.card_fin] using h Finset.univ

theorem matrix_product_data {η : Mollifier} {ψ : MatrixBump} {U M d : ℝ} {l : ℝ≥0∞}
    {a : ObservationShape} (r : Fin a.positions → Option (Fin 2))
    (hM : 0 ≤ M) (hd : 0 < d)
    (hg : ∀ i, Measurable (matrixPlaneTest ψ U (r i)) ∧ ∀ x, |matrixPlaneTest ψ U (r i) x| ≤ 1)
    (hf : ∀ i, (Measurable (matrixTest η ψ U d l (r i)) ∧ IsPeriodic l (matrixTest η ψ U d l (r i)) ∧
          ∀ x, |matrixTest η ψ U d l (r i) x| ≤ 1) ∧
        (∀ T γ, γ ≠ 0 → ∫ x, matrixTest η ψ U d l (r i) x ∂observationFreeLaw T γ = 0) ∧
        ∀ x, |matrixTest η ψ U d l (r i) x - matrixPlaneTest ψ U (r i) x| ≤
          M * (d + l.toReal⁻¹) * (1 + ‖x‖))
    (ha : ∀ i, a.group i ≠ 0) :
    (Measurable (fun X : Fin a.positions → Plane => ∏ i, matrixPlaneTest ψ U (r i) (X i))) ∧
    (∀ X : Fin a.positions → Plane, |∏ i, matrixPlaneTest ψ U (r i) (X i)| ≤ 1) ∧
    (∀ i, Measurable (matrixTest η ψ U d l (r i)) ∧ IsPeriodic l (matrixTest η ψ U d l (r i)) ∧
          ∀ x, |matrixTest η ψ U d l (r i) x| ≤ 1) ∧
    (∀ T : ℝ, ∀ i, ∫ x, matrixTest η ψ U d l (r i) x ∂observationFreeLaw T (a.group i) = 0) ∧
    ∀ X : Fin a.positions → Plane,
      |(∏ i, matrixTest η ψ U d l (r i) (X i)) - ∏ i, matrixPlaneTest ψ U (r i) (X i)| ≤
        (a.positions * M) * (d + l.toReal⁻¹) * (1 + ⨆ i : Fin a.positions, torusNorm ⊤ (X i)) := by
  refine ⟨Finset.measurable_prod _ fun i _ => (hg i).1.comp (measurable_pi_apply i),
    fun X => ?_, fun i => (hf i).1, fun T i => (hf i).2.1 T _ (ha i), fun X => ?_⟩
  · rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => (hg i).2 (X i)
  · simp_rw [torusNorm_top]
    have hn : 0 ≤ d + l.toReal⁻¹ := add_nonneg hd.le (inv_nonneg.mpr ENNReal.toReal_nonneg)
    let R := ⨆ i : Fin a.positions, ‖X i‖
    have hR : 0 ≤ R := Real.iSup_nonneg fun _ => norm_nonneg _
    have h := product_difference (fun i => matrixTest η ψ U d l (r i) (X i))
      (fun i => matrixPlaneTest ψ U (r i) (X i))
      (show 0 ≤ M * (d + l.toReal⁻¹) * (1 + R) by positivity)
      (fun i => (hf i).1.2.2 (X i)) (fun i => (hg i).2 (X i))
      (fun i => ((hf i).2.2 (X i)).trans
        (mul_le_mul_of_nonneg_left (add_le_add_right (Finite.le_ciSup (f := fun j => ‖X j‖) i) 1)
          (mul_nonneg hM hn)))
    exact h.trans_eq (by change _ = _ * _ * (1 + R); ring)

end KPZ.MatrixEntryProof
