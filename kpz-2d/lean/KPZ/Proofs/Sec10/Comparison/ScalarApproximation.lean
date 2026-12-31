module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Cutting off the curvature of a concave scalar test

Subtract the affine part at large arguments to obtain a bounded test. Restore
an affine part at the common anchor 1 to approximate the original test from
between its graph and its tangent.
-/

open Filter MeasureTheory Set
open scoped Topology Interval ContDiff

namespace KPZ.PeriodicComparison

private theorem tangent_le_of_second_nonneg {S : Set ℝ} (hS : Convex ℝ S)
    {f f₁ f₂ : ℝ → ℝ} (h₁ : ∀ z ∈ S, HasDerivAt f (f₁ z) z)
    (h₂ : ∀ z ∈ S, HasDerivAt f₁ (f₂ z) z) (hpos : ∀ z ∈ S, 0 ≤ f₂ z)
    {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    f x + f₁ x * (y - x) ≤ f y := by
  have he (z : ℝ) (hz : z ∈ interior S) :
      HasDerivAt (deriv f) (f₂ z) z := by
    refine (h₂ z (interior_subset hz)).congr_of_eventuallyEq ?_
    filter_upwards [mem_interior_iff_mem_nhds.mp hz] with u hu
    exact (h₁ u hu).deriv
  have hcv : ConvexOn ℝ S f :=
    convexOn_of_deriv2_nonneg hS
      (fun z hz => (h₁ z hz).continuousAt.continuousWithinAt)
      (fun z hz => (h₁ z (interior_subset hz)).differentiableAt.differentiableWithinAt)
      (fun z hz => (he z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => by simpa only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
        id_eq, (he z hz).deriv] using hpos z (interior_subset hz))
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hh := hcv.le_slope_of_hasDerivAt hx hy hxy (h₁ x hx)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at hh
    linarith
  · simp
  · have hh := hcv.slope_le_of_hasDerivAt hy hx hyx (h₁ x hx)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hyx)] at hh
    linarith

private theorem tangent_ge_of_second_nonpos {S : Set ℝ} (hS : Convex ℝ S)
    {f f₁ f₂ : ℝ → ℝ} (h₁ : ∀ z ∈ S, HasDerivAt f (f₁ z) z)
    (h₂ : ∀ z ∈ S, HasDerivAt f₁ (f₂ z) z) (hneg : ∀ z ∈ S, f₂ z ≤ 0)
    {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    f y ≤ f x + f₁ x * (y - x) := by
  have h := tangent_le_of_second_nonneg hS (fun z hz => (h₁ z hz).neg)
    (fun z hz => (h₂ z hz).neg) (fun z hz => neg_nonneg.mpr (hneg z hz)) hx hy
  simp only [Pi.neg_apply] at h
  linarith

private theorem bounded_primitive {κ : ℝ → ℝ} (hc : Continuous κ) {r : ℝ} (hr : 0 ≤ r)
    (hupper : ∀ z ≥ r, κ z = 0) :
    ∃ (U D : ℝ → ℝ) (K : NNReal) (C : ℝ), 0 ≤ C ∧ LipschitzWith K U ∧
      ContDiffOn ℝ 2 U (Ioi 0) ∧ (∀ z, |U z| ≤ C) ∧
      (∀ z > 0, HasDerivAt U (D z) z) ∧ (∀ z, HasDerivAt D (κ z) z) ∧
      (∀ z > 0, z * |D z| ≤ C ∧ z ^ 2 * |κ z| ≤ C) := by
  let D (z : ℝ) := ∫ x in r..z, κ x
  let V (z : ℝ) := ∫ x in 0..z, D x
  let U (z : ℝ) := V (min (max z 0) r)
  have hD (z : ℝ) : HasDerivAt D (κ z) z :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hDc : Continuous D := continuous_iff_continuousAt.mpr fun z => (hD z).continuousAt
  have hV (z : ℝ) : HasDerivAt V (D z) z :=
    intervalIntegral.integral_hasDerivAt_right (hDc.intervalIntegrable _ _)
      hDc.stronglyMeasurable.stronglyMeasurableAtFilter hDc.continuousAt
  have hVc : Continuous V := continuous_iff_continuousAt.mpr fun z => (hV z).continuousAt
  have hDz (z : ℝ) (hz : r ≤ z) : D z = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => 0) ?_).trans (by simp)
    intro x hx
    rw [uIcc_of_le hz] at hx
    exact hupper x hx.1
  have hVz (z : ℝ) (hz : r ≤ z) : V z = V r := by
    have hh : (∫ x in r..z, D x) = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ => 0) ?_).trans (by simp)
      intro x hx
      rw [uIcc_of_le hz] at hx
      exact hDz x hx.1
    have he := intervalIntegral.integral_add_adjacent_intervals
      (hDc.intervalIntegrable (μ := volume) 0 r) (hDc.intervalIntegrable r z)
    simpa only [hh, add_zero, V] using he.symm
  have he (z : ℝ) (hz : 0 < z) : U z = V z := by
    dsimp only [U]
    rw [max_eq_left hz.le]
    by_cases h : z ≤ r
    · rw [min_eq_left h]
    · rw [min_eq_right (le_of_not_ge h), hVz z (le_of_not_ge h)]
  let B (z : ℝ) := |V z| + |D z| + z * |D z| + z ^ 2 * |κ z|
  have hBc : Continuous B := by fun_prop
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc.image hBc (s := Icc 0 r)).bddAbove
  let C := max 0 C₀
  have hC : 0 ≤ C := le_max_left _ _
  have hb (z : ℝ) (hz : z ∈ Icc 0 r) : B z ≤ C :=
    (hC₀ (mem_image_of_mem B hz)).trans (le_max_right _ _)
  have hDbd (z : ℝ) (hz : z ∈ Icc 0 r) : ‖deriv V z‖₊ ≤ C.toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hC, coe_nnnorm, (hV z).deriv, Real.norm_eq_abs]
    have h := hb z hz
    dsimp only [B] at h
    linarith only [h, abs_nonneg (V z), mul_nonneg hz.1 (abs_nonneg (D z)),
      mul_nonneg (sq_nonneg z) (abs_nonneg (κ z))]
  let T (z : ℝ) := min (max z 0) r
  have ht (z : ℝ) : T z ∈ Icc 0 r :=
    ⟨le_min (le_max_right _ _) hr, min_le_right _ _⟩
  have htLip : LipschitzWith 1 T := (LipschitzWith.id.max_const 0).min_const r
  have hVLip : LipschitzOnWith C.toNNReal V (Icc 0 r) :=
    Convex.lipschitzOnWith_of_nnnorm_deriv_le
      (fun z _ => (hV z).differentiableAt) hDbd (convex_Icc 0 r)
  have hLip : LipschitzWith C.toNNReal U := by
    simpa only [lipschitzOnWith_univ, mul_one, Function.comp_def, T, U] using
      hVLip.comp htLip.lipschitzOnWith (fun z (_ : z ∈ univ) => ht z)
  have hV₂ : ContDiff ℝ 2 V := by
    rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun z => (hV z).differentiableAt, by norm_num, ?_⟩
    rw [show deriv V = D from funext fun z => (hV z).deriv, contDiff_one_iff_deriv]
    exact ⟨fun z => (hD z).differentiableAt, (show deriv D = κ from
      funext (fun z => (hD z).deriv)) ▸ hc⟩
  refine ⟨U, D, C.toNNReal, C, hC, hLip, hV₂.contDiffOn.congr he, ?_, ?_, hD, ?_⟩
  · intro z
    have hh := hb (T z) (ht z)
    change |V (T z)| ≤ C
    dsimp only [B] at hh
    linarith only [hh, abs_nonneg (D (T z)), mul_nonneg (ht z).1 (abs_nonneg (D (T z))),
      mul_nonneg (sq_nonneg (T z)) (abs_nonneg (κ (T z)))]
  · intro z hz
    apply (hV z).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hz] with y hy
    exact he y hy
  · intro z hz
    by_cases h : z ≤ r
    · have hB := hb z ⟨hz.le, h⟩
      dsimp only [B] at hB
      exact ⟨by linarith only [hB, abs_nonneg (V z), abs_nonneg (D z),
        mul_nonneg (sq_nonneg z) (abs_nonneg (κ z))],
        by linarith only [hB, abs_nonneg (V z), abs_nonneg (D z),
          mul_nonneg hz.le (abs_nonneg (D z))]⟩
    · rw [hDz z (le_of_not_ge h), hupper z (le_of_not_ge h), abs_zero, mul_zero, mul_zero]
      exact ⟨hC, hC⟩

/-- A concave test admits bounded smooth tests plus affine terms. The sum
with the affine term lies between the original test and its tangent at 1. -/
public theorem exists_bounded_concave_approximation {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Ioi 0)) (hconc : ConcaveOn ℝ (Ioi 0) φ) :
    ∃ (U D Q : ℕ → ℝ → ℝ) (K : ℕ → NNReal) (C A B : ℕ → ℝ),
      (∀ n, 0 ≤ C n ∧ LipschitzWith (K n) (U n) ∧ ContDiffOn ℝ 2 (U n) (Ioi 0) ∧
        (∀ z, |U n z| ≤ C n) ∧
        (∀ z > 0, HasDerivAt (U n) (D n z) z) ∧
        (∀ z > 0, HasDerivAt (D n) (Q n z) z) ∧
        (∀ z > 0, Q n z ≤ 0) ∧
        (∀ z > 0, z * |D n z| ≤ C n ∧ z ^ 2 * |Q n z| ≤ C n)) ∧
      (∀ n z, 0 < z →
        φ z ≤ U n z + (A n + B n * z) ∧
        U n z + (A n + B n * z) ≤ φ 1 + deriv φ 1 * (z - 1)) ∧
      ∀ z > 0, ∀ᶠ n in atTop, U n z + (A n + B n * z) = φ z := by
  let N (n : ℕ) : ℝ := n + 2
  have hN (n : ℕ) : 0 < N n := by dsimp only [N]; positivity
  let χ (n : ℕ) (z : ℝ) := max 0 (min 1 (min (N n * z - 1) (2 - z / N n)))
  have hχc (n : ℕ) : Continuous (χ n) := by fun_prop
  have hχ (n : ℕ) (z : ℝ) : 0 ≤ χ n z ∧ χ n z ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχone (n : ℕ) {z : ℝ} (hz : z ∈ Icc (2 / N n) (N n)) : χ n z = 1 := by
    have hh := (div_le_iff₀ (hN n)).mp hz.1
    have hh' := (div_le_one (hN n)).mpr hz.2
    dsimp only [χ]
    rw [min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]
  have hχlow (n : ℕ) {z : ℝ} (hz : z ≤ 1 / N n) : χ n z = 0 := by
    have hh := (le_div_iff₀ (hN n)).mp hz
    exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))
  have hχhigh (n : ℕ) {z : ℝ} (hz : 2 * N n ≤ z) : χ n z = 0 := by
    have hh := (le_div_iff₀ (hN n)).mpr hz
    exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith)))
  let φ₁ := deriv φ
  let φ₂ := deriv φ₁
  have hφ₁ : ContDiffOn ℝ 1 φ₁ (Ioi 0) := hφ.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hφ₂ : ContinuousOn φ₂ (Ioi 0) := hφ₁.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have h₁ (z : ℝ) (hz : 0 < z) : HasDerivAt φ (φ₁ z) z :=
    ((hφ.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hz)).hasDerivAt
  have h₂ (z : ℝ) (hz : 0 < z) : HasDerivAt φ₁ (φ₂ z) z :=
    ((hφ₁.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hz)).hasDerivAt
  have hφneg (z : ℝ) (hz : 0 < z) : φ₂ z ≤ 0 := by
    have hh := hconc.antitoneOn_deriv (fun x hx => (h₁ x hx).differentiableAt)
    simpa only [φ₂, φ₁, derivWithin_of_isOpen isOpen_Ioi (show z ∈ Ioi (0 : ℝ) from hz)] using
      (hh.derivWithin_nonpos (x := z))
  let Q (n : ℕ) (z : ℝ) := χ n z * φ₂ (max (1 / N n) z)
  have hQ (n : ℕ) (z : ℝ) : Q n z = χ n z * φ₂ z := by
    by_cases hz : 1 / N n ≤ z
    · simp only [Q, max_eq_right hz]
    · simp only [Q, hχlow n (le_of_not_ge hz), zero_mul]
  have hQc (n : ℕ) : Continuous (Q n) := by
    exact (hχc n).mul (hφ₂.comp_continuous (continuous_const.max continuous_id)
      (fun z => (one_div_pos.mpr (hN n)).trans_le (le_max_left _ z)))
  have hQhi (n : ℕ) (z : ℝ) (hz : 2 * N n ≤ z) : Q n z = 0 := by
    rw [hQ, hχhigh n hz, zero_mul]
  have hQneg (n : ℕ) (z : ℝ) (hz : 0 < z) : Q n z ≤ 0 := by
    rw [hQ]
    exact mul_nonpos_of_nonneg_of_nonpos (hχ n z).1 (hφneg z hz)
  choose U D K C hC hLip hU hU₀ hU₁ hD hU₂ using
    fun n => bounded_primitive (hQc n) (mul_nonneg zero_le_two (hN n).le) (hQhi n)
  let B (n : ℕ) := φ₁ 1 - D n 1
  let A (n : ℕ) := φ 1 - U n 1 - B n
  let G (n : ℕ) (z : ℝ) := U n z + (A n + B n * z)
  let G₁ (n : ℕ) (z : ℝ) := D n z + B n
  have hG₁ (n : ℕ) (z : ℝ) (hz : 0 < z) : HasDerivAt (G n) (G₁ n z) z := by
    simpa only [G, G₁, mul_one, id_eq, ← Pi.add_def] using
      (hU₁ n z hz).add (((hasDerivAt_id z).const_mul (B n)).const_add (A n))
  have hG₂ (n : ℕ) (z : ℝ) : HasDerivAt (G₁ n) (Q n z) z := (hD n z).add_const _
  have hG1 (n : ℕ) : G n 1 = φ 1 := by dsimp only [G, A]; ring
  have hG'1 (n : ℕ) : G₁ n 1 = φ₁ 1 := by dsimp only [G₁, B]; ring
  have hLo (n : ℕ) (z : ℝ) (hz : 0 < z) : φ z ≤ G n z := by
    have hh := tangent_le_of_second_nonneg (convex_Ioi (0 : ℝ))
      (fun x hx => (hG₁ n x hx).sub (h₁ x hx)) (fun x hx => (hG₂ n x).sub (h₂ x hx))
      (fun x hx => by
        rw [hQ]
        exact sub_nonneg.mpr (le_mul_of_le_one_left (hφneg x hx) (hχ n x).2))
      (x := 1) (y := z) one_pos hz
    simp only [Pi.sub_apply, hG1, hG'1, sub_self, zero_mul, add_zero, sub_nonneg] at hh
    exact hh
  refine ⟨U, D, Q, K, C, A, B,
    fun n => ⟨hC n, hLip n, hU n, hU₀ n, hU₁ n, fun z _ => hD n z, hQneg n, hU₂ n⟩,
    ?_, ?_⟩
  · intro n z hz
    refine ⟨hLo n z hz, ?_⟩
    simpa only [hG1, hG'1, φ₁] using
      tangent_ge_of_second_nonpos (convex_Ioi (0 : ℝ))
        (hG₁ n) (fun x _ => hG₂ n x) (hQneg n) (x := 1) (y := z) one_pos hz
  · intro z hz
    obtain ⟨m, hm⟩ := exists_nat_gt (max z (2 / z))
    filter_upwards [eventually_ge_atTop m] with n hn
    have hmn : (m : ℝ) ≤ n := by exact_mod_cast hn
    have hl : 0 < 2 / N n := div_pos zero_lt_two (hN n)
    have h1 : (1 : ℝ) ∈ Icc (2 / N n) (N n) := by
      have hh : 2 ≤ N n := by dsimp only [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ⟨(div_le_one (hN n)).mpr hh, by linarith⟩
    have hz' : z ∈ Icc (2 / N n) (N n) := by
      have hN' : (m : ℝ) ≤ N n := by dsimp only [N]; linarith
      refine ⟨(div_le_iff₀ (hN n)).mpr ?_, (le_max_left _ _).trans (hm.le.trans hN')⟩
      exact (div_le_iff₀ hz).mp ((le_max_right _ _).trans (hm.le.trans hN')) |>.trans_eq (mul_comm _ _)
    have hh := tangent_ge_of_second_nonpos (convex_Icc (2 / N n) (N n))
      (fun x hx => (hG₁ n x (hl.trans_le hx.1)).sub (h₁ x (hl.trans_le hx.1)))
      (fun x hx => (hG₂ n x).sub (h₂ x (hl.trans_le hx.1)))
      (fun x hx => by rw [hQ, hχone n hx, one_mul, sub_self])
      h1 hz'
    simp only [Pi.sub_apply, hG1, hG'1, sub_self, zero_mul, add_zero, sub_nonpos] at hh
    exact le_antisymm hh (hLo n z hz)

end KPZ.PeriodicComparison
