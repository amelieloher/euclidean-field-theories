module

public import SigmaModel.Defs.Compact.Tests
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One valid choice of tests (P2:L891–909)

Cutoff profiles and one valid choice of the local parameters, with an explicit wall. The
construction of the wall is that of `Proofs/Stiff/NinthDerivative/Data.lean`
(a counterexample file which has since left the tree).
-/

@[expose] public section

open scoped ContDiff Topology
open Set MeasureTheory

namespace SigmaModel.RegularChartIdentity.Degenerate

open SigmaModel.Compact

noncomputable section

/-- A smooth cutoff profile between two radii. -/
def profile (a b : ℝ) (h : a < b) : PassProfile a b where
  f t := Real.smoothTransition ((b - t) / (b - a))
  smooth := Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  anti x y hxy := Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (by linarith))
  one t ht := Real.smoothTransition.one_of_one_le
    ((one_le_div (by linarith)).2 (by linarith))
  zero t ht := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  bounds _ := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The chart radius. -/
def τ₁ : ℝ := 1 / 200
/-- The noise radius. -/
def σ₁ : ℝ := τ₁ / 10
/-- The cap of the wall. -/
def cap : ℝ := 2 * σ₁ ^ 2

theorem sigma_pos : 0 < σ₁ := by norm_num [σ₁, τ₁]

/-- The second derivative of the wall. -/
def g₂ (r : ℝ) : ℝ :=
  if r < cap then
    Real.smoothTransition ((r - σ₁ ^ 2 / 2) / (σ₁ ^ 2 / 2)) * (2 / (cap - r) ^ 3)
  else 0

/-- The first derivative of the wall. -/
def g₁ (u : ℝ) : ℝ := ∫ r in (0 : ℝ)..u, g₂ r

/-- The wall. -/
def wallFun (u : ℝ) : ℝ := ∫ r in (0 : ℝ)..u, g₁ r

private theorem g2_smooth : ContDiffOn ℝ (⊤ : ℕ∞) g₂ (Iio cap) := by
  have h : ContDiffOn ℝ (⊤ : ℕ∞) (fun r =>
      Real.smoothTransition ((r - σ₁ ^ 2 / 2) / (σ₁ ^ 2 / 2)) * (2 / (cap - r) ^ 3))
      (Iio cap) := by
    refine ContDiffOn.mul ?_ ?_
    · exact (Real.smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const _)).contDiffOn
    · refine contDiffOn_const.div ((contDiffOn_const.sub contDiffOn_id).pow 3) fun r hr => ?_
      exact pow_ne_zero _ (sub_pos.2 hr).ne'
  exact h.congr fun r hr => ite_eq_left hr

private theorem g2_nonneg (r : ℝ) : 0 ≤ g₂ r := by
  unfold g₂
  split_ifs with h
  · have h1 : 0 < cap - r := sub_pos.2 h
    exact mul_nonneg (Real.smoothTransition.nonneg _) (by positivity)
  · exact le_rfl

private theorem g2_zero {r : ℝ} (h : r ≤ σ₁ ^ 2 / 2) : g₂ r = 0 := by
  have hs := sigma_pos
  unfold g₂
  split_ifs
  · rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  · rfl

private theorem cap_pos : 0 < cap := by
  have h := sigma_pos
  unfold cap
  positivity

private theorem uIcc_below {a u : ℝ} (ha : a < cap) (hu : u < cap) : uIcc a u ⊆ Iio cap :=
  fun _ hr => hr.2.trans_lt (max_lt ha hu)

private theorem primitive {f : ℝ → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Iio cap)) :
    (∀ u < cap, HasDerivAt (fun u => ∫ r in (0 : ℝ)..u, f r) (f u) u) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun u => ∫ r in (0 : ℝ)..u, f r) (Iio cap) := by
  have hd : ∀ u < cap, HasDerivAt (fun u => ∫ r in (0 : ℝ)..u, f r) (f u) u := by
    intro u hu
    refine intervalIntegral.integral_hasDerivAt_right
      (hf.continuousOn.mono (uIcc_below cap_pos hu)).intervalIntegrable
      (hf.continuousOn.stronglyMeasurableAtFilter isOpen_Iio u hu)
      (hf.continuousOn.continuousAt (isOpen_Iio.mem_nhds hu))
  refine ⟨hd, ?_⟩
  refine (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Iio).2
    ⟨fun u hu => (hd u hu).differentiableAt.differentiableWithinAt, ?_⟩
  exact hf.congr fun u hu => (hd u hu).deriv

private theorem g1_deriv {u : ℝ} (hu : u < cap) : HasDerivAt g₁ (g₂ u) u :=
  (primitive g2_smooth).1 u hu

private theorem g1_smooth : ContDiffOn ℝ (⊤ : ℕ∞) g₁ (Iio cap) := (primitive g2_smooth).2

private theorem wall_deriv {u : ℝ} (hu : u < cap) : HasDerivAt wallFun (g₁ u) u :=
  (primitive g1_smooth).1 u hu

private theorem wall_smooth : ContDiffOn ℝ (⊤ : ℕ∞) wallFun (Iio cap) :=
  (primitive g1_smooth).2

private theorem g1_zero {u : ℝ} (h : u ≤ σ₁ ^ 2 / 2) : g₁ u = 0 := by
  have hs : (0 : ℝ) ≤ σ₁ ^ 2 / 2 := by positivity
  unfold g₁
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
  · simp
  · intro r hr
    exact g2_zero (hr.2.trans (max_le hs h))

private theorem g1_nonneg (u : ℝ) : 0 ≤ g₁ u := by
  rcases le_total 0 u with h | h
  · exact intervalIntegral.integral_nonneg h fun r _ => g2_nonneg r
  · rw [g1_zero (h.trans (by positivity))]

private theorem wall_zero {u : ℝ} (h : u ≤ σ₁ ^ 2 / 2) : wallFun u = 0 := by
  have hs : (0 : ℝ) ≤ σ₁ ^ 2 / 2 := by positivity
  unfold wallFun
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
  · simp
  · intro r hr
    exact g1_zero (hr.2.trans (max_le hs h))

private theorem sq_lt_cap : σ₁ ^ 2 < cap := by
  have h : 0 < σ₁ ^ 2 := pow_pos sigma_pos 2
  unfold cap
  linarith

private theorem wall_pole : ∃ c₁ c₂ : ℝ, ∀ u ∈ Ioo (σ₁ ^ 2) cap,
    wallFun u = (cap - u)⁻¹ + c₁ * u + c₂ := by
  set K := ((cap - σ₁ ^ 2) ^ 2)⁻¹ with hK
  set c₁ := g₁ (σ₁ ^ 2) - K with hc₁
  refine ⟨c₁, wallFun (σ₁ ^ 2) - c₁ * σ₁ ^ 2 - (cap - σ₁ ^ 2)⁻¹, fun u hu => ?_⟩
  have hs : 0 < σ₁ ^ 2 := pow_pos sigma_pos 2
  have hmem : ∀ r ∈ uIcc (σ₁ ^ 2) u, σ₁ ^ 2 ≤ r ∧ r < cap := by
    intro r hr
    rw [uIcc_of_le hu.1.le] at hr
    exact ⟨hr.1, hr.2.trans_lt hu.2⟩
  have hsub (r : ℝ) (hr : r < cap) : HasDerivAt (fun r => cap - r) (-1) r :=
    (hasDerivAt_id r).const_sub cap
  have h1 (v : ℝ) (hv : v ∈ uIcc (σ₁ ^ 2) u) : g₁ v = c₁ + ((cap - v) ^ 2)⁻¹ := by
    have hv' := hmem v hv
    have hsubset : uIcc (σ₁ ^ 2) v ⊆ uIcc (σ₁ ^ 2) u := uIcc_subset_uIcc_left hv
    have hcont : ContinuousOn g₂ (uIcc (σ₁ ^ 2) v) :=
      g2_smooth.continuousOn.mono fun r hr => (hmem r (hsubset hr)).2
    have h2 : ∫ r in (σ₁ ^ 2)..v, g₂ r = g₁ v - g₁ (σ₁ ^ 2) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr => g1_deriv (hmem r (hsubset hr)).2) hcont.intervalIntegrable
    have h3 : ∫ r in (σ₁ ^ 2)..v, g₂ r = ((cap - v) ^ 2)⁻¹ - K := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => ((cap - r) ^ 2)⁻¹)
        (fun r hr => ?_) hcont.intervalIntegrable
      have hr' := hmem r (hsubset hr)
      have hne : cap - r ≠ 0 := (sub_pos.2 hr'.2).ne'
      have hg : g₂ r = 2 / (cap - r) ^ 3 := by
        unfold g₂
        rw [ite_eq_left hr'.2, Real.smoothTransition.one_of_one_le, one_mul]
        rw [one_le_div (by positivity)]
        linarith [hr'.1]
      rw [hg]
      refine (((hsub r hr'.2).fun_pow 2).fun_inv (pow_ne_zero 2 hne)).congr_deriv ?_
      field_simp
      ring
    rw [hc₁]
    linarith
  have h4 : ∫ r in (σ₁ ^ 2)..u, g₁ r = wallFun u - wallFun (σ₁ ^ 2) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr => wall_deriv (hmem r hr).2)
      (g1_smooth.continuousOn.mono fun r hr => (hmem r hr).2).intervalIntegrable
  have h5 : ∫ r in (σ₁ ^ 2)..u, g₁ r =
      (c₁ * u + (cap - u)⁻¹) - (c₁ * σ₁ ^ 2 + (cap - σ₁ ^ 2)⁻¹) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r => c₁ * r + (cap - r)⁻¹) (fun r hr => ?_)
      (g1_smooth.continuousOn.mono fun r hr => (hmem r hr).2).intervalIntegrable
    have hr' := hmem r hr
    have hne : cap - r ≠ 0 := (sub_pos.2 hr'.2).ne'
    rw [h1 r hr]
    refine (((hasDerivAt_id r).const_mul c₁).add ((hsub r hr'.2).fun_inv hne)).congr_deriv ?_
    rw [mul_one, neg_neg, one_div]
  linarith

/-- One valid choice of the local parameters. -/
def tests : Tests where
  penProfile := profile 1 2 (by norm_num)
  h := 1
  kpen := 1
  ζ := 1
  τ := τ₁
  ν₀ := 1
  T := 1
  rate := 1 / 2
  σ := σ₁
  rcut := 1
  ε := 1
  mesh := 1
  δ := (1 / 1000) ^ 2
  chordCut := profile 1 (2 * 1) (by norm_num)
  cut := profile 1 2 (by norm_num)
  noiseCut := profile 1 (2 * 1) (by norm_num)
  wall := wallFun

theorem tests_valid : tests.Valid := by
  have hs := sigma_pos
  refine ⟨one_pos, one_pos, one_pos, le_rfl, by norm_num [tests, τ₁], by norm_num [tests, τ₁],
    one_pos, one_pos, by norm_num [tests], by norm_num [tests], hs, one_pos, one_pos,
    by norm_num [tests], wall_smooth, ?_, ?_, fun u hu => wall_zero hu, ?_⟩
  · refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g₁) (convex_Iio cap)
      wall_smooth.continuousOn ?_ fun u _ => g1_nonneg u
    intro u hu
    rw [interior_Iio] at hu
    exact (wall_deriv hu).hasDerivWithinAt
  · have hm : MonotoneOn g₁ (Iio cap) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g₂) (convex_Iio cap)
        g1_smooth.continuousOn ?_ fun u _ => g2_nonneg u
      intro u hu
      rw [interior_Iio] at hu
      exact (g1_deriv hu).hasDerivWithinAt
    change ConvexOn ℝ (Iio cap) wallFun
    refine MonotoneOn.convexOn_of_deriv (convex_Iio cap) wall_smooth.continuousOn ?_ ?_
    · rw [interior_Iio]
      exact fun u hu => (wall_deriv hu).differentiableAt.differentiableWithinAt
    · rw [interior_Iio]
      exact hm.congr fun u hu => (wall_deriv hu).deriv.symm
  · obtain ⟨c₁, c₂, h⟩ := wall_pole
    exact ⟨σ₁ ^ 2, sq_lt_cap, c₁, c₂, h⟩

end

end SigmaModel.RegularChartIdentity.Degenerate
