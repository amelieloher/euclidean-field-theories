module

public import Phi44.Statements.S7.ReferenceZ4
public import Phi44.Defs.S8a.StepObjects
public import Phi44.Defs.S8a.StepObjectsZ4
import Phi44.Proofs.S7.RefZ4Limit.Geometry
import Phi44.Proofs.S7.RefZ4Limit.Periodize
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Differentiating the periodisation of the reference precision

The difference quotients are dominated on the closed stiffness interval, including
at either endpoint. This justifies the periodisation used in paper line 1752.
-/

open Filter Topology
open scoped Matrix

namespace Phi44.Proofs.Totals

private theorem tsum_deriv_Icc {ι : Type*} {a b x : ℝ} (hab : a < b)
    (hx : x ∈ Set.Icc a b) {f : ι → ℝ → ℝ} {g : ℝ → ℝ} {u : ι → ℝ} {d : ℝ}
    (hu : Summable u)
    (hf : ∀ y ∈ Set.Icc a b, HasSum (fun i => f i y) (g y))
    (hd : ∀ i y, y ∈ Set.Icc a b → DifferentiableAt ℝ (f i) y)
    (hbound : ∀ i y, y ∈ Set.Icc a b → ‖deriv (f i) y‖ ≤ u i)
    (hg : HasDerivAt g d x) :
    HasSum (fun i => deriv (f i) x) d := by
  let s := Set.Icc a b
  have hsu : Summable (fun i => deriv (f i) x) :=
    hu.of_norm_bounded (fun i => hbound i x hx)
  suffices heq : d = ∑' i, deriv (f i) x by
    exact heq ▸ hsu.hasSum
  have hgd := hasDerivWithinAt_iff_tendsto_slope.mp (hg.hasDerivWithinAt (s := s))
  have hst : Tendsto (fun y => ∑' i, slope (f i) x y) (𝓝[s \ {x}] x)
      (𝓝 (∑' i, deriv (f i) x)) := by
    apply tendsto_tsum_of_dominated_convergence hu
    · intro i
      exact hasDerivWithinAt_iff_tendsto_slope.mp ((hd i x hx).hasDerivAt.hasDerivWithinAt)
    · filter_upwards [self_mem_nhdsWithin] with y hy i
      have hyx : y ≠ x := hy.2
      have h := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
        (hd i) (hbound i) hx hy.1
      rw [slope_def_field, norm_div]
      exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hyx))).2 (by
        simpa only [mul_comm] using h)
  have he : (fun y => ∑' i, slope (f i) x y) =ᶠ[𝓝[s \ {x}] x] slope g x := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [slope_def_field, div_eq_mul_inv]
    rw [tsum_mul_right, (hf y hy.1).summable.tsum_sub (hf x hx).summable,
      (hf y hy.1).tsum_eq, (hf x hx).tsum_eq]
  have : NeBot (𝓝[s \ {x}] x) := by
    simpa only [accPt_principal_iff_nhdsWithin] using ((uniqueDiffOn_Icc hab) x hx).accPt
  exact tendsto_nhds_unique hgd (hst.congr' he)

/-- Derivative of the precision periodisation in stiffness. -/
public theorem precision_nu_hasSum
    (hlim : ReferenceZ4.limit.Stmt) {c C : ℝ} (hc : 0 < c)
    {b N : ℕ} [NeZero b] [NeZero N] (hb : 3 ≤ b) (ho : Odd b) (hN : Even N)
    (m : ℕ) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hd : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ z : Site,
      DifferentiableAt ℝ (fun u' => refInvZ4 b m u' t z) u ∧
        |refInvDerivNuZ4 b m u t z| ≤ C * Real.exp (-c * siteNorm z))
    (x y : TorusSite N)
    (hg : DifferentiableAt ℝ (fun u => (refCov b m N u t)⁻¹ x y) ν) :
    HasSum (fun v : Site => refInvDerivNuZ4 b m ν t (torusLift x - torusLift y + (N : ℤ) • v))
      (refInvDerivNu b m N ν t x y) := by
  let z : Site := torusLift x - torusLift y
  have hs : Summable (fun v : Site => C * Real.exp (-c * siteNorm (z + (N : ℤ) • v))) := by
    have hexp : Summable (fun w : Site => Real.exp (-c * siteNorm w)) := by
      simpa only [sub_zero] using refZ4_exp_summable hc (0 : Site)
    exact (hexp.mul_left C).comp_injective (refZ4_period_injective N z)
  exact tsum_deriv_Icc (by norm_num) hν hs
    (fun u hu => ((hlim b hb ho m u hu).2.1 N hN t ht).2.1 x y)
    (fun i u hu => (hd u hu _).1)
    (fun i u hu => by simpa only [Real.norm_eq_abs, refInvDerivNuZ4, z] using (hd u hu _).2)
    hg.hasDerivAt

private theorem precision_nu_even (b m : ℕ) [NeZero b] (ν t : ℝ) (z : Site) :
    refInvDerivNuZ4 b m ν t (-z) = refInvDerivNuZ4 b m ν t z := by
  unfold refInvDerivNuZ4
  congr 1
  funext u
  simp only [refInvZ4, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, Real.cos_neg]

/-- At the origin one can use positive lifts in the derivative periodisation. -/
public theorem precision_nu_row_hasSum
    (hlim : ReferenceZ4.limit.Stmt) {c C : ℝ} (hc : 0 < c)
    {b N : ℕ} [NeZero b] [NeZero N] (hb : 3 ≤ b) (ho : Odd b) (hN : Even N)
    (m : ℕ) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hd : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ z : Site,
      DifferentiableAt ℝ (fun u' => refInvZ4 b m u' t z) u ∧
        |refInvDerivNuZ4 b m u t z| ≤ C * Real.exp (-c * siteNorm z))
    (y : TorusSite N)
    (hg : DifferentiableAt ℝ (fun u => (refCov b m N u t)⁻¹ 0 y) ν) :
    HasSum (fun v : Site => refInvDerivNuZ4 b m ν t (torusLift y + (N : ℤ) • v))
      (refInvDerivNu b m N ν t 0 y) := by
  have H := precision_nu_hasSum hlim hc hb ho hN m hν ht hd 0 y hg
  rw [← (Equiv.neg Site).hasSum_iff] at H
  have hl : torusLift (0 : TorusSite N) = 0 := by
    funext j
    simp [torusLift]
  change HasSum (fun v : Site => refInvDerivNuZ4 b m ν t
    (torusLift (0 : TorusSite N) - torusLift y + (N : ℤ) • (-v))) _ at H
  simpa only [hl, zero_sub, smul_neg, ← neg_add, precision_nu_even] using H

/-- Absorb the quadratic weight in half the exponential decay. -/
public theorem sq_mul_exp_le {c R : ℝ} (hc : 0 < c) (hR : 0 ≤ R) :
    R ^ 2 * Real.exp (-c * R) ≤ (8 / c ^ 2) * Real.exp (-(c / 2) * R) := by
  have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ (c / 2) * R by positivity)
  have hquad : R ^ 2 ≤ (8 / c ^ 2) * Real.exp ((c / 2) * R) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hc)]
    nlinarith only [h, mul_nonneg (show 0 ≤ c / 2 by positivity) hR]
  calc
    _ ≤ ((8 / c ^ 2) * Real.exp ((c / 2) * R)) * Real.exp (-c * R) :=
      mul_le_mul_of_nonneg_right hquad (Real.exp_nonneg _)
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

private def reduce (N : ℕ) (z : Site) : TorusSite N := fun j => (z j : ZMod N)

private theorem firstCoordSq_reduce_le {N : ℕ} [NeZero N] (z : Site) :
    firstCoordSq (reduce N z) ≤ (z 0 : ℝ) ^ 2 :=
  firstCoordSq_le _ (z 0) rfl

private theorem reduced_weight_eq {N : ℕ} [NeZero N] (z : Site)
    (hz : siteNorm z < (N : ℝ) / 2) :
    firstCoordSq (reduce N z) = (z 0 : ℝ) ^ 2 := by
  have hl : torusLift (reduce N z) = z := by
    funext k
    refine (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, ?_⟩
    have hk := (refZ4_abs_le_siteNorm z k).trans_lt hz
    have hk' : 2 * |z k| < N := by
      exact_mod_cast (show 2 * |(z k : ℝ)| < N by linarith)
    have h₁ := neg_abs_le (z k)
    have h₂ := le_abs_self (z k)
    constructor <;> linarith
  exact congrArg (fun w : Site => (w 0 : ℝ) ^ 2) hl

/-- A periodised second moment has an exponentially small error from shortest lifts. -/
public theorem secondMoment_periodized_le {N : ℕ} [NeZero N] {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (K : Site → ℝ) (F : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hK : ∀ z, |K z| ≤ C * Real.exp (-c * siteNorm z))
    (hF : ∀ y, HasSum (fun v : Site => K (torusLift y + (N : ℤ) • v)) (F 0 y)) :
    |secondMoment F - secondMomentZ4 K| ≤
      (C * (8 / c ^ 2) * ∑' z : Site, Real.exp (-(c / 4) * siteNorm z)) *
        Real.exp (-(c / 8) * N) := by
  let W : Site → ℝ := fun z => firstCoordSq (reduce N z)
  have hw (z : Site) : 0 ≤ W z := sq_nonneg _
  have hsq (z : Site) : (z 0 : ℝ) ^ 2 ≤ siteNorm z ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (refZ4_abs_le_siteNorm z 0) 2
  have hexp (r : ℝ) (hr : 0 < r) : Summable (fun z : Site => Real.exp (-r * siteNorm z)) := by
    simpa only [sub_zero] using refZ4_exp_summable hr (0 : Site)
  have hmajor (z : Site) :
      (z 0 : ℝ) ^ 2 * |K z| ≤ (C * (8 / c ^ 2)) * Real.exp (-(c / 2) * siteNorm z) := by
    calc
      _ ≤ siteNorm z ^ 2 * (C * Real.exp (-c * siteNorm z)) :=
        mul_le_mul (hsq z) (hK z) (abs_nonneg _) (sq_nonneg _)
      _ = C * (siteNorm z ^ 2 * Real.exp (-c * siteNorm z)) := by ring
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (sq_mul_exp_le hc (refZ4_siteNorm_nonneg z)) hC
  have hsum₂ : Summable (fun z : Site => (z 0 : ℝ) ^ 2 * K z) :=
    ((hexp (c / 2) (by positivity)).mul_left (C * (8 / c ^ 2))).of_norm_bounded
      (fun z => by simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (z 0 : ℝ))] using hmajor z)
  have hsum₁ : Summable (fun z : Site => W z * K z) :=
    ((hexp (c / 2) (by positivity)).mul_left (C * (8 / c ^ 2))).of_norm_bounded (fun z => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw z)]
      exact (mul_le_mul_of_nonneg_right (firstCoordSq_reduce_le z) (abs_nonneg _)).trans (hmajor z))
  have hreduce (y : TorusSite N) (v : Site) : reduce N (torusLift y + (N : ℤ) • v) = y := by
    funext j
    simp only [reduce, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero, torusLift, ZMod.coe_valMinAbs]
  have hmoment : secondMoment F = ∑' z : Site, W z * K z := by
    rw [← refZ4_tsum_tile (M := N) _ hsum₁]
    unfold secondMoment
    apply Finset.sum_congr rfl
    intro y _
    simp only [W, hreduce, tsum_mul_left, (hF y).tsum_eq]
  let B : Site → ℝ := fun z =>
    (C * (8 / c ^ 2)) * Real.exp (-(c / 4) * siteNorm z) * Real.exp (-(c / 8) * N)
  have hB : Summable B :=
    ((hexp (c / 4) (by positivity)).mul_left (C * (8 / c ^ 2))).mul_right _
  rw [hmoment, secondMomentZ4, ← hsum₁.tsum_sub hsum₂, ← tsum_mul_left, ← tsum_mul_right]
  have hnorm := (hsum₁.sub hsum₂).abs
  have hnorm' : |∑' z : Site, (W z * K z - (z 0 : ℝ) ^ 2 * K z)| ≤
      ∑' z : Site, |W z * K z - (z 0 : ℝ) ^ 2 * K z| := by
    simpa only [Real.norm_eq_abs] using
      norm_tsum_le_tsum_norm (f := fun z => W z * K z - (z 0 : ℝ) ^ 2 * K z)
        (by simpa only [Real.norm_eq_abs] using hnorm)
  refine hnorm'.trans (hnorm.tsum_le_tsum (fun z => ?_) hB)
  by_cases hz : siteNorm z < (N : ℝ) / 2
  · have he : W z = (z 0 : ℝ) ^ 2 := reduced_weight_eq z hz
    rw [he, sub_self, abs_zero]
    positivity
  · have hsmall : Real.exp (-(c / 4) * siteNorm z) ≤ Real.exp (-(c / 8) * N) := by
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left (le_of_not_gt hz) (show 0 ≤ c / 4 by positivity)
      linarith only [hh]
    rw [← sub_mul, abs_mul, abs_of_nonpos (sub_nonpos.mpr (firstCoordSq_reduce_le z)), neg_sub]
    calc
      _ ≤ (z 0 : ℝ) ^ 2 * |K z| :=
        mul_le_mul_of_nonneg_right (sub_le_self _ (hw z)) (abs_nonneg _)
      _ ≤ _ := (hmajor z).trans (by
        rw [show -(c / 2) * siteNorm z = -(c / 4) * siteNorm z + -(c / 4) * siteNorm z by ring,
          Real.exp_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hsmall (by positivity))

/-- The torus row sum of a periodised kernel is its lattice sum. -/
public theorem matrixTotal_periodized {N : ℕ} [NeZero N] (K : Site → ℝ)
    (F : Matrix (TorusSite N) (TorusSite N) ℝ) (hK : Summable K)
    (hF : ∀ y, HasSum (fun v : Site => K (torusLift y + (N : ℤ) • v)) (F 0 y)) :
    matrixTotal F = ∑' z : Site, K z := by
  rw [← refZ4_tsum_tile (M := N) K hK]
  exact Finset.sum_congr rfl fun y _ => (hF y).tsum_eq.symm

/-- The torus row sum also agrees with the lattice sum when the lifts are negated. -/
public theorem matrixTotal_periodized_neg {N : ℕ} [NeZero N] (K : Site → ℝ)
    (F : Matrix (TorusSite N) (TorusSite N) ℝ) (hK : Summable K)
    (hF : ∀ y, HasSum (fun v : Site => K (torusLift (0 : TorusSite N) - torusLift y + (N : ℤ) • v)) (F 0 y)) :
    matrixTotal F = ∑' z : Site, K z := by
  have hl : torusLift (0 : TorusSite N) = 0 := by
    funext j
    simp [torusLift]
  have hK' : Summable (fun z : Site => K (-z)) := (Equiv.neg Site).summable_iff.mpr hK
  calc
    _ = ∑' z : Site, K (-z) := matrixTotal_periodized _ _ hK' fun y => by
      have hh := ((Equiv.neg Site).hasSum_iff).mpr (hF y)
      change HasSum (fun v : Site => K (torusLift (0 : TorusSite N) - torusLift y + (N : ℤ) • (-v))) _ at hh
      simpa only [hl, zero_sub, smul_neg, ← neg_add] using hh
    _ = _ := (Equiv.neg Site).tsum_eq K

end Phi44.Proofs.Totals
