module

public import Phi44.Statements.S7.ReferenceZ4
public import Phi44.Statements.S8a.ReferenceZ4
import Phi44.Proofs.S8a.Z4Totals.Series
import Phi44.Proofs.S8a.Z4Totals.ZeroMode
import Phi44.Proofs.S7.RefZ4Limit.Geometry
import Mathlib.Analysis.Complex.Exponential

/-!
# Kernel totals and weighted summability

The stiffness total follows by differentiating the constant mode on the
stiffness interval. Exponential decay also gives the second-moment sums
of both differentiated kernels (paper lines 1746, 1752 and 1758).
-/

namespace Phi44.Proofs.Z4Totals

public theorem stiffness_total (h : ReferenceKernels.fourierSeries.Stmt)
    {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b) (m : ℕ) {ν t C c : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hc : 0 < c)
    (hd : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ x : Site,
      DifferentiableAt ℝ (fun v => refInvZ4 b m v t x) u)
    (hdec : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ x : Site,
      |refInvDerivNuZ4 b m u t x| ≤ C * Real.exp (-c * siteNorm x)) :
    HasSum (refInvDerivNuZ4 b m ν t) 0 := by
  let B (x : Site) := C * Real.exp (-c * siteNorm x)
  have hB : Summable B := ((refZ4_exp_summable hc 0).mul_left C).congr
    fun x => by simp only [B, sub_zero]
  have hsum (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) 2) :=
    (inverse_mass_totals h hb ho m hu ht).1
  have hh := hasDerivWithinAt_tsum_on_convex
    (f := fun x u => refInvZ4 b m u t x)
    (f' := fun x u => refInvDerivNuZ4 b m u t x)
    (convex_Icc _ _) hν hB (fun u hu => (hsum u hu).summable)
    (fun x u hu => (hd u hu x).hasDerivAt.hasDerivWithinAt)
    (fun x u hu => by simpa only [Real.norm_eq_abs, B] using hdec u hu x)
  have hz : HasDerivWithinAt (fun u => ∑' x, refInvZ4 b m u t x) 0
      (Set.Icc (1 / 2 : ℝ) 2) ν :=
    (hasDerivWithinAt_const ν _ (t * (1 + t * tau b m)⁻¹)).congr
      (fun u hu => (hsum u hu).tsum_eq) (hsum ν hν).tsum_eq
  have hu : UniqueDiffWithinAt ℝ (Set.Icc (1 / 2 : ℝ) 2) ν :=
    uniqueDiffOn_Icc (by norm_num) ν hν
  have he := (hh.derivWithin hu).symm.trans (hz.derivWithin hu)
  have hS : Summable (refInvDerivNuZ4 b m ν t) := hB.of_norm_bounded fun x => by
    simpa only [Real.norm_eq_abs, B] using hdec ν hν x
  simpa only [he] using hS.hasSum

public theorem weighted_exp_bound {c : ℝ} (hc : 0 < c) (x : Site) :
    (x 0 : ℝ) ^ 2 * Real.exp (-c * siteNorm x) ≤
      (8 / c ^ 2) * Real.exp (-(c / 2) * siteNorm x) := by
  have hp := Real.pow_div_factorial_le_exp (c / 2 * siteNorm x)
    (mul_nonneg (by positivity : 0 ≤ c / 2) (refZ4_siteNorm_nonneg x)) 2
  norm_num [Nat.factorial] at hp
  have hs : (x 0 : ℝ) ^ 2 ≤ siteNorm x ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (refZ4_abs_le_siteNorm x 0) 2
  have hab : siteNorm x ^ 2 ≤ (8 / c ^ 2) * Real.exp (c / 2 * siteNorm x) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hc)]
    nlinarith only [hp]
  calc
    _ ≤ ((8 / c ^ 2) * Real.exp (c / 2 * siteNorm x)) * Real.exp (-c * siteNorm x) :=
      mul_le_mul_of_nonneg_right (hs.trans hab) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

public theorem weighted_summable {K : Site → ℝ} {C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) (hK : ∀ x, |K x| ≤ C * Real.exp (-c * siteNorm x)) :
    Summable fun x => (x 0 : ℝ) ^ 2 * K x := by
  have hS := (refZ4_exp_summable (half_pos hc) 0).mul_left (C * (8 / c ^ 2))
  refine hS.of_norm_bounded fun x => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), sub_zero]
  calc
    _ ≤ (x 0 : ℝ) ^ 2 * (C * Real.exp (-c * siteNorm x)) :=
      mul_le_mul_of_nonneg_left (hK x) (sq_nonneg _)
    _ = C * ((x 0 : ℝ) ^ 2 * Real.exp (-c * siteNorm x)) := by ring
    _ ≤ C * ((8 / c ^ 2) * Real.exp (-(c / 2) * siteNorm x)) :=
      mul_le_mul_of_nonneg_left (weighted_exp_bound hc x) hC
    _ = _ := by ring

end Phi44.Proofs.Z4Totals
