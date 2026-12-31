module

public import Phi44.Proofs.S8a.JContract2.Axis
public import Phi44.Proofs.S8a.JContract2.Lattice
import Phi44.Proofs.S8a.JContract2.Taylor
import Phi44.Proofs.S7.RefZ4Kernels.Volume
import Phi44.Proofs.S7.RefZ4Limit.Periodize
import Phi44.Proofs.S8b.Coef.MomentSums
import Phi44.Proofs.S8b.Coef.PeriodizedSandwich

/-!
# Reading off the second moment

The lattice Fourier multiplier is sampled at the first positive axial
momentum on tori of unbounded even side. At fixed mass this difference
quotient gives the same second moment as the derivative in line 1999.
-/

open Matrix Finset Complex Filter
open scoped Matrix Topology

namespace Phi44.Proofs.JContract2

variable {b M N : ℕ} [NeZero b] [NeZero M] [NeZero N]

private theorem sample_periodization (K : Site → ℝ) (hK : Summable (fun z => |K z|))
    (G : TorusSite M → ℝ)
    (hG : ∀ y, HasSum (fun w : Site => K (torusLift y + (M : ℤ) • w)) (G y))
    (j : TorusSite M) :
    (∑' z : Site, K z * Real.cos (momentumDot (torusMomentum j) z)) =
      (∑ y : TorusSite M, (G y : ℂ) * formWave j y).re := by
  let f (z : Site) := K z * (siteWave (torusMomentum j) z).re
  have hre (z : Site) : (siteWave (torusMomentum j) z).re =
      Real.cos (momentumDot (torusMomentum j) z) := Complex.exp_ofReal_mul_I_re _
  have hf : Summable f := hK.of_norm_bounded fun z => by
    simp only [f, hre, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have he (y : TorusSite M) (w : Site) :
      f (torusLift y + (M : ℤ) • w) = K (torusLift y + (M : ℤ) • w) * (formWave j y).re := by
    dsimp only [f]
    rw [siteWave_reduce, coef_reduce_lift_period]
  simp only [Complex.re_sum, Complex.re_ofReal_mul]
  change (∑' z, K z * Real.cos (momentumDot (torusMomentum j) z)) = _
  calc
    _ = ∑' z, f z := tsum_congr fun z => by dsimp only [f]; rw [hre]
    _ = ∑ y : TorusSite M, ∑' w : Site, f (torusLift y + (M : ℤ) • w) :=
      (refZ4_tsum_tile f hf).symm
    _ = _ := sum_congr rfl fun y _ => ((hG y).mul_right _).congr_fun (he y) |>.tsum_eq

private noncomputable def axisTransform (K : Site → ℝ) (s : ℝ) : ℝ :=
  ∑' z : Site, K z * Real.cos (s * (z 0 : ℝ))

private theorem dot_axis (s : ℝ) (z : Site) : momentumDot (axis s) z = s * (z 0 : ℝ) := by
  simp only [momentumDot, axis, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]

private theorem coeff_at_zero (j : TorusSite M) : formWave j 0 = 1 := by
  simp only [formWave_char, Pi.zero_apply, mul_zero, sum_const_zero, AddChar.map_zero_eq_one]

private theorem sampled_axis (hv : ReferenceZ4.limit.Stmt)
    (h2 : GaussianReference.alias.Stmt) (h4 : ReferenceChain.Stmt)
    (h6 : TorusFourier.Stmt) (h7 : BlockAverage.adjointPlaneWave.Stmt)
    (hb : 3 ≤ b) (ho : Odd b) (hM : Even M) (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (F : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hJ : ∀ z, Summable (fun u => refJZ4 b m ν t u z))
    (hK : Summable (fun z => |liftKernel F z|))
    (hG : Summable (fun z => |latticeContraction b m ν t (liftKernel F) z|))
    (j : TorusSite M) (s : ℝ) (hj : torusMomentum j = axis s) :
    axisTransform (latticeContraction b m ν t (liftKernel F)) s =
      contractSymbol b m ν t F (axis s) := by
  let J := refJ b m M ν t
  let G := Jᵀ * liftPeriod (b * M) F * J
  have h := sample_periodization _ hG (G 0)
    (lattice_periodize hv hb ho hM m hν ht F hJ hK) j
  have hsym := congrFun (contract_symbol_wave h2 h4 h6 h7 hb ho hM m hν ht.1 F j) 0
  change (∑ y, (G 0 y : ℂ) * formWave j y) =
    (contractSymbol b m ν t F (torusMomentum j) : ℂ) * formWave j 0 at hsym
  rw [coeff_at_zero, mul_one] at hsym
  simpa only [hj, dot_axis, hsym, Complex.ofReal_re, axisTransform] using h

private theorem transform_taylor (K : Site → ℝ)
    (hK : Summable (fun z => |K z|))
    (hK₂ : Summable (fun z : Site => (z 0 : ℝ)^2 * K z))
    (hK₄ : Summable (fun z : Site => (z 0 : ℝ)^4 * |K z|)) (s : ℝ) :
    |axisTransform K s - axisTransform K 0 + (s^2 / 2) * secondMomentZ4 K| ≤
      (s^4 / 6) * ∑' z : Site, (z 0 : ℝ)^4 * |K z| := by
  let g (z : Site) := K z * (Real.cos (s * (z 0 : ℝ)) - 1 + (s * (z 0 : ℝ))^2 / 2)
  have hcos : Summable (fun z : Site => K z * Real.cos (s * (z 0 : ℝ))) :=
    hK.of_norm_bounded fun z => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hb (z : Site) : |g z| ≤ (s^4 / 6) * ((z 0 : ℝ)^4 * |K z|) := by
    dsimp only [g]
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (cos_fourth (s * (z 0 : ℝ))) (abs_nonneg _)).trans_eq ?_
    ring
  have hs := (hK₄.mul_left (s^4 / 6)).of_nonneg_of_le (fun _ => abs_nonneg _) hb
  have hK' : Summable K :=
    (show Summable (fun z => ‖K z‖) by simpa only [Real.norm_eq_abs] using hK).of_norm
  have he : (∑' z, g z) =
      axisTransform K s - axisTransform K 0 + (s^2 / 2) * secondMomentZ4 K := by
    unfold axisTransform secondMomentZ4
    simp only [zero_mul, Real.cos_zero, mul_one]
    rw [← hcos.tsum_sub hK', ← tsum_mul_left,
      ← (hcos.sub hK').tsum_add (hK₂.mul_left _)]
    exact tsum_congr fun z => by dsimp [g]; ring
  rw [← he, ← tsum_mul_left]
  have hnorm := norm_tsum_le_tsum_norm (f := g) (by simpa only [Real.norm_eq_abs] using hs)
  simp only [Real.norm_eq_abs] at hnorm
  exact hnorm.trans (hs.tsum_le_tsum hb (hK₄.mul_left _))

private theorem axial_limit
    (K : Site → ℝ) (hK : Summable (fun z => |K z|))
    (hK₂ : Summable (fun z : Site => (z 0 : ℝ)^2 * K z))
    (hK₄ : Summable (fun z : Site => (z 0 : ℝ)^4 * |K z|))
    (h0 : axisTransform K 0 = 0)
    (s : ℕ → ℝ) (hs : ∀ n, 0 < s n) (hlim : Tendsto s atTop (𝓝 0)) {D T : ℝ}
    (hbound : ∀ n, |axisTransform K (s n)| ≤ D * (s n)^2 * ((s n)^2 + ((s n)^2 + T)^2)) :
    |secondMomentZ4 K| ≤ 2 * D * T^2 := by
  let R := ∑' z : Site, (z 0 : ℝ)^4 * |K z|
  have H (n : ℕ) : |secondMomentZ4 K| ≤
      2 * (D * ((s n)^2 + ((s n)^2 + T)^2) + (s n)^2 * R / 6) := by
    have hh := transform_taylor K hK hK₂ hK₄ (s n)
    rw [h0, sub_zero] at hh
    have hab := abs_add_le (-(axisTransform K (s n)))
      (axisTransform K (s n) + (s n)^2 / 2 * secondMomentZ4 K)
    rw [← add_assoc, neg_add_cancel, zero_add, abs_neg, abs_mul,
      abs_of_nonneg (show 0 ≤ (s n)^2 / 2 by positivity)] at hab
    have hp : 0 < (s n)^2 := pow_pos (hs n) _
    apply le_of_mul_le_mul_left ?_ hp
    nlinarith only [hab, hh, hbound n]
  have htend : Tendsto (fun n => 2 * (D * ((s n)^2 + ((s n)^2 + T)^2) + (s n)^2 * R / 6))
      atTop (𝓝 (2 * D * T^2)) := by
    have hcont : Continuous (fun x : ℝ => 2 * (D * (x^2 + (x^2 + T)^2) + x^2 * R / 6)) := by fun_prop
    simpa only [Function.comp_def, zero_pow two_ne_zero, zero_add, zero_mul, zero_div, add_zero, mul_assoc]
      using hcont.continuousAt.tendsto.comp hlim
  exact ge_of_tendsto htend (Eventually.of_forall H)

private theorem grid_axis (n : ℕ) :
    torusMomentum (unitSite (0 : Fin 4) : TorusSite (RefZ4Volume.side n)) =
      axis (2 * Real.pi / RefZ4Volume.side n) := by
  classical
  have hside : 1 < RefZ4Volume.side n := by dsimp [RefZ4Volume.side]; omega
  have h1 : (1 : ZMod (RefZ4Volume.side n)).val = 1 := ZMod.val_one'' hside.ne'
  funext i
  simp only [torusMomentum, unitSite, Pi.single_apply, axis]
  split_ifs with h
  · rw [h1, Nat.cast_one, mul_one]
  · simp

/-- The second moment on the lattice, before the exponentially small wrapping error. -/
public theorem lattice_moment
    (hv : ReferenceZ4.limit.Stmt) (h2 : GaussianReference.alias.Stmt) (h4 : ReferenceChain.Stmt)
    (h6 : TorusFourier.Stmt) (h7 : BlockAverage.adjointPlaneWave.Stmt)
    (hb : 3 ≤ b) (ho : Odd b) (m : ℕ) {ν t C r ε : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hC : 0 ≤ C) (hr : 0 < r)
    (hcov : ∀ q ∈ momentumBox, refSymbol b m ν t q ≤ C / ((∑ i, q i ^ 2) + t))
    (F : Matrix (TorusSite N) (TorusSite N) ℝ) (hs : MatrixLatticeSymmetric F)
    (h0 : matrixTotal F = 0) (h2' : secondMoment F = 0)
    (hF : ∑ y, Real.exp (r * torusDist 0 y) * |F 0 y| ≤ ε)
    (hJ : ∀ z, Summable (fun u => refJZ4 b m ν t u z))
    (hK : Summable (fun z => |liftKernel F z|))
    {a A : ℝ} (ha : 0 < a)
    (hG : ∀ z, |latticeContraction b m ν t (liftKernel F) z| ≤ A * Real.exp (-a * siteNorm z)) :
    |secondMomentZ4 (latticeContraction b m ν t (liftKernel F))| ≤
      (2 * (768^2 * (24 / r^4 * C^2) * (1 + (b : ℝ)^4)) * (b : ℝ)^4) * t^2 * ε := by
  let G := latticeContraction b m ν t (liftKernel F)
  have hsum (p : ℕ) : Summable (fun z : Site => (z 0 : ℝ) ^ p * G z) :=
    coef_summable_moment_of_exp ha hG p
  have hsum0 : Summable (fun z => |G z|) := by simpa only [pow_zero, one_mul] using (hsum 0).abs
  have hsum4 : Summable (fun z : Site => (z 0 : ℝ)^4 * |G z|) := by
    refine (hsum 4).abs.congr ?_
    intro z
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (z 0 : ℝ)^4 by positivity)]
  have hz := sampled_axis hv h2 h4 h6 h7 hb ho (refZ4_side_even 0) m hν ht F hJ hK hsum0
    (0 : TorusSite (RefZ4Volume.side 0)) 0 (by funext i; simp [torusMomentum, axis])
  have hzero := axis_multiplier_bound ho m hν ht.1 hC hr hcov F hs h0 h2' hF 0 le_rfl Real.pi_pos.le
  rw [← hz] at hzero
  have hz' : axisTransform G 0 = 0 := by
    simp only [zero_pow two_ne_zero, mul_zero, zero_mul, abs_nonpos_iff] at hzero
    exact hzero
  let s (n : ℕ) := 2 * Real.pi / (RefZ4Volume.side n : ℝ)
  have hn (n : ℕ) : 0 < s n := by dsimp [s, RefZ4Volume.side]; positivity
  have hπ (n : ℕ) : s n ≤ Real.pi := by
    have hside : (2 : ℝ) ≤ RefZ4Volume.side n := by
      exact_mod_cast (show 2 ≤ RefZ4Volume.side n by dsimp [RefZ4Volume.side]; omega)
    exact (div_le_iff₀ (by dsimp [RefZ4Volume.side]; positivity)).mpr
      (by linarith only [mul_le_mul_of_nonneg_left hside Real.pi_pos.le])
  have hlim : Tendsto s atTop (𝓝 0) := by
    have hc := (tendsto_natCast_atTop_atTop (R := ℝ)).comp RefZ4Volume.side_tendsto
    simpa only [s, Function.comp_def, ← div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp hc).const_mul (2 * Real.pi)
  have hsmall (n : ℕ) := sampled_axis hv h2 h4 h6 h7 hb ho (refZ4_side_even n) m hν ht F hJ hK hsum0
    (unitSite 0 : TorusSite (RefZ4Volume.side n)) (s n) (grid_axis n)
  have H (n : ℕ) := (axis_multiplier_bound ho m hν ht.1 hC hr hcov F hs h0 h2' hF
    (s n) (hn n).le (hπ n))
  simp_rw [← hsmall] at H
  exact (axial_limit G hsum0 (hsum 2) hsum4 hz' s hn hlim H).trans_eq (by ring)

end Phi44.Proofs.JContract2
