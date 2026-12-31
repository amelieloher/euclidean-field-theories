module

public import Phi44.Statements.S7.GaussianReference
public import Phi44.Proofs.S8b.Fixed.FourierFactors
public import Phi44.Proofs.S8b.Fixed.Modulus
import Phi44.Proofs.S8b.Fixed.SpectralMass
import Phi44.Proofs.S7.RefZ4Kernels.Torus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Uniform change of the covariance stiffness derivative at a fixed
level, used in the Gaussian integration by parts of lines 2442–2444. -/

open Finset Filter Set
open scoped ContDiff Topology

namespace Phi44.Proofs.Fixed

private noncomputable def cosineWeight {N : ℕ} [NeZero N] (x y j : TorusSite N) : ℝ :=
  Real.cos (momentumDot (torusMomentum j) (torusLift x - torusLift y))

private theorem refCov_cosine {b N : ℕ} [NeZero b] [NeZero N]
    (ha : GaussianReference.alias.Stmt) (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (m : ℕ)
    {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t) (x y : TorusSite N) :
    refCov b m N ν t x y = (N : ℝ)⁻¹ ^ 4 * ∑ j : TorusSite N,
      refSymbol b m ν t (centeredMomentum j) * cosineWeight x y j := by
  have he := congrArg Complex.re (RefZ4Fourier.covEntry ha hb ho hN m hν ht x y)
  have hc : ((N : ℂ) ^ 4)⁻¹ = (((N : ℝ)⁻¹ ^ 4 : ℝ) : ℂ) := by push_cast; rw [inv_pow]
  rw [hc] at he
  simpa only [Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_sum, RefZ4Fourier.phase,
    Complex.exp_ofReal_mul_I_re, refSymbol_centered ho, cosineWeight] using he

private theorem refCov_stiffness_cosine {b N : ℕ} [NeZero b] [NeZero N]
    (ha : GaussianReference.alias.Stmt) (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (m : ℕ)
    {ν t : ℝ} (hν : ν ∈ Set.Ioo (1 / 2 : ℝ) 2) (ht : 0 < t) (x y : TorusSite N)
    (hs : ∀ j : TorusSite N, DifferentiableAt ℝ (fun v => refSymbol b m v t (centeredMomentum j)) ν) :
    deriv (fun v => refCov b m N v t x y) ν =
      (N : ℝ)⁻¹ ^ 4 * ∑ j : TorusSite N,
        deriv (fun v => refSymbol b m v t (centeredMomentum j)) ν * cosineWeight x y j := by
  have hh := (HasDerivAt.fun_sum (u := univ) (fun j _ =>
    (hs j).hasDerivAt.mul_const (cosineWeight x y j))).const_mul ((N : ℝ)⁻¹ ^ 4)
  exact (hh.congr_of_eventuallyEq
    (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hν) fun u hu => refCov_cosine ha hb ho hN m (Ioo_subset_Icc_self hu) ht x y)).deriv

private theorem cosine_sum_diff {N : ℕ} [NeZero N] (x y : TorusSite N)
    (f g : TorusSite N → ℝ) :
    |(N : ℝ)⁻¹ ^ 4 * (∑ j, f j * cosineWeight x y j) -
       (N : ℝ)⁻¹ ^ 4 * (∑ j, g j * cosineWeight x y j)| ≤
        (N : ℝ)⁻¹ ^ 4 * ∑ j, |f j - g j| := by
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← sum_sub_distrib]
  simp_rw [← sub_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- The stiffness derivative of a covariance entry is uniformly bounded,
with a linear modulus in stiffness and the grid mass modulus in mass. -/
public theorem covariance_slope_move (ha : GaussianReference.alias.Stmt)
    (hS : ReferenceSymbols.Stmt) (hG : GaussianReference.Stmt) :
    ∃ B > (0 : ℝ), ∃ L > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N],
    3 ≤ b → Odd b → Even N → ∀ m : ℕ, ∀ {ν ν' t t' : ℝ},
    ν ∈ Set.Ioo (1 / 2 : ℝ) 2 → ν' ∈ Set.Ioo (1 / 2 : ℝ) 2 →
    t ∈ Set.Ioc (0 : ℝ) 1 → t' ∈ Set.Ioc (0 : ℝ) 1 →
    1 ≤ t * (N : ℝ) ^ 2 → 1 ≤ t' * (N : ℝ) ^ 2 →
    ∀ x y : TorusSite N,
      |deriv (fun u => refCov b m N u t x y) ν| ≤ B ∧
      |deriv (fun u => refCov b m N u t' x y) ν' - deriv (fun u => refCov b m N u t x y) ν| ≤
        L * (|ν' - ν| + massModulus |t' - t|) := by
  obtain ⟨Cm, hCm, hmass⟩ := spectral_mass_comparison hS
  obtain ⟨_, _, V, hV, hRef⟩ := hG
  obtain ⟨_, _, _, _, hS⟩ := hS
  refine ⟨2 * V, by positivity, 8 * V + Cm, by positivity, ?_⟩
  intro b N _ _ hb ho hN m ν ν' t t' hν hν' ht ht' hs hs' x y
  let f (s : ℝ) (j : TorusSite N) (v : ℝ) := refSymbol b m v s (centeredMomentum j)
  let A (v s : ℝ) := deriv (fun u => refCov b m N u s x y) v
  have spec (s : ℝ) (h : s ∈ Set.Ioc (0 : ℝ) 1) (j : TorusSite N)
      (v : ℝ) (hv : v ∈ Set.Icc (1 / 2 : ℝ) 2) :=
    (hS b hb ho m v hv).1 s ⟨h.1.le, h.2⟩ _ (centeredMomentum_mem j) (Or.inl h.1)
  have smooth (s : ℝ) (h : s ∈ Set.Ioc (0 : ℝ) 1) (j : TorusSite N)
      (v : ℝ) (hv : v ∈ Set.Icc (1 / 2 : ℝ) 2) : ContDiffAt ℝ ∞ (f s j) v := by
    have hp : ContDiffAt ℝ ∞ (fun w : ℝ => (w, s)) v :=
      (contDiff_id.prodMk contDiff_const).contDiffAt
    change ContDiffAt ℝ ∞ ((fun p : ℝ × ℝ => refSymbol b m p.1 p.2 (centeredMomentum j)) ∘
      fun w : ℝ => (w, s)) v
    exact (spec s h j v hv).1.comp v hp
  have average (v s : ℝ) (hv : v ∈ Set.Icc (1 / 2 : ℝ) 2) (hts : s ∈ Set.Ioc (0 : ℝ) 1)
      (hsize : 1 ≤ s * (N : ℝ) ^ 2) :
      (N : ℝ)⁻¹ ^ 4 * ∑ j, f s j v ≤ V := by
    have hh := ((hRef b hb ho).1 N hN m v hv s hts).2.2.2.2.2.2.2.1 hsize x x
    have hd : torusDist x x = 0 := by simp [torusDist, cdist]
    rw [hd, add_zero, one_pow, div_one] at hh
    have he := refCov_cosine ha hb ho hN m hv hts.1 x x
    simp only [cosineWeight, sub_self, momentumDot, Pi.zero_apply, Int.cast_zero, mul_zero,
      sum_const_zero, Real.cos_zero, mul_one] at he
    exact he.symm.le.trans ((le_abs_self _).trans hh)
  have hA (v s : ℝ) (hv : v ∈ Set.Ioo (1 / 2 : ℝ) 2) (hts : s ∈ Set.Ioc (0 : ℝ) 1) :
      A v s = (N : ℝ)⁻¹ ^ 4 * ∑ j, deriv (f s j) v * cosineWeight x y j :=
    refCov_stiffness_cosine ha hb ho hN m hv hts.1 x y
      (fun j => (smooth s hts j v (Ioo_subset_Icc_self hv)).differentiableAt (by simp))
  have hsizeA : |A ν t| ≤ 2 * V := by
    rw [hA ν t hν ht, abs_mul, abs_of_nonneg (by positivity)]
    calc
      _ ≤ (N : ℝ)⁻¹ ^ 4 * ∑ j, 2 * f t j ν := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ?_
        simpa only [iteratedDeriv_one, pow_one, Nat.factorial_one, Nat.cast_one, mul_one] using
          ((spec t ht j ν (Ioo_subset_Icc_self hν)).2.2.1 1 (by simp)).2
      _ ≤ _ := by
        rw [← mul_sum, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (average ν t (Ioo_subset_Icc_self hν) ht hs) (by norm_num)
  have hstiff (a c : ℝ) (ha' : a ∈ Set.Ioo (1 / 2 : ℝ) 2) (hc' : c ∈ Set.Ioo (1 / 2 : ℝ) 2)
      (hac : a ≤ c) : |A c t' - A a t'| ≤ 8 * V * |c - a| := by
    have hsmooth (j : TorusSite N) (v : ℝ) (hv : v ∈ Set.Icc a c) :
        ContDiffAt ℝ ∞ (f t' j) v := smooth t' ht' j v ⟨ha'.1.le.trans hv.1, hv.2.trans hc'.2.le⟩
    have hmono (j : TorusSite N) : AntitoneOn (f t' j) (Set.Icc a c) :=
      antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun v hv => (hsmooth j v hv).continuousAt.continuousWithinAt)
        (fun v hv => (hsmooth j v (interior_subset hv)).differentiableAt (by simp) |>.differentiableWithinAt)
        (fun v hv => (spec t' ht' j v ⟨ha'.1.le.trans (interior_subset hv).1,
          (interior_subset hv).2.trans hc'.2.le⟩).2.2.2)
    have hpoint (j : TorusSite N) :
        |deriv (f t' j) c - deriv (f t' j) a| ≤ (8 * f t' j a) * |c - a| := by
      have hh (v : ℝ) (hv : v ∈ Set.Icc a c) :
          HasDerivAt (deriv (f t' j)) (iteratedDeriv 2 (f t' j) v) v := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact ((hsmooth j v hv).derivWithin (m := 1) (by simp)).differentiableAt (by decide) |>.hasDerivAt
      have hend : a ∈ Set.Icc a c := ⟨le_rfl, hac⟩
      have hend' : c ∈ Set.Icc a c := ⟨hac, le_rfl⟩
      rw [← Real.norm_eq_abs, ← Real.norm_eq_abs (c - a)]
      refine (convex_Icc a c).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun v hv => (hh v hv).hasDerivWithinAt) (fun v hv => ?_) hend hend'
      rw [Real.norm_eq_abs]
      have hp := ((spec t' ht' j v ⟨ha'.1.le.trans hv.1, hv.2.trans hc'.2.le⟩).2.2.1 2 (by simp)).2
      have hpb : |iteratedDeriv 2 (f t' j) v| ≤ 8 * f t' j v := by
        norm_num at hp
        exact hp
      exact hpb.trans (mul_le_mul_of_nonneg_left (hmono j hend hv hv.1) (by norm_num))
    rw [hA c t' hc' ht', hA a t' ha' ht']
    refine (cosine_sum_diff x y _ _).trans ?_
    calc
      _ ≤ (N : ℝ)⁻¹ ^ 4 * ∑ j, (8 * f t' j a) * |c - a| :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hpoint j) (by positivity)
      _ ≤ _ := by
        rw [← sum_mul, ← mul_sum]
        have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (average a t' (Ioo_subset_Icc_self ha') ht' hs') (show (0 : ℝ) ≤ 8 by norm_num))
          (abs_nonneg (c - a))
        convert h using 1; ring
  have hm : |A ν t' - A ν t| ≤ Cm * massModulus |t' - t| := by
    rw [hA ν t' hν ht', hA ν t hν ht]
    exact (cosine_sum_diff x y _ _).trans (hmass b N hb ho m ν (Ioo_subset_Icc_self hν) t' t ht' ht hs' hs).2
  have hd : |A ν' t' - A ν t'| ≤ 8 * V * |ν' - ν| := by
    rcases le_total ν ν' with hh | hh
    · exact hstiff ν ν' hν hν' hh
    · simpa only [abs_sub_comm] using hstiff ν' ν hν' hν hh
  refine ⟨hsizeA, ?_⟩
  change |A ν' t' - A ν t| ≤ _
  rw [show A ν' t' - A ν t = (A ν' t' - A ν t') + (A ν t' - A ν t) by ring]
  exact (abs_add_le ..).trans ((add_le_add hd hm).trans
    (by nlinarith only [mul_nonneg hCm.le (abs_nonneg (ν' - ν)),
      mul_nonneg hV.le (massModulus_nonneg (abs_nonneg (t' - t)))]))

end Phi44.Proofs.Fixed
