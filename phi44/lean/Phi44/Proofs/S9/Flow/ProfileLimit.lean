module

public import Phi44.Statements.S7.GaussianReference
public import Phi44.Defs.S7.ReferenceZ4
public import Phi44.Proofs.S7.RefZ4Limit.Geometry
import Phi44.Proofs.S7.RefZ4Kernels
import Phi44.Proofs.S7.RefZ4Kernels.Gaussian
import Phi44.Proofs.S7.RefZ4Limit.Kernels
import Phi44.Proofs.Foundations.S7.RefZ4
import Phi44.Proofs.Foundations.Fnd.Fourier.Poisson
import Phi44.Proofs.Closed.ProofsGaussianReferencePlaneWave
import Phi44.Proofs.Closed.ProofsGaussianReferenceInequalities
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Simultaneous limits of the conditional-mean entries

Periodization errors for the conditional means vanish uniformly down
to mass zero, by the exponential bounds of Proposition 7.1. The
stiffness can vary by the derivative bound in the same proposition.
-/

open Filter Set
open scoped Topology

namespace Phi44.Proofs

private theorem decaying_periodization {K : ℕ → Site → ℝ} {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    {N : ℕ → ℕ} [∀ n, NeZero (N n)] (hN : Tendsto N atTop atTop)
    (x y : Site) (hK : ∀ n z, |K n z| ≤ L * Real.exp (-a * siteNorm (z - y)))
    {k : ℝ} (ht : Tendsto (fun n => K n x) atTop (𝓝 k)) :
    Tendsto (fun n => ∑' v : Site, K n (x + (N n : ℤ) • v)) atTop (𝓝 k) := by
  classical
  let D := siteNorm (x - y)
  let f (v : Site) := if v = 0 then k else 0
  have hd (n : ℕ) (v : Site) :
      (N n : ℝ) * siteNorm v - D ≤ siteNorm (x + (N n : ℤ) • v - y) := by
    have hh := refZ4_siteNorm_add_le (x + (N n : ℤ) • v - y) (y - x)
    have hsum : (x + (N n : ℤ) • v - y) + (y - x) = (N n : ℤ) • v := by abel
    rw [hsum, refZ4_siteNorm_smul, refZ4_siteNorm_sub_comm y x] at hh
    exact sub_le_iff_le_add.mpr hh
  have hb (n : ℕ) (v : Site) :
      |K n (x + (N n : ℤ) • v)| ≤ L * Real.exp (a * D) *
        Real.exp (-a * ((N n : ℝ) * siteNorm v)) := by
    refine (hK n _).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hL
    nlinarith only [mul_le_mul_of_nonneg_left (hd n v) ha.le]
  have hlim (v : Site) : Tendsto (fun n => K n (x + (N n : ℤ) • v)) atTop (𝓝 (f v)) := by
    by_cases hv : v = 0
    · subst v
      simpa only [smul_zero, add_zero, f, ite_true] using ht
    · have hnorm : 0 < siteNorm v := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
        exact (abs_pos.mpr (Int.cast_ne_zero.mpr hi)).trans_le (refZ4_abs_le_siteNorm v i)
      have hN' : Tendsto (fun n => (N n : ℝ) * siteNorm v) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hN).atTop_mul_const hnorm
      have hh := Real.tendsto_exp_atBot.comp (hN'.const_mul_atTop_of_neg (neg_neg_of_pos ha))
      have hh' : Tendsto (fun n => L * Real.exp (a * D) *
          Real.exp (-a * ((N n : ℝ) * siteNorm v))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using hh.const_mul (L * Real.exp (a * D))
      rw [show f v = 0 from ite_eq_right hv]
      exact squeeze_zero_norm' (.of_forall fun n => (Real.norm_eq_abs _).trans_le (hb n v)) hh'
  have hdom (n : ℕ) (v : Site) : ‖K n (x + (N n : ℤ) • v)‖ ≤
      L * Real.exp (a * D) * Real.exp (-a * siteNorm v) := by
    rw [Real.norm_eq_abs]
    refine (hb n v).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    have hNv : (1 : ℝ) ≤ N n := by exact_mod_cast NeZero.pos (N n)
    have hl := mul_le_mul_of_nonneg_right hNv (refZ4_siteNorm_nonneg v)
    nlinarith only [mul_le_mul_of_nonneg_left hl ha.le]
  have hsum : Summable (fun v : Site => L * Real.exp (a * D) * Real.exp (-a * siteNorm v)) := by
    simpa only [sub_zero] using (refZ4_exp_summable ha (0 : Site)).mul_left (L * Real.exp (a * D))
  have hh := tendsto_tsum_of_dominated_convergence hsum hlim (.of_forall hdom)
  have he : ∑' v : Site, f v = k := by
    rw [tsum_eq_single 0 (fun v hv => ite_eq_right hv)]
    simp only [ite_true]
  rwa [he] at hh

private theorem reference_limits (hRef : GaussianReference.Stmt) :
    ReferenceZ4.limit.Stmt ∧ GaussianReference.onZ4.Stmt := by
  have hz := referenceZ4Limit torusPoissonSummation gaussianReferencePlaneWave referenceChainOnZ4
  exact ⟨hz, gaussianReferenceOnZ4_of hz hRef gaussianReferenceInequalities referenceChainOnZ4⟩

private theorem condMean_fixed_stiffness {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b)
    (hRef : GaussianReference.Stmt) (m : ℕ) {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 2)
    {N : ℕ → ℕ} [∀ n, NeZero (N n)] (hN : Tendsto N atTop atTop) (hEven : ∀ n, Even (N n))
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Ioc (0 : ℝ) 1) (htlim : Tendsto t atTop (𝓝 0))
    (x y : Site) :
    Tendsto (fun n => condMean b 0 m (N n) ν (t n) (refZ4Reduce _ x) (refZ4Reduce _ y))
      atTop (𝓝 (condMeanZ4 b 0 m ν 0 x y)) := by
  let S := b ^ (m - 0)
  let P (n : ℕ) := S * N n
  let : ∀ n, NeZero (P n) := fun _ => ⟨Nat.mul_ne_zero (pow_ne_zero _ (NeZero.ne b)) (NeZero.ne _)⟩
  have hP : Tendsto P atTop atTop := by
    have hS : 1 ≤ S := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne b))
    refine tendsto_atTop_mono (fun n => ?_) hN
    change N n ≤ S * N n
    exact Nat.le_mul_of_pos_left _ hS
  obtain ⟨hLim, hZ⟩ := reference_limits hRef
  have hdata := hLim b hb ho m ν hν
  obtain ⟨c, hc, C, hC, hZ⟩ := hZ
  let a := c / (S : ℝ)
  let L := C * (S : ℝ)⁻¹
  have ha : 0 < a := div_pos hc (by positivity)
  have hL : 0 ≤ L := by positivity
  have hbnd (n : ℕ) (z : Site) : |condMeanZ4 b 0 m ν (t n) z y| ≤
      L * Real.exp (-a * siteNorm (z - (S : ℤ) • y)) := by
    have h := (hZ b hb ho m ν hν (t n) ⟨(ht n).1.le, (ht n).2⟩).2.2.2.2.2.1 0 (Nat.zero_le m) z y
    have hh := (abs_nonneg (deriv (fun v => condMeanZ4 b 0 m v (t n) z y) ν))
    have hsum : |condMeanZ4 b 0 m ν (t n) z y| ≤
        |condMeanZ4 b 0 m ν (t n) z y| + |deriv (fun v => condMeanZ4 b 0 m v (t n) z y) ν| +
          (b : ℝ) ^ (m - 0) * ∑ k, |condMeanZ4 b 0 m ν (t n) (z + unitVec k) y -
            condMeanZ4 b 0 m ν (t n) z y| :=
      (le_add_of_nonneg_right hh).trans (le_add_of_nonneg_right (by positivity))
    have hcast : (S : ℝ) = (b : ℝ) ^ (m - 0) := Nat.cast_pow _ _
    have he : -a * siteNorm (z - (S : ℤ) • y) =
        -c * siteNorm (z - (S : ℤ) • y) / (b : ℝ) ^ (m - 0) := by
      unfold a
      rw [hcast]
      ring
    rw [he]
    simpa only [L, hcast, S] using hsum.trans h
  have hm : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨htlim, .of_forall fun n => (ht n).1⟩
  have hz := (hdata.2.2 x y).2.2.2.2 0 (Nat.zero_le m)
  have hconv := decaying_periodization ha hL hP x ((S : ℤ) • y) hbnd (hz.comp hm)
  refine hconv.congr' ?_
  filter_upwards [refZ4_eventually_coord x hP, refZ4_eventually_coord y hN] with n hx hy
  have hh := (hdata.2.1 (N n) (hEven n) (t n) (ht n)).2.2.2.2 0 (Nat.zero_le m)
    (refZ4Reduce (P n) x) (refZ4Reduce (N n) y)
  rw [← hh.tsum_eq, refZ4_torusLift_reduce x hx, refZ4_torusLift_reduce y hy]

/-- The conditional mean linking level zero to level `m` converges
along the varying volume, mass and stiffness of the tuned reference. -/
public theorem criticalFlow_condMean_limit {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b)
    (hRef : GaussianReference.Stmt) (m : ℕ)
    {N : ℕ → ℕ} [∀ n, NeZero (N n)] (hN : Tendsto N atTop atTop) (hEven : ∀ n, Even (N n))
    {ν t : ℕ → ℝ} {ν₀ : ℝ} (hν : ∀ n, ν n ∈ Icc (1 / 2 : ℝ) 2)
    (hνlim : Tendsto ν atTop (𝓝 ν₀)) (ht : ∀ n, t n ∈ Ioc (0 : ℝ) 1)
    (htlim : Tendsto t atTop (𝓝 0)) (x y : Site) :
    Tendsto (fun n => condMean b 0 m (N n) (ν n) (t n) (refZ4Reduce _ x) (refZ4Reduce _ y))
      atTop (𝓝 (condMeanZ4 b 0 m ν₀ 0 x y)) := by
  have hν₀ := isClosed_Icc.mem_of_tendsto hνlim (.of_forall hν)
  have hfixed := condMean_fixed_stiffness hb ho hRef m hν₀ hN hEven ht htlim x y
  obtain ⟨c, hc, C, hC, hRef⟩ := hRef
  let F (n : ℕ) (v : ℝ) := condMean b 0 m (N n) v (t n) (refZ4Reduce _ x) (refZ4Reduce _ y)
  have hD (n : ℕ) : ‖F n (ν n) - F n ν₀‖ ≤ (C * ((b : ℝ) ^ (m - 0))⁻¹) * ‖ν n - ν₀‖ := by
    apply Convex.norm_image_sub_le_of_norm_deriv_le _ _ (convex_Icc _ _) hν₀ (hν n)
    · intro v hv
      exact ((hRef b hb ho).1 (N n) (hEven n) m v hv (t n) (ht n)).2.2.1 0 (Nat.zero_le m) _ _
    · intro v hv
      let i := refZ4Reduce (b ^ (m - 0) * N n) x
      let j := refZ4Reduce (N n) y
      have hdata := ((hRef b hb ho).1 (N n) (hEven n) m v hv (t n) (ht n)).2.2.2.2.2.2.1
        0 (Nat.zero_le m) i j
      have hdecay : Real.exp (-c * torusDist i (scaleSite (b ^ (m - 0)) j) / (b : ℝ) ^ (m - 0)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
            (Real.sqrt_nonneg _)) (by positivity))
      have he := mul_le_mul_of_nonneg_left hdecay (show 0 ≤ C * ((b : ℝ) ^ (m - 0))⁻¹ by positivity)
      rw [mul_one] at he
      change ‖deriv (F n) v‖ ≤ _
      rw [Real.norm_eq_abs]
      change |deriv (fun v => condMean b 0 m (N n) v (t n) i j) v| ≤ _
      have hh := Finset.sum_nonneg (s := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
        abs_nonneg (condMean b 0 m (N n) v (t n) (i + unitSite k) j - condMean b 0 m (N n) v (t n) i j)
      linarith only [hdata, he, abs_nonneg (condMean b 0 m (N n) v (t n) i j),
        mul_nonneg (pow_nonneg (Nat.cast_nonneg b) (m - 0)) hh]
  have hzero : Tendsto (fun n => F n (ν n) - F n ν₀) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (.of_forall hD)
    simpa only [sub_self, norm_zero, mul_zero] using (hνlim.sub (tendsto_const_nhds (x := ν₀))).norm.const_mul
      (C * ((b : ℝ) ^ (m - 0))⁻¹)
  simpa only [F, zero_add, sub_add_cancel] using hzero.add hfixed

end Phi44.Proofs
