module

public import Phi44.Statements.S7.ReferenceZ4
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S7.ReferenceInequalities
public import Phi44.Statements.Foundations.S7.ReferenceChainZ4
import Phi44.Proofs.S7.RefZ4Kernels.Bounds
import Phi44.Proofs.S7.RefZ4Kernels.Form
import Phi44.Proofs.S7.RefZ4Kernels.Stiffness
import Phi44.Proofs.S7.RefZ4Kernels.MassDerivative

/-!
# Proposition 7.1 on the lattice

The bounds on the torus transfer to the five lattice kernels at positive
mass and extend to zero (paper line 790). The stiffness derivatives are
taken under the integrals, and the mass derivative follows from the
integrated identity of the precision and the contracted profiles.
-/

open Filter MeasureTheory
open scoped Matrix Topology

namespace Phi44.Proofs

open RefZ4Volume RefZ4Bounds

private theorem exp_relax {c c' r s : ℝ} (hc : c' ≤ c) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Real.exp (-c * r / s) ≤ Real.exp (-c' * r / s) :=
  Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg hc) hr) hs)

private theorem exp_relax_unscaled {c c' r : ℝ} (hc : c' ≤ c) (hr : 0 ≤ r) :
    Real.exp (-c * r) ≤ Real.exp (-c' * r) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc) hr)

/-- Proposition 7.1 on the lattice, with absolute constants. -/
public theorem gaussianReferenceOnZ4_of (h1 : Phi44.ReferenceZ4.limit.Stmt)
    (h2 : Phi44.GaussianReference.Stmt) (_h3 : Phi44.GaussianReference.inequalities.Stmt)
    (_h4 : Phi44.ReferenceChain.onZ4.Stmt) : Phi44.GaussianReference.onZ4.Stmt := by
  obtain ⟨c, hc, C, hC, h⟩ := h2
  let c' := min c (1 / 36)
  let C' := max (3 * C) 3072
  have hc' : 0 < c' := lt_min hc (by norm_num)
  have hc₁ : c' ≤ c := min_le_left _ _
  have hc₂ : c' ≤ 1 / 36 := min_le_right _ _
  have hC₁ : 3 * C ≤ C' := le_max_left _ _
  have hC₂ : 3072 ≤ C' := le_max_right _ _
  have hC' : 0 < C' := (by norm_num : (0 : ℝ) < 3072).trans_le hC₂
  have hCC : C ≤ C' := (by linarith only [hC] : C ≤ 3 * C).trans hC₁
  refine ⟨c', hc', C', hC', ?_⟩
  intro b _ hb ho m ν hν t ht
  have HT (n : ℕ) (u v : ℝ) (hv : v ∈ Set.Icc (1 / 2 : ℝ) 2) (hu : u ∈ Set.Ioc (0 : ℝ) 1) :=
    (h b hb ho).1 (side n) (refZ4_side_even n) m v hv u hu
  have hinv (x : Site) := RefZ4Stiffness.inv_differentiable b m hν ht x
  have hmean (i : ℕ) (hi : i ≤ m) (x y : Site) :=
    RefZ4Stiffness.mean_differentiable b i m hi hν ht x y
  have hP (i : ℕ) (hi : i ≤ m) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (x y : Site) :=
    mean_value_gradient h1 hb ho i m hi hν hu c C x y fun n v hv x' y' => by
      have hh := (HT n v ν hν hv).2.2.2.2.2.2.1 i hi x' y'
      linarith only [hh, abs_nonneg (deriv (fun w => condMean b i m (side n) w v x' y') ν)]
  have hPval (i : ℕ) (hi : i ≤ m) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (x y : Site) :
      |condMeanZ4 b i m ν u x y| ≤ C * ((b : ℝ) ^ (m - i))⁻¹ *
        Real.exp (-c * siteNorm (x - ((b ^ (m - i) : ℕ) : ℤ) • y) / (b : ℝ) ^ (m - i)) :=
    (le_add_of_nonneg_right (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))).trans (hP i hi u hu x y)
  have hP0 (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (x y : Site) :
      |condMeanZ4 b 0 m ν u x y| ≤ (C * ((b : ℝ) ^ m)⁻¹) *
        Real.exp (-(c / (b : ℝ) ^ m) * siteNorm (x - ((b ^ m : ℕ) : ℤ) • y)) := by
    have hh := hPval 0 (Nat.zero_le m) u hu x y
    simpa only [Nat.sub_zero, div_eq_mul_inv, neg_mul, mul_right_comm c _] using hh
  have hNinv (n : ℕ) (u v : ℝ) (hv : v ∈ Set.Icc (1 / 2 : ℝ) 2) (hu : u ∈ Set.Ioc (0 : ℝ) 1)
      (x y : TorusSite (side n)) :=
    (HT n u v hv hu).2.2.2.2.2.1 x y
  have hDt (x y : Site) :=
    RefZ4MassDerivative.mass_contraction h1 hb ho m hν (A := C * ((b : ℝ) ^ m)⁻¹)
      (a := c / (b : ℝ) ^ m) (by positivity) (div_pos hc (by positivity)) hP0 x y
      (B₀ := C) (B := C * Real.exp (-c * siteNorm (x - y)))
      (fun n u hu => (HT n u ν hν hu).2.2.2.2.2.2.2.2.2.1 _ _)
      (fun n u hu => by
        have hi := hNinv n u ν hν hu (refZ4Reduce _ x) (refZ4Reduce _ y)
        have hdist : 0 ≤ torusDist (refZ4Reduce (side n) x) (refZ4Reduce _ y) := Real.sqrt_nonneg _
        have he := mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hdist))
        linarith only [hi, he,
          abs_nonneg ((refCov b m (side n) ν u)⁻¹ (refZ4Reduce _ x) (refZ4Reduce _ y)),
          abs_nonneg (deriv (fun v => (refCov b m (side n) v u)⁻¹ (refZ4Reduce _ x) (refZ4Reduce _ y)) ν)])
      (by
        filter_upwards [dist_eventually_base x y] with n hn
        intro u hu
        have hi := hNinv n u ν hν hu (refZ4Reduce _ x) (refZ4Reduce _ y)
        rw [hn] at hi
        linarith only [hi,
          abs_nonneg ((refCov b m (side n) ν u)⁻¹ (refZ4Reduce _ x) (refZ4Reduce _ y)),
          abs_nonneg (deriv (fun v => (refCov b m (side n) v u)⁻¹ (refZ4Reduce _ x) (refZ4Reduce _ y)) ν)])
      ht
  refine ⟨(h1 b hb ho m ν hν).1 t ht, hinv, hmean, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq h0
    have hh := RefZ4Form.form_bounds hb ho m hν ht q hq h0
    have hW : 0 ≤ omegaSymbol q + t := add_nonneg
      (Finset.sum_nonneg fun k _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))) ht.1
    exact ⟨(mul_le_mul_of_nonneg_right hc₂ hW).trans hh.1,
      hh.2.trans (mul_le_mul_of_nonneg_right hC₂ hW)⟩
  · intro x
    have hIx := inv_value h1 hb ho m hν ht c C x fun n u hu y z => by
      have hi := hNinv n u ν hν hu y z
      linarith only [hi, abs_nonneg (deriv (fun v => (refCov b m (side n) v u)⁻¹ y z) ν),
        abs_nonneg (deriv (fun v => (refCov b m (side n) ν v)⁻¹ y z) u)]
    have hIv := stiffness_bound (fun v u => refInvZ4 b m v u x)
      (fun n v u => (refCov b m (side n) v u)⁻¹ (refZ4Reduce _ x) (refZ4Reduce _ 0))
      hν ht (hinv x)
      (fun v hv u hu => by simpa only [sub_zero] using inv h1 hb ho m hv hu x 0)
      (fun v hv => ((h1 b hb ho m v hv).2.2 x 0).2.1)
      (fun n u hu v hv => (HT n u v hv hu).2.1 _ _)
      (B := C * Real.exp (-c * siteNorm x)) (by
        filter_upwards [dist_eventually_base x 0] with n hn
        intro u hu v hv
        have hi := hNinv n u v hv hu (refZ4Reduce _ x) (refZ4Reduce _ 0)
        rw [hn, sub_zero] at hi
        linarith only [hi, abs_nonneg ((refCov b m (side n) v u)⁻¹ (refZ4Reduce _ x) (refZ4Reduce _ 0)),
          abs_nonneg (deriv (fun w => (refCov b m (side n) v w)⁻¹ (refZ4Reduce _ x) (refZ4Reduce _ 0)) u)])
    have hIt := (hDt x 0).2.2
    rw [sub_zero] at hIt
    calc
      _ ≤ (3 * C) * Real.exp (-c * siteNorm x) := by linarith only [hIx, hIv, hIt]
      _ ≤ _ := mul_le_mul hC₁ (exp_relax_unscaled hc₁ (refZ4_siteNorm_nonneg _))
        (Real.exp_pos _).le hC'.le
  · intro i hi x y
    let s := (b : ℝ) ^ (m - i)
    let r := siteNorm (x - ((b ^ (m - i) : ℕ) : ℤ) • y)
    have hs : 0 < s := pow_pos (Nat.cast_pos.mpr (NeZero.pos _)) _
    have hPx := hP i hi t ht x y
    have hPv := stiffness_bound (fun v u => condMeanZ4 b i m v u x y)
      (fun n v u => condMean b i m (side n) v u (refZ4Reduce _ x) (refZ4Reduce _ y))
      hν ht (hmean i hi x y) (fun v hv u hu => mean h1 hb ho i m hi hv hu x y)
      (fun v hv => ((h1 b hb ho m v hv).2.2 x y).2.2.2.2 i hi)
      (fun n u hu v hv => (HT n u v hv hu).2.2.1 i hi _ _)
      (B := C * s⁻¹ * Real.exp (-c * r / s)) (by
        filter_upwards [scale_dist_eventually (b ^ (m - i)) x y] with n hn
        intro u hu v hv
        have hh := (HT n u v hv hu).2.2.2.2.2.2.1 i hi (refZ4Reduce _ x) (refZ4Reduce _ y)
        rw [hn] at hh
        have ha := abs_nonneg (condMean b i m (side n) v u (refZ4Reduce _ x) (refZ4Reduce _ y))
        have hg : 0 ≤ (b : ℝ) ^ (m - i) * ∑ k,
            |condMean b i m (side n) v u (refZ4Reduce _ x + unitSite k) (refZ4Reduce _ y) -
              condMean b i m (side n) v u (refZ4Reduce _ x) (refZ4Reduce _ y)| :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        change _ ≤ C * ((b : ℝ) ^ (m - i))⁻¹ * Real.exp (-c * siteNorm _ / (b : ℝ) ^ (m - i))
        linarith only [hh, ha, hg])
    calc
      _ ≤ (2 * C) * s⁻¹ * Real.exp (-c * r / s) := by
        change |condMeanZ4 b i m ν t x y| + s * ∑ k,
          |condMeanZ4 b i m ν t (x + unitVec k) y - condMeanZ4 b i m ν t x y| ≤
          C * s⁻¹ * Real.exp (-c * r / s) at hPx
        linarith only [hPx, hPv]
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (show 2 * C ≤ C' by linarith only [hC, hC₁])
          (inv_nonneg.mpr hs.le)) (exp_relax hc₁ (refZ4_siteNorm_nonneg _) hs.le)
          (Real.exp_pos _).le (mul_nonneg hC'.le (inv_nonneg.mpr hs.le))
  · intro x y
    exact (gamma_value h1 hb ho m hν ht c C x y
      (fun n u hu => (h b hb ho).2 (side n) (refZ4_side_even n) m ν hν u hu)).trans
        (mul_le_mul hCC (exp_relax hc₁ (refZ4_siteNorm_nonneg _) (by positivity))
          (Real.exp_pos _).le hC'.le)
  · intro x
    exact (cov_value h1 hb ho m hν ht C x (fun n u hu => (HT n u ν hν hu).2.2.2.2.2.2.2.1)).trans
      (div_le_div_of_nonneg_right hCC (sq_nonneg _))
  · intro x
    exact mean_row_total h1 hb ho m hν ht (A := C * ((b : ℝ) ^ m)⁻¹)
      (a := c / (b : ℝ) ^ m) (by positivity) (div_pos hc (by positivity)) x
      (fun u hu y => hP0 u hu x y) (fun N _ hN u hu x' => by
        have hh := congrFun ((h b hb ho).1 N hN m ν hν u hu).2.2.2.2.2.2.2.2.1 x'
        simpa only [Matrix.mulVec, dotProduct, mul_one] using hh)
  · intro x y
    exact ⟨(hDt x y).1, (hDt x y).2.1⟩
  · intro hm x
    have hh := link_row h1 hb ho (m - 1) hν ht (B := C / b) x
      (fun n u hu => (HT n u ν hν hu).2.2.2.2.2.2.2.2.2.2 hm)
    exact ⟨hh.1, hh.2.trans (div_le_div_of_nonneg_right hCC (Nat.cast_nonneg _))⟩

end Phi44.Proofs
