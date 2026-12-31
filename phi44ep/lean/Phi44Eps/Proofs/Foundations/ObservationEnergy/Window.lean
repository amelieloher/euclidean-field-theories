module

public import Phi44Eps.Defs.S9.Chain
import Phi44Eps.Proofs.Foundations.Fourier.Torus
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.Periodisation.Images
import Phi44Eps.Proofs.Foundations.Periodisation.RowSums

/-!
# The matrices `D_{r,R}` and `J_r` on the torus

Paper `paper/phi44eps.tex`, lines 173–179, 751–758 and 2954. The matrix `D_{r,R} = D_r - D_R` is the integral of the heat kernels over the times `r² < t ≤ R²`. So its entries are
nonnegative (`torusWindowMatrix_nonneg`) and it is positive definite (`torusWindowMatrix_posDef`). Off the diagonal the matrix `J_r` is the part of e.subordination with the times
below `r²`, so it is a ferromagnet (`isFerromagnetic_torusMatrix_cut`).
-/

public section

open Finset MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.ObsEnergy

variable {N : ℕ} [NeZero N]

/-! ### The heat kernels -/

private theorem continuous_torusHeat (x : TorusSite N) : Continuous fun t => torusHeatKernel N t x := by
  unfold torusHeatKernel torusLaplaceKernel
  fun_prop

private theorem torusHeat_neg (t : ℝ) (x : TorusSite N) : torusHeatKernel N t (-x) = torusHeatKernel N t x := (torusFourier N).2.2.2.2.2.1 _ x

private theorem torusHeat_le_one {t : ℝ} (ht : 0 ≤ t) (x : TorusSite N) : torusHeatKernel N t x ≤ 1 := by
  rw [← Kernels.sum_torusHeatKernel N t]
  exact single_le_sum (f := fun y => torusHeatKernel N t y) (fun y _ => Kernels.torusHeatKernel_nonneg N ht y) (mem_univ x)

/-- The form of a heat kernel is positive: its symbol is positive. -/
private theorem heat_form_pos (t : ℝ) {f : TorusField N} (hf : f ≠ 0) : 0 < ∑ x, ∑ y, f x * torusHeatKernel N t (x - y) * f y := by
  have hN : (0 : ℝ) < (N : ℝ)⁻¹ ^ 3 := by
    have : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
    positivity
  have h1 : 0 < ∑ x, f x ^ 2 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hf
    exact sum_pos' (fun y _ => sq_nonneg _) ⟨x, mem_univ x, by simpa using pow_pos (abs_pos.mpr hx) 2⟩
  rw [(torusFourier N).2.1 f, mul_pos_iff_of_pos_left hN] at h1
  obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero h1.ne'
  have h2 := (torusFourier N).2.2.2.1 (fun s => Real.exp (-t * s)) f
  change _ = _ at h2
  unfold torusHeatKernel
  rw [h2]
  refine mul_pos hN (sum_pos' (fun l _ => by positivity) ⟨k, mem_univ k, ?_⟩)
  exact mul_pos (Real.exp_pos _) (lt_of_le_of_ne (sq_nonneg _) hk.symm)

/-! ### The window as an integral over times -/

/-- The times `r² < t ≤ R²`. -/
private def windowTimes (r : ℝ) (R : ℝ≥0∞) : Set ℝ := if R = ⊤ then Set.Ioi (r ^ 2) else Set.Ioc (r ^ 2) (R.toReal ^ 2)

private theorem measurableSet_windowTimes (r : ℝ) (R : ℝ≥0∞) : MeasurableSet (windowTimes r R) := by
  unfold windowTimes
  split_ifs
  exacts [measurableSet_Ioi, measurableSet_Ioc]

private theorem windowTimes_subset (r : ℝ) (R : ℝ≥0∞) : windowTimes r R ⊆ Set.Ioi (r ^ 2) := by
  unfold windowTimes
  split_ifs
  exacts [subset_rfl, Set.Ioc_subset_Ioi_self]

private theorem lt_toReal {r : ℝ} {R : ℝ≥0∞} (hr : 0 < r) (hrR : ENNReal.ofReal r < R) (hR : R ≠ ⊤) : r < R.toReal := by
  rwa [← ENNReal.ofReal_lt_iff_lt_toReal hr.le hR]

private theorem volume_windowTimes_pos {r : ℝ} {R : ℝ≥0∞} (hr : 0 < r) (hrR : ENNReal.ofReal r < R) : 0 < volume (windowTimes r R) := by
  unfold windowTimes
  split_ifs with hR
  · simp
  · rw [Real.volume_Ioc, ENNReal.ofReal_pos, sub_pos]
    have := lt_toReal hr hrR hR
    gcongr

private theorem integrableOn_heat {ε r : ℝ} (hε : 0 ≤ ε) (hr : 0 < r) (x : TorusSite N) :
    IntegrableOn (fun t => torusHeatKernel N t x * t ^ (-1 - alphaExp ε / 2)) (Set.Ioi (r ^ 2)) := by
  have hr2 : 0 < r ^ 2 := by positivity
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := -1 - alphaExp ε / 2) (by rw [alphaExp]; linarith) hr2)
    ((continuous_torusHeat x).measurable.mul (by fun_prop)).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht => ?_))
  have ht0 : 0 < t := hr2.trans ht
  have hp : 0 ≤ t ^ (-1 - alphaExp ε / 2) := Real.rpow_nonneg ht0.le _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp, abs_of_nonneg (Kernels.torusHeatKernel_nonneg N ht0.le x)]
  exact mul_le_of_le_one_left hp (torusHeat_le_one ht0.le x)

private theorem subordConst_pos {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) : 0 < subordConst ε :=
  div_pos (by rw [alphaExp]; linarith) (Real.Gamma_pos_of_pos (by rw [alphaExp]; linarith))

/-- `D_{r,R}(x) = c_α ∫_{r² < t ≤ R²} p_t(x) t^{-1-α/2} dt`. -/
private theorem torusWindowKernel_eq {ε r : ℝ} {R : ℝ≥0∞} (hε : 0 ≤ ε) (hr : 0 < r) (hrR : ENNReal.ofReal r < R) (x : TorusSite N) :
    torusWindowKernel N ε r R x = subordConst ε * ∫ t in windowTimes r R, torusHeatKernel N t x * t ^ (-1 - alphaExp ε / 2) := by
  unfold torusWindowKernel torusCutKernelTop windowTimes
  split_ifs with hR
  · simp [torusCutKernel]
  · have hle : r ^ 2 ≤ R.toReal ^ 2 := by
      have := lt_toReal hr hrR hR
      gcongr
    have hi := integrableOn_heat (ε := ε) hε hr x
    have h := setIntegral_union (Set.Ioc_disjoint_Ioi_same (a := r ^ 2) (b := R.toReal ^ 2)) measurableSet_Ioi (hi.mono_set Set.Ioc_subset_Ioi_self)
      (hi.mono_set (Set.Ioi_subset_Ioi hle))
    rw [Set.Ioc_union_Ioi_eq_Ioi hle] at h
    rw [torusCutKernel, torusCutKernel, h]
    ring

/-- The entries of `D_{r,R}` are nonnegative. -/
theorem torusWindowMatrix_nonneg {ε r : ℝ} {R : ℝ≥0∞} (hε : 0 ≤ ε) (hε1 : ε < 1) (hr : 0 < r) (hrR : ENNReal.ofReal r < R) (x y : TorusSite N) :
    0 ≤ torusWindowMatrix N ε r R x y := by
  rw [torusWindowMatrix, torusWindowKernel_eq hε hr hrR]
  refine mul_nonneg (subordConst_pos hε hε1).le (setIntegral_nonneg (measurableSet_windowTimes r R) fun t ht => ?_)
  have ht0 : 0 ≤ t := (sq_nonneg r).trans (windowTimes_subset r R ht).le
  exact mul_nonneg (Kernels.torusHeatKernel_nonneg N ht0 _) (Real.rpow_nonneg ht0 _)

private theorem torusCutKernel_neg (ε R : ℝ) (x : TorusSite N) : torusCutKernel N ε R (-x) = torusCutKernel N ε R x := by
  simp only [torusCutKernel, torusHeat_neg]

private theorem torusCutKernelTop_neg (ε : ℝ) (R : ℝ≥0∞) (x : TorusSite N) : torusCutKernelTop N ε R (-x) = torusCutKernelTop N ε R x := by
  unfold torusCutKernelTop
  split_ifs
  exacts [rfl, torusCutKernel_neg ε _ x]

/-- The matrix `D_{r,R}` is positive definite for `0 < r < R ≤ ∞`. -/
theorem torusWindowMatrix_posDef {ε r : ℝ} {R : ℝ≥0∞} (hε : 0 ≤ ε) (hε1 : ε < 1) (hr : 0 < r) (hrR : ENNReal.ofReal r < R) :
    (torusWindowMatrix N ε r R).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun f hf => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext x y
    rw [Matrix.transpose_apply, torusWindowMatrix, torusWindowMatrix, ← neg_sub, torusWindowKernel, torusWindowKernel, torusCutKernel_neg, torusCutKernelTop_neg]
  have hsub := windowTimes_subset r R
  have hi (x y : TorusSite N) := (((integrableOn_heat (ε := ε) hε hr (x - y)).mono_set hsub).const_mul (f x)).mul_const (f y)
  have he : star f ⬝ᵥ (torusWindowMatrix N ε r R *ᵥ f) = subordConst ε *
      ∫ t in windowTimes r R, ∑ x, ∑ y, f x * (torusHeatKernel N t (x - y) * t ^ (-1 - alphaExp ε / 2)) * f y := by
    rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y, star_trivial, dotProduct, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun y _ => hi x y, Matrix.mulVec, dotProduct, mul_sum, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [integral_mul_const, integral_const_mul, torusWindowMatrix, torusWindowKernel_eq hε hr hrR]
    ring
  rw [he]
  have hpos : ∀ t ∈ windowTimes r R, 0 < ∑ x, ∑ y, f x * (torusHeatKernel N t (x - y) * t ^ (-1 - alphaExp ε / 2)) * f y := fun t ht => by
    have ht0 : 0 < t := (pow_pos hr 2).trans (hsub ht)
    have hs : ∑ x, ∑ y, f x * (torusHeatKernel N t (x - y) * t ^ (-1 - alphaExp ε / 2)) * f y =
        (∑ x, ∑ y, f x * torusHeatKernel N t (x - y) * f y) * t ^ (-1 - alphaExp ε / 2) := by
      simp only [sum_mul]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    rw [hs]
    exact mul_pos (heat_form_pos t hf) (Real.rpow_pos_of_pos ht0 _)
  refine mul_pos (subordConst_pos hε hε1) ?_
  rw [setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' (measurableSet_windowTimes r R)).mpr (.of_forall fun t ht => (hpos t ht).le))
    (integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y),
    Set.inter_eq_right.mpr fun t ht => Function.mem_support.mpr (hpos t ht).ne']
  exact volume_windowTimes_pos hr hrR

/-! ### The interaction is ferromagnetic -/

/-- Off the origin `A + D_r ≤ 0` on `ℤ³`. -/
private theorem kinetic_add_cut_nonpos {ε r : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {z : Site} (hz : z ≠ 0) : kineticKernel ε z + cutKernel ε r z ≤ 0 := by
  obtain ⟨hi, he⟩ := (kernelRowSums ε hε).2.1 z hz
  have hc := (subordConst_pos hε.1 (by linarith [hε.2])).le
  have h : cutKernel ε r z ≤ -kineticKernel ε z := by
    rw [he, cutKernel]
    refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hi ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht => ?_))
      (Set.Ioi_subset_Ioi (sq_nonneg r)).eventuallyLE) hc
    exact mul_nonneg (Kernels.heatKernel_nonneg (le_of_lt ht) z) (Real.rpow_nonneg (le_of_lt ht) _)
  linarith

/-- The matrix `J_r = -(A + λ + D_r)` on the torus is a ferromagnet. -/
theorem isFerromagnetic_torusMatrix_cut {ε r : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (lam : ℝ) (hr : 0 < r) :
    IsFerromagnetic (torusMatrix N ε lam (torusCutKernel N ε r)) := by
  have hε1 : ε < 1 := by linarith [hε.2]
  refine ⟨Matrix.IsSymm.ext fun x y => ?_, fun x y hxy => ?_⟩
  · have hk : torusKineticKernel N ε (y - x) = torusKineticKernel N ε (x - y) := by
      rw [← neg_sub]
      exact (torusFourier N).2.2.2.2.2.1 _ _
    simp only [torusMatrix, hk, ← torusCutKernel_neg ε r (x - y), neg_sub, eq_comm (a := x)]
  · have h := (Periodisation.hasSum_torusKineticKernel N hε.1 hε1 (x - y)).add (Periodisation.hasSum_torusCutKernel N hε.1 hε1 hr (x - y))
    have hle : torusKineticKernel N ε (x - y) + torusCutKernel N ε r (x - y) ≤ 0 := by
      refine h.nonpos fun z => ?_
      by_cases hz : torusProj N z = x - y
      · simp only [hz, ite_true]
        refine kinetic_add_cut_nonpos hε fun h0 => sub_ne_zero.mpr hxy ?_
        rw [← hz, h0]
        funext k
        simp [torusProj]
      · simp only [hz, ite_false, add_zero, le_refl]
    simp only [torusMatrix, hxy, ite_false, add_zero]
    linarith

end Phi44Eps.Proofs.ObsEnergy
