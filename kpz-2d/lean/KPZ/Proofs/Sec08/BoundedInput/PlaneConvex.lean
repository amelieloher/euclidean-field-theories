module

public import KPZ.Proofs.Sec08.BoundedInput.Coordinates
public import KPZ.Defs.Growth
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Convex interpolation on the plane and the quadratic correction for the smoothed height
(Steps 2 and 4 of the proof of Lemma 8.11). -/

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace KPZ.BoundedInputProof

/-- Lift the integer coordinates to the Euclidean plane. -/
@[expose] public noncomputable def latticePoint (k : Fin 2 → ℤ) : Plane :=
  WithLp.toLp 2 (fun j => (k j : ℝ))

/-- The plane version of the interpolation bound. -/
public theorem abs_le_of_plane_lattice {f : Plane → ℝ}
    (hc : ConvexOn ℝ univ fun x => f x + ‖x‖ ^ 2 / 2)
    (x : Plane) {M : ℝ}
    (hM : ∀ k : Fin 2 → ℤ, ‖latticePoint k - x‖ ≤ 4 → |f (latticePoint k)| ≤ M) :
    |f x| ≤ 3 * M + 2 := by
  let L : (Fin 2 → ℝ) →ₗ[ℝ] Plane := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap
  have he (z : Fin 2 → ℝ) : ‖L z‖ ^ 2 = ∑ j, z j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ => by
      change ‖z j‖ ^ 2 = z j ^ 2
      rw [Real.norm_eq_abs, sq_abs]
  have hconv : ConvexOn ℝ univ (fun z : Fin 2 → ℝ => f (L z) + (∑ j, z j ^ 2) / 2) := by
    simpa only [preimage_univ, Function.comp_def, he] using hc.comp_linearMap L
  have h := abs_le_of_semiconvex_lattice hconv (WithLp.ofLp x) (M := M) fun k hk =>
    hM k (by
      have hd := plane_dist_le_of_coord (x := latticePoint k) (y := x)
        (show (0 : ℝ) ≤ 2 by norm_num) hk
      norm_num only at hd
      exact hd)
  have hL : L (WithLp.ofLp x) = x := rfl
  simpa only [hL, Fintype.card_fin, Nat.cast_ofNat] using h

/-- The squared norm is convex on any real normed vector space. -/
public theorem convex_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ univ (fun z : E => ‖z‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  exact (pow_le_pow_left₀ (norm_nonneg _) (convexOn_univ_norm.2
    (mem_univ x) (mem_univ y) ha hb hab) 2).trans
    ((convexOn_pow (𝕜 := ℝ) 2).2 (norm_nonneg x) (norm_nonneg y) ha hb hab)

/-- Heat smoothing at time one has the semiconvexity required by the lattice estimate. -/
public theorem smooth_one_semiconvex {g : Plane → ℝ} (hg : Measurable g)
    {B : ℝ} (hB : ∀ x, g x ≤ B) :
    ConvexOn ℝ univ (fun x : Plane => smoothedHeight 1 g x + ‖x‖ ^ 2 / 2) := by
  let W (x u : Plane) := heatKernel 1 (x - u) * Real.exp (g u) * Real.exp (‖x‖ ^ 2 / 2)
  let Z (x : Plane) := ∫⁻ u, ENNReal.ofReal (W x u)
  have hW (x u : Plane) : 0 < W x u :=
    mul_pos (mul_pos (Foundations.HeightHeat.kernel_pos one_pos _) (Real.exp_pos _)) (Real.exp_pos _)
  have hWm (x : Plane) : Measurable (fun u => ENNReal.ofReal (W x u)) := by
    unfold W heatKernel
    fun_prop
  have hWI (x : Plane) : Integrable (W x) :=
    (Foundations.HeightHeat.average_integrable one_pos hg hB x).mul_const _
  have hZ (x : Plane) : Z x =
      ENNReal.ofReal (Real.exp (smoothedHeight 1 g x + ‖x‖ ^ 2 / 2)) := by
    dsimp only [Z]
    rw [← ofReal_integral_eq_lintegral_ofReal (hWI x) (ae_of_all _ fun u => (hW x u).le)]
    congr 1
    dsimp only [W]
    rw [integral_mul_const, Real.exp_add, smoothedHeight,
      Real.exp_log (Foundations.HeightHeat.average_pos one_pos hg hB x)]
  have htilt (x u : Plane) : W x u = heatKernel 1 u * Real.exp (g u + ⟪x, u⟫_ℝ) := by
    unfold W heatKernel
    simp only [mul_assoc, ← Real.exp_add, norm_sub_sq_real]
    congr 2
    ring
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hcombo (u : Plane) : W (a • x + b • y) u = W x u ^ a * W y u ^ b := by
    simp only [htilt, inner_add_left, real_inner_smul_left]
    rw [Real.mul_rpow (Foundations.HeightHeat.kernel_pos one_pos u).le (Real.exp_pos _).le,
      Real.mul_rpow (Foundations.HeightHeat.kernel_pos one_pos u).le (Real.exp_pos _).le,
      ← Real.exp_mul, ← Real.exp_mul]
    rw [show heatKernel 1 u ^ a * Real.exp ((g u + ⟪x, u⟫_ℝ) * a) *
          (heatKernel 1 u ^ b * Real.exp ((g u + ⟪y, u⟫_ℝ) * b)) =
        (heatKernel 1 u ^ a * heatKernel 1 u ^ b) *
          (Real.exp ((g u + ⟪x, u⟫_ℝ) * a) * Real.exp ((g u + ⟪y, u⟫_ℝ) * b)) by ac_rfl]
    rw [← Real.rpow_add (Foundations.HeightHeat.kernel_pos one_pos u), hab, Real.rpow_one, ← Real.exp_add]
    congr 2
    linear_combination -(g u) * hab
  have hZle : Z (a • x + b • y) ≤ Z x ^ a * Z y ^ b := by
    have H := ENNReal.lintegral_mul_norm_pow_le (μ := volume) (hWm x).aemeasurable (hWm y).aemeasurable ha hb hab
    refine (le_of_eq (lintegral_congr fun u => ?_)).trans H
    rw [hcombo, ENNReal.ofReal_mul (Real.rpow_nonneg (hW x u).le a),
      ENNReal.ofReal_rpow_of_pos (hW x u), ENNReal.ofReal_rpow_of_pos (hW y u)]
  simp_rw [hZ] at hZle
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ← ENNReal.ofReal_mul (by positivity), ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add] at hZle
  have hh := Real.exp_le_exp.mp ((ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 hZle)
  simpa only [smul_eq_mul, mul_comm a, mul_comm b] using hh

/-- Adding a constant to the input adds the same constant to its positive-time smoothing. -/
public theorem smooth_add_const {g : Plane → ℝ} (hg : Measurable g)
    {B : ℝ} (hB : ∀ x, g x ≤ B) {s : ℝ} (hs : 0 < s) (c : ℝ) (x : Plane) :
    smoothedHeight s (fun z => g z + c) x = smoothedHeight s g x + c := by
  simp only [smoothedHeight, Real.exp_add, ← mul_assoc, integral_mul_const,
    Real.log_mul (Foundations.HeightHeat.average_pos hs hg hB x).ne' (Real.exp_ne_zero _), Real.log_exp]

end KPZ.BoundedInputProof
