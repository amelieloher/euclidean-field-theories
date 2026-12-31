module

public import Phi44.Proofs.S7b.Fresh.Kernel
import Phi44.Proofs.S7.Capacity.BlockGeometry
import Phi44.Proofs.S7.Ref.ConstantMode
import Phi44.Proofs.Closed.ProofsGaussianReferencePlaneWave
import Phi44.Proofs.S12.OneLink.Kernel

/-!
# The block mean at the end of the fresh difference

Cauchy–Schwarz on the block and the block-mean estimate give
paper lines 1616–1618. The radius bound moves the three kernels
to the coarse sites, as in line 1620.
-/

open Finset
open scoped Matrix

namespace Phi44.Proofs.Fresh

variable {b n : ℕ} [NeZero b] [NeZero n]

private theorem sqrt_block (hb : Odd b) (w : TorusField (b * n))
    (hw : ∀ x, 0 ≤ w x) (a : TorusSite n) :
    (∑ x ∈ univ.filter (inBlock b a), √(w x)) ≤
      (b : ℝ) ^ 2 * √(∑ x ∈ univ.filter (inBlock b a), w x) := by
  classical
  let S := univ.filter (inBlock b a)
  have hc := Real.sum_mul_le_sqrt_mul_sqrt S (fun _ => 1) (fun x => √(w x))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, Real.sq_sqrt (hw _)] at hc
  change _ ≤ (b : ℝ) ^ 2 * √(∑ x ∈ S, w x)
  rw [← Real.sqrt_sq (show 0 ≤ (b : ℝ) ^ 2 by positivity), ← pow_mul]
  simpa only [S, blockAvg_block_card gaussianReferencePlaneWave b n hb a, Nat.cast_pow] using hc

private theorem coarse_kernel {r t : ℝ} (hr : 0 < r) (ht : t ≤ r)
    (a y : TorusSite n) (x : TorusSite (b * n)) (hx : inBlock b a x) :
    kernel (r / b) x (scaleSite b y) ≤ Real.exp r * kernel t a y := by
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have h := coercive_dist_triangle (scaleSite b a) x (scaleSite b y)
  rw [oneLink_dist_scale, coercive_dist_comm (scaleSite b a) x] at h
  have h' : (b : ℝ) * torusDist a y ≤ b + torusDist x (scaleSite b y) :=
    h.trans (add_le_add_left (coercive_block_radius a x hx) _)
  have h'' : torusDist a y ≤ 1 + torusDist x (scaleSite b y) / (b : ℝ) := by
    have hd := (le_div_iff₀ hb).2 (by rwa [mul_comm] :
      torusDist a y * (b : ℝ) ≤ b + torusDist x (scaleSite b y))
    simpa only [add_div, div_self hb.ne'] using hd
  unfold kernel
  rw [← Real.exp_add, Real.exp_le_exp]
  have hm := mul_le_mul_of_nonneg_left h'' hr.le
  have ht' := mul_le_mul_of_nonneg_right ht (coercive_dist_nonneg a y)
  rw [show -(r / (b : ℝ)) * torusDist x (scaleSite b y) =
    -r * (torusDist x (scaleSite b y) / (b : ℝ)) by ring]
  linarith only [hm, ht']

/-- Push the square-root weight and three exponential factors to the
coarse torus. The third factor carries the external field. -/
public theorem blockMean_to_coarse (hb : Odd b) {r t D : ℝ}
    (hr : 0 < r) (ht : t ≤ r) (hD : 0 ≤ D)
    (w : TorusField (b * n)) (wbar : TorusField n)
    (hw : ∀ x, 0 ≤ w x) (hwb : ∀ a,
      ∑ x ∈ univ.filter (inBlock b a), w x ≤ D * wbar a)
    (y z : TorusSite n) (z' : TorusField n) :
    (∑ x, √(w x) * kernel (r / b) x (scaleSite b y) *
      kernel (r / b) x (scaleSite b z) *
        ∑ h, kernel (r / b) x (scaleSite b h) * Real.exp |z' h|) ≤
      ((b : ℝ) ^ 2 * √D * Real.exp r ^ 3) *
        envGrowth t (fun a => √(wbar a)) ![y, z] z' := by
  classical
  let F (a : TorusSite n) := kernel t a y * kernel t a z *
    ∑ h, kernel t a h * Real.exp |z' h|
  have hF (a : TorusSite n) : 0 ≤ F a := by unfold F kernel; positivity
  have hsum (u : TorusSite n) :
      (∑ x ∈ univ.filter (inBlock b u), √(w x)) ≤ (b : ℝ) ^ 2 * √D * √(wbar u) := by
    refine (sqrt_block hb w hw u).trans ?_
    rw [mul_assoc, ← Real.sqrt_mul hD]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hwb u)) (sq_nonneg _)
  rw [← capacity_sum_by_block_of gaussianReferencePlaneWave hb]
  calc
    _ ≤ ∑ a : TorusSite n, ∑ x ∈ univ.filter (inBlock b a), √(w x) * (Real.exp r ^ 3 * F a) := by
      refine sum_le_sum fun a _ => sum_le_sum fun x hx => ?_
      have hx' := (mem_filter.mp hx).2
      calc
        _ ≤ √(w x) * (Real.exp r * kernel t a y) *
            (Real.exp r * kernel t a z) *
            ∑ h, (Real.exp r * kernel t a h) * Real.exp |z' h| := by
          unfold kernel
          gcongr with h
          · exact coarse_kernel hr ht a y x hx'
          · exact coarse_kernel hr ht a z x hx'
          · exact coarse_kernel hr ht a h x hx'
        _ = _ := by
          unfold F
          rw [show (∑ h, Real.exp r * kernel t a h * Real.exp |z' h|) =
              Real.exp r * ∑ h, kernel t a h * Real.exp |z' h| by
            rw [mul_sum]
            exact sum_congr rfl fun h _ => by ring]
          ring
    _ ≤ ∑ a, ((b : ℝ) ^ 2 * √D * √(wbar a)) * (Real.exp r ^ 3 * F a) := by
      refine sum_le_sum fun a _ => ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hsum a) (mul_nonneg (by positivity) (hF a))
    _ = _ := by
      unfold envGrowth
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_add, Real.exp_add]
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      unfold F kernel
      ring

end Phi44.Proofs.Fresh
