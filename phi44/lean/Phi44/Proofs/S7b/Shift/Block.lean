module

public import Phi44.Proofs.S7b.Shift.Kernel
import Phi44.Proofs.S7.Ref.ProfileDistance
import Phi44.Proofs.S7.Ref.ConstantMode
import Phi44.Proofs.S7.RefPlaneWave
import Phi44.Proofs.Foundations.Fnd.Fourier.Block
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete

/-! Moving the weight and the three surviving kernel factors to the coarse
torus (paper lines 1616–1620, used at line 1626). -/

public section

open Finset
open scoped Matrix

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n]

private theorem shift_planeWave : GaussianReference.planeWave.Stmt :=
  gaussianReferencePlaneWave_of torusFourier blockAverageAdjointPlaneWave

private theorem shift_exists_block (hb : Odd b) (x : TorusSite (b * n)) :
    ∃ a : TorusSite n, inBlock b a x := by
  by_contra! h
  have hh := congrFun (blockAvg_transpose_const shift_planeWave b n hb) x
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one, blockAvg,
    Matrix.of_apply, h, ite_false, sum_const_zero] at hh
  exact NeZero.ne b (by simpa using hh.symm)

private theorem shift_sqrt_block (hb : Odd b) (w : TorusField (b * n))
    (hw : ∀ x, 0 ≤ w x) (a : TorusSite n) :
    (∑ x ∈ univ.filter (inBlock b a), √(w x)) ≤
      (b : ℝ) ^ 2 * √(∑ x ∈ univ.filter (inBlock b a), w x) := by
  classical
  let S := univ.filter (inBlock b a)
  have hc := Real.sum_mul_le_sqrt_mul_sqrt S (fun _ => 1) (fun x => √(w x))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, Real.sq_sqrt (hw _)] at hc
  change _ ≤ (b : ℝ) ^ 2 * √(∑ x ∈ S, w x)
  rw [← Real.sqrt_sq (show 0 ≤ (b : ℝ) ^ 2 by positivity), ← pow_mul]
  simpa only [S, blockAvg_block_card shift_planeWave b n hb a, Nat.cast_pow] using hc

private theorem shift_block_kernel {r t : ℝ} (hr : 0 < r) (ht : t ≤ r / 2)
    (a y : TorusSite n) (x : TorusSite (b * n)) (hx : inBlock b a x) :
    shiftKernel (r / b) x (scaleSite b y) ≤ Real.exp r * shiftKernel t a y := by
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have h := profileDistance_ge x a y (inBlock_dist1_lt a x hx).le
  have hh : torusDist a y ≤ 2 + 2 * (torusDist x (scaleSite b y) / (b : ℝ)) :=
    (torusDist_le_dist1 _ _).trans h
  have hmul := mul_le_mul_of_nonneg_left hh (show 0 ≤ r / 2 by positivity)
  have hrate := mul_le_mul_of_nonneg_right ht (coercive_dist_nonneg a y)
  unfold shiftKernel
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [show -(r / (b : ℝ)) * torusDist x (scaleSite b y) =
    -r * (torusDist x (scaleSite b y) / (b : ℝ)) by ring]
  linarith only [hmul, hrate]

/-- A block-mean estimate transfers the sum with three coarse endpoints,
including the endpoint carrying the external-field growth. -/
theorem shift_old_error_to_coarse (hb : Odd b) {r t D : ℝ}
    (hr : 0 < r) (ht : t ≤ r / 2) (hD : 0 ≤ D)
    (w : TorusField (b * n)) (wbar : TorusField n)
    (hw : ∀ x, 0 ≤ w x) (hwb : ∀ a,
      ∑ x ∈ univ.filter (inBlock b a), w x ≤ D * wbar a)
    (y z : TorusSite n) (z' : TorusField n) :
    (∑ x, √(w x) * shiftKernel (r / b) x (scaleSite b y) *
      shiftKernel (r / b) x (scaleSite b z) *
        ∑ h, shiftKernel (r / b) x (scaleSite b h) * Real.exp |z' h|) ≤
      ((b : ℝ) ^ 2 * √D * Real.exp r ^ 3) *
        envGrowth t (fun a => √(wbar a)) ![y, z] z' := by
  classical
  choose a ha using (shift_exists_block (n := n) hb)
  let F (a : TorusSite n) := shiftKernel t a y * shiftKernel t a z *
    ∑ h, shiftKernel t a h * Real.exp |z' h|
  have hF (a) : 0 ≤ F a := by unfold F shiftKernel; positivity
  have hk (x : TorusSite (b * n)) (y : TorusSite n) :=
    shift_block_kernel hr ht (a x) y x (ha x)
  have hsum (u : TorusSite n) :
      (∑ x ∈ univ.filter (fun x => a x = u), √(w x)) ≤ (b : ℝ) ^ 2 * √D * √(wbar u) := by
    have hsub : univ.filter (fun x => a x = u) ⊆ univ.filter (inBlock b u) := by
      intro x hx
      have he := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_univ _, he ▸ ha x⟩
    calc
      _ ≤ ∑ x ∈ univ.filter (inBlock b u), √(w x) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Real.sqrt_nonneg _)
      _ ≤ (b : ℝ) ^ 2 * √(∑ x ∈ univ.filter (inBlock b u), w x) := shift_sqrt_block hb w hw u
      _ ≤ _ := by
        rw [mul_assoc, ← Real.sqrt_mul hD]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hwb u)) (sq_nonneg _)
  calc
    _ ≤ ∑ x, √(w x) * (Real.exp r ^ 3 * F (a x)) := by
      apply sum_le_sum
      intro x _
      calc
        _ ≤ √(w x) * (Real.exp r * shiftKernel t (a x) y) *
            (Real.exp r * shiftKernel t (a x) z) *
            ∑ h, (Real.exp r * shiftKernel t (a x) h) * Real.exp |z' h| := by
          unfold shiftKernel at hk ⊢
          gcongr with h
          · exact hk x y
          · exact hk x z
          · exact hk x h
        _ = _ := by
          unfold F
          rw [show (∑ h, Real.exp r * shiftKernel t (a x) h * Real.exp |z' h|) =
              Real.exp r * ∑ h, shiftKernel t (a x) h * Real.exp |z' h| by
            rw [mul_sum]
            exact sum_congr rfl fun h _ => by ring]
          ring
    _ = ∑ u, (Real.exp r ^ 3 * F u) * ∑ x ∈ univ.filter (fun x => a x = u), √(w x) := by
      have he := sum_fiberwise_eq_sum_filter univ univ a
        (fun x => √(w x) * (Real.exp r ^ 3 * F (a x)))
      simp only [mem_univ, filter_true] at he
      rw [← he]
      apply sum_congr rfl
      intro u _
      rw [mul_sum]
      exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2, mul_comm]
    _ ≤ ∑ u, (Real.exp r ^ 3 * F u) * ((b : ℝ) ^ 2 * √D * √(wbar u)) :=
      sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hsum u) (mul_nonneg (by positivity) (hF u))
    _ = _ := by
      unfold envGrowth
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_add, Real.exp_add]
      rw [mul_sum]
      apply sum_congr rfl
      intro u _
      unfold F shiftKernel
      ring

end Phi44.Proofs
