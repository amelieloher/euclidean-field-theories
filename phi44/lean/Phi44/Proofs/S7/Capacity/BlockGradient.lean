module

public import Phi44.Proofs.S7.Capacity.OscillationCost
import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S7.Ref.TorusDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Propagation of a blockwise gradient estimate

Paper lines 1142 and 1181. A gradient bound with a controlled
block amplitude gives a distance-sensitive bound on all pairs.
-/

open Matrix Finset

namespace Phi44.Proofs

/-- Propagate a gradient bound with exponential control between neighboring
block labels along a shortest torus path. -/
public theorem capacity_pair_from_block_gradient (hT : GaussianReference.planeWave.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] (hb : Odd b) {a r : ℝ} (ha : 0 ≤ a)
    (hbr : (2 * a) / (b : ℝ) ≤ r / 8) (f : TorusField (b * N)) (g : TorusField N)
    (hg : ∀ z, 0 ≤ g z) {B A : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hShift : ∀ z z', g z' ≤ B * Real.exp (a * torusDist z z') * g z)
    (hgrad : ∀ x k, |f (x + unitSite k) - f x| ≤ A * g (capacityBlockIndex hT hb x)) :
    ∀ x y, |f y - f x| ≤ torusDist x y * Real.exp ((r / 8) * torusDist x y) *
      ((2 * B * Real.exp (4 * a) * A) * g (capacityBlockIndex hT hb x)) := by
  intro x y
  let Z := capacityBlockIndex (N := N) hT hb
  let M := A * B * Real.exp (4 * a) * Real.exp ((r / 8) * torusDist x y) * g (Z x)
  have hM : 0 ≤ M := by have := hg (Z x); dsimp [M]; positivity
  have hgrad' (z : TorusSite (b * N)) (hz : torusDist1 x z ≤ torusDist1 x y) (k : Fin 4) :
      |f (z + unitSite k) - f z| ≤ M := by
    refine (hgrad z k).trans ?_
    have hdist := capacity_coarse_block_distance_of hT hb x z
    have hz' : (torusDist1 x z : ℝ) ≤ (torusDist1 x y : ℝ) := Nat.cast_le.mpr hz
    have hdiv := div_le_div_of_nonneg_right (hz'.trans (torusDist1_le_two_dist x y)) (Nat.cast_nonneg b)
    have hexp : a * torusDist (Z x) (Z z) ≤ 4 * a + (r / 8) * torusDist x y := by
      have hh := mul_le_mul_of_nonneg_left (hdist.trans (add_le_add le_rfl hdiv)) ha
      have h := mul_le_mul_of_nonneg_right hbr (coercive_dist_nonneg x y)
      have he : a * (4 + 2 * torusDist x y / (b : ℝ)) = 4 * a + (2 * a / (b : ℝ)) * torusDist x y := by ring
      rw [he] at hh
      linarith only [hh, h]
    refine (mul_le_mul_of_nonneg_left (hShift (Z x) (Z z)) hA).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr hexp) hB) (hg _)) hA).trans_eq ?_
    dsimp only [M]
    rw [Real.exp_add]
    ring
  exact ((capacity_abs_sub_torus_path f x y hgrad').trans
    (mul_le_mul_of_nonneg_right (torusDist1_le_two_dist x y) hM)).trans_eq (by dsimp only [M]; ring)

/-- Oscillation amplitudes satisfy the shift bound needed for the path estimate. -/
public theorem capacity_oscillation_shift {a : ℝ} (ha : 0 < a) :
    ∃ B > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (h : TorusField N) (z z' : TorusSite N),
      capacityOscillation a h z' ≤ B * Real.exp ((a / 2) * torusDist z z') * capacityOscillation a h z := by
  obtain ⟨E, hE, hShift⟩ := capacity_oscillation_shift_sq ha
  refine ⟨Real.sqrt E, Real.sqrt_pos.mpr hE, ?_⟩
  intro N _ h z z'
  have hn (z : TorusSite N) : 0 ≤ capacityOscillation a h z := Real.sqrt_nonneg _
  have hh := Real.sqrt_le_sqrt (hShift N h z z')
  rw [Real.sqrt_sq (hn _), Real.sqrt_mul (mul_nonneg hE.le (Real.exp_pos _).le),
    Real.sqrt_mul hE.le, ← Real.exp_half, Real.sqrt_sq (hn _)] at hh
  convert hh using 2; ring_nf

end Phi44.Proofs
