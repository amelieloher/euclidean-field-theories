module

public import Phi44.Proofs.S7.Capacity.Paths
public import Phi44.Proofs.S7.Capacity.OscillationGeometry
public import Phi44.Proofs.S7.Capacity.Cutoff
import Phi44.Proofs.S7.Capacity.EnvelopeCost
import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S7.Ref.TorusDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted oscillation cost from fine difference bounds

Paper lines 1102–1108 and 1181. A near-neighbor difference bound
with an exponentially varying block amplitude is propagated along
shortest paths. The exponential kernel absorbs the path length.
-/

open Matrix Finset
open scoped Matrix

namespace Phi44.Proofs

/-- Control the weighted difference cost by a possibly changing
amplitude at the first point. -/
public theorem capacity_P_from_pair {r : ℝ} (hr : 0 < r) :
    ∃ B > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (w f g : TorusField N), (∀ x, 0 ≤ w x) →
      (∀ x y, |f y - f x| ≤ torusDist x y * Real.exp ((r / 8) * torusDist x y) * g x) →
      capacityP r w f ≤ B * ∑ x, w x * g x ^ 2 := by
  obtain ⟨K, hK, hm⟩ := capacity_exp_mass (by positivity : 0 < (3 * r / 8))
  let C := 8 / (3 * r / 4) ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C * K, mul_pos hC hK, ?_⟩
  intro N _ w f g hw hpair
  have hterm (x y : TorusSite N) :
      w x * Real.exp (-r * torusDist x y) * (f x - f y) ^ 2 ≤
        C * (w x * g x ^ 2) * Real.exp (-(3 * r / 8) * torusDist x y) := by
    let d := torusDist x y
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hpair x y) 2
    rw [sq_abs, ← neg_sub (f x) (f y), neg_sq, mul_pow, mul_pow, ← Real.exp_nat_mul] at hh
    calc
      _ ≤ w x * Real.exp (-r * d) * (d ^ 2 * Real.exp (2 * (r / 8 * d)) * g x ^ 2) :=
        mul_le_mul_of_nonneg_left hh (mul_nonneg (hw x) (Real.exp_pos _).le)
      _ = (w x * g x ^ 2) * (d ^ 2 * Real.exp (-(3 * r / 4) * d)) := by
        have he : Real.exp (-r * d) * Real.exp (2 * (r / 8 * d)) =
            Real.exp (-(3 * r / 4) * d) := by rw [← Real.exp_add]; congr 1; ring
        rw [← he]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (capacity_exp_absorb_sq (by positivity : 0 < 3 * r / 4)
        (coercive_dist_nonneg x y)) (mul_nonneg (hw x) (sq_nonneg _))).trans_eq (by
          rw [show -(3 * r / 4 / 2) = -(3 * r / 8) by ring]
          ring)
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => hterm x y).trans ?_
  simp only [← mul_sum]
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  exact (mul_le_mul_of_nonneg_left (hm N x) (mul_nonneg hC.le (mul_nonneg (hw x) (sq_nonneg _)))).trans_eq (by ring)

/-- Shortest paths convert a gradient bound at the block label of every
fine point to the cost in line 1106. -/
public theorem capacity_P_from_block_gradient_of (hT : GaussianReference.planeWave.Stmt)
    {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    ∃ C > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N] (hb : Odd b),
      a / (b : ℝ) ≤ r / 8 →
      ∀ (w f : TorusField (b * N)) (h : TorusField N), (∀ x, 0 ≤ w x) →
      ∀ A ≥ (0 : ℝ),
      (∀ x k, |f (x + unitSite k) - f x| ≤ A * capacityOscillation a h (capacityBlockIndex hT hb x)) →
      capacityP r w f ≤ C * A ^ 2 *
        ∑ y : TorusSite N, (∑ x ∈ univ.filter (inBlock b y), w x) * capacityOscillation a h y ^ 2 := by
  obtain ⟨B, hB, hP⟩ := capacity_P_from_pair hr
  obtain ⟨E, hE, hShift⟩ := capacity_oscillation_shift_sq ha
  let L := 2 * Real.sqrt E * Real.exp (2 * a)
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨B * L ^ 2, by positivity, ?_⟩
  intro b N _ _ hb hbr w f h hw A hA hgrad
  let Z := capacityBlockIndex (N := N) hT hb
  let g (x : TorusSite (b * N)) := L * A * capacityOscillation a h (Z x)
  have hpair (x y : TorusSite (b * N)) :
      |f y - f x| ≤ torusDist x y * Real.exp ((r / 8) * torusDist x y) * g x := by
    let D := A * Real.sqrt E * Real.exp (2 * a) *
      Real.exp ((r / 8) * torusDist x y) * capacityOscillation a h (Z x)
    have hO (z : TorusSite (b * N)) (hz : torusDist1 x z ≤ torusDist1 x y) :
        capacityOscillation a h (Z z) ≤ Real.sqrt E * Real.exp (2 * a) *
          Real.exp ((r / 8) * torusDist x y) * capacityOscillation a h (Z x) := by
      have hh := Real.sqrt_le_sqrt (hShift N h (Z x) (Z z))
      have hnon (x : TorusSite N) : 0 ≤ capacityOscillation a h x := Real.sqrt_nonneg _
      rw [Real.sqrt_sq (hnon _), Real.sqrt_mul (mul_nonneg hE.le (Real.exp_pos _).le),
        Real.sqrt_mul hE.le, ← Real.exp_half, Real.sqrt_sq (hnon _)] at hh
      refine hh.trans (mul_le_mul_of_nonneg_right ?_ (hnon _))
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (Real.sqrt_nonneg _)
      have hd := capacity_coarse_block_distance_of hT hb x z
      have hz' : (torusDist1 x z : ℝ) ≤ (torusDist1 x y : ℝ) := Nat.cast_le.mpr hz
      have h₁ := (div_le_div_of_nonneg_right (hz'.trans (torusDist1_le_two_dist x y)) (Nat.cast_nonneg b))
      have h₂ := mul_le_mul_of_nonneg_right hbr (coercive_dist_nonneg x y)
      have hh' := mul_le_mul_of_nonneg_left (hd.trans (add_le_add le_rfl h₁)) (half_pos ha).le
      linarith only [hh', h₂, show a / 2 * (4 + 2 * torusDist x y / b) =
        2 * a + a / b * torusDist x y by ring]
    have hpath := capacity_abs_sub_torus_path f x y (B := D) fun z hz k =>
      (hgrad z k).trans (by
        dsimp only [D]
        exact (mul_le_mul_of_nonneg_left (hO z hz) hA).trans_eq (by ring))
    have hD : 0 ≤ D := by
      have hO₀ : 0 ≤ capacityOscillation a h (Z x) := Real.sqrt_nonneg _
      dsimp only [D]
      positivity
    exact hpath.trans ((mul_le_mul_of_nonneg_right (torusDist1_le_two_dist x y) hD).trans_eq (by
      dsimp only [D, g, L]
      ring))
  refine (hP (b * N) w f g hw hpair).trans_eq ?_
  rw [← capacity_sum_by_block_of hT hb (fun x => w x * g x ^ 2)]
  have he (y : TorusSite N) :
      ∑ x ∈ univ.filter (inBlock b y), w x * g x ^ 2 =
        ((L * A) ^ 2 * capacityOscillation a h y ^ 2) * ∑ x ∈ univ.filter (inBlock b y), w x := by
    rw [mul_sum]
    exact sum_congr rfl fun x hx => by
      have hxy := capacityBlockIndex_eq hT hb (mem_filter.mp hx).2
      simp only [g, Z, hxy]
      ring
  simp only [he]
  conv_lhs => rw [mul_sum]
  conv_rhs => rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end Phi44.Proofs
