module

public import Phi44.Proofs.S7.Capacity.OscillationCost
public import Phi44.Proofs.S7.Capacity.Compensated
import Phi44.Proofs.S7.Ref.BlockGeometry
import Phi44.Proofs.S7.Ref.TorusDistance
import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cost of the capacity cutoffs and minimizers

Paper lines 1103–1108. The cutoff difference is supported when at least
one endpoint is near its block. The fine-scale exponential absorbs the
distance to the other endpoint.
-/

open Matrix Finset
open scoped Matrix

namespace Phi44.Proofs

private theorem capacity_cutoff_block_dist_of (hT : GaussianReference.planeWave.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] (hb : Odd b) (y : TorusSite N)
    (x x' : TorusSite (b * N)) (h : blockCutoff b y x ≠ 0 ∨ blockCutoff b y x' ≠ 0) :
    torusDist y (capacityBlockIndex hT hb x) ≤ 6 + 2 * torusDist x x' / b := by
  let z := capacityBlockIndex hT hb x
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hc := inBlock_dist1_lt z x (capacityBlockIndex_mem hT hb x)
  have hl : (torusDist1 (scaleSite b y) x : ℝ) ≤ 4 * (b : ℝ) + 2 * torusDist x x' := by
    rcases h with hx | hx'
    · have h₁ := capacity_cutoff_radius y x hx
      have h₂ := torusDist1_le_two_dist x (scaleSite b y)
      rw [torusDist1_symm (scaleSite b y) x]
      linarith only [h₁, h₂, coercive_dist_nonneg x x']
    · have h₁ := capacity_cutoff_radius y x' hx'
      have h₂ := torusDist1_le_two_dist x' (scaleSite b y)
      have hd := torusDist1_le_two_dist x x'
      have h₃ : (torusDist1 (scaleSite b y) x : ℝ) ≤
          (torusDist1 x' (scaleSite b y) : ℝ) + (torusDist1 x x' : ℝ) := by
        rw [torusDist1_symm x' (scaleSite b y), torusDist1_symm x x']
        exact_mod_cast torusDist1_triangle (scaleSite b y) x' x
      linarith only [h₁, h₂, h₃, hd]
  have hscale : (b : ℝ) * (torusDist1 y z : ℝ) ≤
      (torusDist1 (scaleSite b y) x : ℝ) + (torusDist1 x (scaleSite b z) : ℝ) := by
    rw [← Nat.cast_mul, ← torusDist1_scaleSite]
    exact_mod_cast torusDist1_triangle (scaleSite b y) x (scaleSite b z)
  change torusDist y z ≤ _
  apply le_of_mul_le_mul_left _ hb₀
  rw [mul_add, ← mul_div_assoc, mul_div_cancel_left₀ _ hb₀.ne']
  linarith only [hc, hl, hscale, mul_le_mul_of_nonneg_left (torusDist_le_dist1 y z) hb₀.le]

/-- Exponential envelope bound on the weighted difference cost of one
capacity cutoff. -/
public theorem capacity_P_cutoff_of (hT : GaussianReference.planeWave.Stmt)
    {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    ∃ C > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N] (_hb : Odd b),
      (2 * a) / (b : ℝ) ≤ r / 8 →
      ∀ (w : TorusField (b * N)) (W : TorusField N), (∀ x, 0 ≤ w x) →
      (∀ y : TorusSite N, ((b : ℝ) ^ 4)⁻¹ * ∑ x ∈ univ.filter (inBlock b y), w x ≤ W y) →
      ∀ y, capacityP r w (blockCutoff b y) ≤ C * (b : ℝ) ^ 2 * env (2 * a) W ![y] := by
  obtain ⟨B, hB, hP⟩ := capacity_P_from_pair hr
  let L : ℝ := (4 / 3) * Real.exp (6 * a)
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨B * L ^ 2, by positivity, ?_⟩
  intro b N _ _ hb hbr w W hw hmean y
  let Z := capacityBlockIndex (N := N) hT hb
  let g (x : TorusSite (b * N)) := (L / b) * Real.exp (-a * torusDist y (Z x))
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hp (x x' : TorusSite (b * N)) :
      |blockCutoff b y x' - blockCutoff b y x| ≤ torusDist x x' * Real.exp (r / 8 * torusDist x x') * g x := by
    by_cases h : blockCutoff b y x ≠ 0 ∨ blockCutoff b y x' ≠ 0
    · have hd := capacity_cutoff_block_dist_of hT hb y x x' h
      rw [abs_sub_comm]
      refine (capacity_cutoff_lipschitz y x x').trans ?_
      have he : 1 ≤ Real.exp (6 * a) * Real.exp (r / 8 * torusDist x x') *
          Real.exp (-a * torusDist y (Z x)) := by
        rw [← Real.exp_add, ← Real.exp_add, Real.one_le_exp_iff]
        have h₁ := mul_le_mul_of_nonneg_left hd ha.le
        have h₂ := mul_le_mul_of_nonneg_right hbr (coercive_dist_nonneg x x')
        linarith only [h₁, h₂,
          show a * (6 + 2 * torusDist x x' / b) = 6 * a + (2 * a / b) * torusDist x x' by ring]
      have hh := mul_le_mul_of_nonneg_left he
        (div_nonneg (coercive_dist_nonneg x x') (by positivity : 0 ≤ (3 : ℝ) * b / 4))
      rw [mul_one] at hh
      refine hh.trans_eq ?_
      dsimp only [g, L]
      ring
    · have h₁ : blockCutoff b y x = 0 := not_ne_iff.mp (fun h' => h (Or.inl h'))
      have h₂ : blockCutoff b y x' = 0 := not_ne_iff.mp (fun h' => h (Or.inr h'))
      rw [h₁, h₂, sub_zero, abs_zero]
      exact mul_nonneg (mul_nonneg (coercive_dist_nonneg x x') (Real.exp_pos _).le)
        (mul_nonneg (div_nonneg hL.le hb₀.le) (Real.exp_pos _).le)
  refine (hP (b * N) w (blockCutoff b y) g hw hp).trans ?_
  rw [← capacity_sum_by_block_of hT hb (fun x => w x * g x ^ 2)]
  have he (z : TorusSite N) :
      ∑ x ∈ univ.filter (inBlock b z), w x * g x ^ 2 =
        (L / b) ^ 2 * Real.exp (-(2 * a) * torusDist y z) *
          ∑ x ∈ univ.filter (inBlock b z), w x := by
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    have hZ : Z x = z := capacityBlockIndex_eq hT hb (mem_filter.mp hx).2
    rw [show g x = (L / b) * Real.exp (-a * torusDist y z) by simp only [g, hZ],
      mul_pow, ← Real.exp_nat_mul]
    push_cast
    rw [show 2 * (-a * torusDist y z) = -(2 * a) * torusDist y z by ring]
    ring
  simp only [he]
  have hsum (z : TorusSite N) : (∑ x ∈ univ.filter (inBlock b z), w x) ≤ (b : ℝ) ^ 4 * W z := by
    have hh := hmean z
    rw [inv_mul_eq_div] at hh
    exact (div_le_iff₀ (pow_pos hb₀ 4)).mp hh |>.trans_eq (mul_comm _ _)
  calc
    _ ≤ B * ∑ z : TorusSite N, (L / b) ^ 2 * Real.exp (-(2 * a) * torusDist y z) * ((b : ℝ) ^ 4 * W z) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (hsum z) (by positivity)) hB.le
    _ = _ := by
      simp only [env, Fin.sum_univ_one, Matrix.cons_val_zero]
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [coercive_dist_comm z y]
      field_simp [hb₀.ne']

end Phi44.Proofs
