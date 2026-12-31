module

public import Phi44.Proofs.S7.Capacity.ExtensionKernel
public import Phi44.Proofs.S7.Capacity.PartitionUnity
import Phi44.Proofs.S7.Capacity.Cutoff
import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S7.Coercive.Scalar
import Phi44.Proofs.S7.Ref.BlockGeometry
import Phi44.Proofs.S7.Ref.TorusDistance
import Phi44.Proofs.S7.Ref.ProfileTranslation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted extension columns and their partition

The exponential multiplier consumes only part of the decay of the
extension kernel. Both the localized trial coefficients and the
gradient in the column square estimate use this remaining decay.
-/

open Matrix Finset

namespace Phi44.Proofs

/-- Conversion from coarse to fine center distances with uniform
constants in both directions. -/
public theorem capacity_centers_comparable {b N : ℕ} [NeZero b] [NeZero N] (y z : TorusSite N) :
    (b : ℝ) * torusDist y z ≤ 2 * torusDist (scaleSite b y) (scaleSite b z) ∧
    torusDist (scaleSite b y) (scaleSite b z) ≤ (2 * (b : ℝ)) * torusDist y z := by
  have he : (torusDist1 (scaleSite b y) (scaleSite b z) : ℝ) = (b : ℝ) * torusDist1 y z := by
    rw [torusDist1_scaleSite, Nat.cast_mul]
  constructor
  · calc
      _ ≤ (b : ℝ) * torusDist1 y z :=
        mul_le_mul_of_nonneg_left (torusDist_le_dist1 y z) (Nat.cast_nonneg _)
      _ = _ := he.symm
      _ ≤ _ := torusDist1_le_two_dist _ _
  · calc
      _ ≤ (torusDist1 (scaleSite b y) (scaleSite b z) : ℝ) := torusDist_le_dist1 _ _
      _ = _ := he
      _ ≤ _ := (mul_le_mul_of_nonneg_left (torusDist1_le_two_dist y z) (Nat.cast_nonneg b)).trans_eq (by ring)

/-- A column satisfying the offset extension estimates gives a uniformly
localized weighted column and an associated partition on the plateaux. -/
public theorem capacity_weighted_extension_of (hT : GaussianReference.planeWave.Stmt) {B : ℝ} (hB : 0 < B) :
    ∃ C > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N] (hb : Odd b),
    ∀ (a η : ℝ), 0 < a → 0 ≤ η → η ≤ 1 → 2 * η ≤ a / 2 →
    ∀ (y : TorusSite N) (f ψ : TorusField (b * N)),
    (∀ x x', |ψ x - ψ x'| ≤ (η / (b : ℝ)) * torusDist x x') →
    (∀ (z : TorusSite N) (s : Site), capacityOffsetSize s ≤ 8 * b →
      let H (v : Site) := (b : ℝ) * f (capacityOffsetSite b z v)
      |H s| ≤ B * Real.exp (-a * torusDist z y) ∧
      ∀ v, capacityOffsetSize v ≤ b →
        |H (s + v) - H s| ≤ B * (capacityOffsetSize v / b) * Real.exp (-a * torusDist z y)) →
    let g (x : TorusSite (b * N)) := Real.exp (ψ x) * f x
    let T := C * Real.exp (ψ (scaleSite b y))
    (∀ x k, |g (x + unitSite k) - g x| ≤
      T / (b : ℝ) ^ 2 * Real.exp (-(a / 2) * torusDist y (capacityBlockIndex hT hb x))) ∧
    ∃ F : TorusSite N → TorusField (b * N),
      (∀ x, ∑ z, F z x * blockCutoff b z x = g x) ∧
      (∀ z x, F z x ≠ 0 → blockCutoff b z x ≠ 0) ∧
      (∀ z x, |F z x| ≤ (T / b) * Real.exp (-(a / 2) * torusDist y z)) ∧
      ∀ z x x', |F z x - F z x'| ≤
        ((T / b) * Real.exp (-(a / 2) * torusDist y z) / b) * torusDist x x' := by
  obtain ⟨L, hL, hπ⟩ := capacity_partition_unity_of hT
  let C₀ := B * Real.exp 3
  let C₁ := (2 + Real.exp 1) * C₀
  let C := (L + 4) * C₀ + C₁
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro b N _ _ hb a η ha hη hη₁ hηa y f ψ hψ hExt g T
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hb₁ : (1 : ℝ) ≤ b := Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne b)
  let V (z : TorusSite N) := Real.exp (ψ (scaleSite b y)) * Real.exp (-(a / 2) * torusDist y z)
  have hV (z) : 0 < V z := by dsimp only [V]; positivity
  have hsize (z : TorusSite N) (x : TorusSite (b * N)) (hx : torusDist x (scaleSite b z) ≤ 3 * b) :
      capacityOffsetSize (capacityDisplacement (scaleSite b z) x) ≤ 8 * b := by
    rw [capacity_displacement_size]
    linarith only [torusDist1_le_two_dist x (scaleSite b z), hx, hb₀]
  have hweight (z : TorusSite N) (x : TorusSite (b * N)) (hx : torusDist x (scaleSite b z) ≤ 3 * b) :
      Real.exp (ψ x) * Real.exp (-a * torusDist z y) ≤ Real.exp 3 * V z := by
    have hh := le_abs_self (ψ x - ψ (scaleSite b y)) |>.trans (hψ x (scaleSite b y))
    have hd := (coercive_dist_triangle x (scaleSite b z) (scaleSite b y)).trans
      (add_le_add hx (capacity_centers_comparable z y).2)
    have h := mul_le_mul_of_nonneg_left hd (div_nonneg hη hb₀.le)
    have he : η / (b : ℝ) * (3 * b + 2 * b * torusDist z y) = 3 * η + 2 * η * torusDist z y := by
      field_simp [hb₀.ne']
    rw [he] at h
    dsimp only [V]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [coercive_dist_comm y z]
    linarith only [hh.trans h, hη₁, mul_le_mul_of_nonneg_right hηa (coercive_dist_nonneg z y)]
  have hvalue (z : TorusSite N) (x : TorusSite (b * N)) (hx : torusDist x (scaleSite b z) ≤ 3 * b) :
      |g x| ≤ C₀ / b * V z := by
    have hh := (hExt z (capacityDisplacement (scaleSite b z) x) (hsize z x hx)).1
    dsimp only at hh
    rw [capacity_offset_displacement, abs_mul, abs_of_pos hb₀] at hh
    have h := (le_div_iff₀' hb₀).mpr hh
    rw [show g x = Real.exp (ψ x) * f x by rfl, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_
    have h' := mul_le_mul_of_nonneg_left (hweight z x hx) (div_nonneg hB.le hb₀.le)
    exact (le_of_eq (by ring)).trans (h'.trans_eq (by dsimp only [C₀]; ring))
  have hdel (z : TorusSite N) (x x' : TorusSite (b * N)) (hx : torusDist x (scaleSite b z) ≤ 3 * b)
      (hx' : torusDist x' (scaleSite b z) ≤ 3 * b) (hd : (torusDist1 x x' : ℝ) ≤ b)
      (hD : torusDist x x' ≤ b) :
      |g x' - g x| ≤ C₁ / (b : ℝ) ^ 2 * V z * torusDist x x' := by
    let d := torusDist x x'
    let s := capacityDisplacement (scaleSite b z) x
    let v := capacityDisplacement x x'
    have hvs : capacityOffsetSize v = torusDist1 x x' := by
      rw [capacity_displacement_size, torusDist1_symm]
    have hh := (hExt z s (hsize z x hx)).2 v (hvs.trans_le hd)
    dsimp only at hh
    rw [capacity_offset_add, show s = capacityDisplacement (scaleSite b z) x by rfl,
      capacity_offset_displacement, capacity_displacement_add, ← mul_sub, abs_mul, abs_of_pos hb₀] at hh
    have hgrad := (le_div_iff₀' hb₀).mpr hh
    have hgrad' : Real.exp (ψ x') * |f x' - f x| ≤
        2 * C₀ / (b : ℝ) ^ 2 * V z * d := by
      rw [hvs] at hgrad
      refine (mul_le_mul_of_nonneg_left hgrad (Real.exp_pos _).le).trans ?_
      have h₁ := mul_le_mul_of_nonneg_right (hweight z x' hx')
        (show 0 ≤ B * (torusDist1 x x' / (b : ℝ)) / b by positivity)
      have h₂ := mul_le_mul_of_nonneg_left (torusDist1_le_two_dist x x')
        (show 0 ≤ C₀ / (b : ℝ) ^ 2 * V z by positivity)
      exact (le_of_eq (by ring)).trans (h₁.trans ((le_of_eq (by dsimp only [C₀]; ring)).trans
        (h₂.trans_eq (by ring))))
    have hinc : |Real.exp (ψ x' - ψ x) - 1| ≤ d / b * Real.exp 1 := by
      have h := hψ x' x
      rw [coercive_dist_comm x' x] at h
      have hl : |ψ x' - ψ x| ≤ d / (b : ℝ) :=
        h.trans ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hη₁ hb₀.le)
          (coercive_dist_nonneg _ _)).trans_eq (by dsimp only [d]; ring))
      exact (coercive_exp_sub_one_abs _).trans (mul_le_mul hl (Real.exp_le_exp.mpr
        (hl.trans ((div_le_one hb₀).mpr hD))) (Real.exp_pos _).le
        (div_nonneg (coercive_dist_nonneg x x') hb₀.le))
    have hg : g x' - g x = Real.exp (ψ x') * (f x' - f x) + (Real.exp (ψ x' - ψ x) - 1) * g x := by
      dsimp only [g]
      rw [sub_mul, ← mul_assoc, ← Real.exp_add, sub_add_cancel]
      ring
    rw [hg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (add_le_add hgrad' (mul_le_mul hinc (hvalue z x hx) (abs_nonneg _)
      (mul_nonneg (div_nonneg (coercive_dist_nonneg x x') hb₀.le) (Real.exp_pos _).le))).trans_eq (by
      dsimp only [C₁]; ring)
  obtain ⟨π, hsum, hπb, hπsupp, hπlip⟩ := hπ b N hb
  let F (z : TorusSite N) (x : TorusSite (b * N)) := π z x * g x
  have hsmall (z : TorusSite N) (x : TorusSite (b * N)) (hx : π z x ≠ 0) :
      torusDist x (scaleSite b z) < 2 * b :=
    capacity_cutoff_radius z x (by rw [hπsupp z x hx]; norm_num)
  have hF (z : TorusSite N) (x : TorusSite (b * N)) : |F z x| ≤ C₀ / b * V z := by
    by_cases hz : π z x = 0
    · simp only [F, hz, zero_mul, abs_zero]
      positivity
    · rw [show F z x = π z x * g x by rfl, abs_mul, abs_of_nonneg (hπb z x).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hπb z x).2).trans
        (hvalue z x (by linarith only [hsmall z x hz, hb₀]))
  have hFL (z : TorusSite N) (x x' : TorusSite (b * N)) :
      |F z x - F z x'| ≤ C / (b : ℝ) ^ 2 * V z * torusDist x x' := by
    wlog hx : π z x ≠ 0 generalizing x x'
    · by_cases hx' : π z x' ≠ 0
      · rw [abs_sub_comm, coercive_dist_comm x x']
        exact this x' x hx'
      · simp only [F, not_ne_iff.mp hx, not_ne_iff.mp hx', zero_mul, sub_zero, abs_zero]
        exact mul_nonneg (mul_nonneg (div_nonneg hC.le (sq_nonneg _)) (hV z).le)
          (coercive_dist_nonneg x x')
    let d := torusDist x x'
    by_cases hd : d ≤ (b : ℝ) / 2
    · have hnx : torusDist x (scaleSite b z) ≤ 3 * b := by linarith only [hsmall z x hx, hb₀]
      have hnx' : torusDist x' (scaleSite b z) ≤ 3 * b := by
        have h := coercive_dist_triangle x' x (scaleSite b z)
        rw [coercive_dist_comm x' x] at h
        linarith only [h, hsmall z x hx, hd, hb₀]
      have hD₁ : (torusDist1 x x' : ℝ) ≤ b := by linarith only [torusDist1_le_two_dist x x', hd]
      have hD₂ : d ≤ b := by linarith only [hd, hb₀]
      rw [show F z x - F z x' = (π z x - π z x') * g x' + π z x * (g x - g x') by dsimp only [F]; ring]
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul, abs_of_nonneg (hπb z x).1]
      rw [abs_sub_comm (g x) (g x')]
      have h₁ := mul_le_mul (hπlip z x x') (hvalue z x' hnx') (abs_nonneg _)
        (div_nonneg (mul_nonneg hL.le (coercive_dist_nonneg _ _)) hb₀.le)
      have h₂ := (mul_le_of_le_one_left (abs_nonneg (g x' - g x)) (hπb z x).2).trans
        (hdel z x x' hnx hnx' hD₁ hD₂)
      refine (add_le_add h₁ h₂).trans ?_
      have hCoeff : L * C₀ + C₁ ≤ C := by
        dsimp only [C]
        linarith only [hC₀]
      exact (le_of_eq (by dsimp only [d]; ring)).trans
        ((mul_le_mul_of_nonneg_right hCoeff (show 0 ≤ V z * d / (b : ℝ) ^ 2 by
          exact div_nonneg (mul_nonneg (hV z).le (coercive_dist_nonneg _ _)) (sq_nonneg _))).trans_eq (by ring))
    · have hbound := le_of_lt (lt_of_not_ge hd)
      have hCoeff : 4 * C₀ ≤ C := by dsimp only [C]; nlinarith only [hC₁, mul_nonneg hL.le hC₀.le]
      calc
        _ ≤ |F z x| + |F z x'| := abs_sub _ _
        _ ≤ C₀ / b * V z + C₀ / b * V z := add_le_add (hF z x) (hF z x')
        _ = (4 * C₀ / (b : ℝ) ^ 2 * V z) * (b / 2) := by field_simp [hb₀.ne']; ring
        _ ≤ (4 * C₀ / (b : ℝ) ^ 2 * V z) * d := mul_le_mul_of_nonneg_left hbound (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCoeff (sq_nonneg _)) (hV z).le)
          (coercive_dist_nonneg _ _)
  constructor
  · intro x k
    let z := capacityBlockIndex hT hb x
    let x' := x + unitSite k
    have hx := coercive_block_radius z x (capacityBlockIndex_mem hT hb x)
    have hdx : (torusDist1 x x' : ℝ) ≤ 1 := by
      rw [torusDist1_symm]
      simpa only [x', one_nsmul, Nat.cast_one] using torusDist1_unit_nsmul_le x 1 k
    have hx' := coercive_dist_triangle x' x (scaleSite b z)
    have hd : torusDist x x' ≤ 1 := (torusDist_le_dist1 _ _).trans hdx
    rw [coercive_dist_comm x' x] at hx'
    have hh := hdel z x x' (by linarith only [hx, hb₀]) (by linarith only [hx', hx, hd, hb₁])
      (hdx.trans hb₁) (hd.trans hb₁)
    refine (hh.trans ((mul_le_of_le_one_right (by positivity) hd))).trans ?_
    have hC' : C₁ ≤ C := le_add_of_nonneg_left (mul_nonneg (by positivity) hC₀.le)
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC' (sq_nonneg _)) (hV z).le).trans_eq
      (by dsimp only [T, V, z]; ring)
  · refine ⟨F, fun x => ?_, fun z x hx => ?_, fun z x => ?_, fun z x x' => ?_⟩
    · have hh (z : TorusSite N) : F z x * blockCutoff b z x = π z x * g x := by
        by_cases hz : π z x = 0
        · simp only [F, hz, zero_mul]
        · rw [hπsupp z x hz, mul_one]
      simp only [hh, ← sum_mul, hsum, one_mul]
    · rw [hπsupp z x (fun h => hx (by simp only [F, h, zero_mul]))]
      norm_num
    · have hC' : C₀ ≤ C := by dsimp only [C]; nlinarith only [hC₀, hC₁, mul_nonneg hL.le hC₀.le]
      exact (hF z x).trans ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC' hb₀.le) (hV z).le).trans_eq
        (by dsimp only [T, V]; ring))
    · exact (hFL z x x').trans_eq (by dsimp only [T, V]; ring)

end Phi44.Proofs
