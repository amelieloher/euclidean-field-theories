module

public import Phi44.Proofs.S7.Capacity.Cutoff
public import Phi44.Proofs.S7.Capacity.Paths
import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S7.Ref.ProfileTranslation
import Phi44.Proofs.S7.Ref.TorusDistance
import Phi44.Proofs.S7.Ref.BlockGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cutoff for the local comparison field

Paper lines 1110 and 1126. The comparison multiplier agrees with the
difference of the extension and the block value on the support of the
capacity cutoff. A wider cutoff makes it globally Lipschitz.
-/

open Matrix Finset

namespace Phi44.Proofs

/-- Wider cutoff, equal to one wherever the capacity cutoff is nonzero. -/
@[expose] public noncomputable def capacityOuterCutoff (b : ℕ) {N : ℕ}
    (y : TorusSite N) (x : TorusSite (b * N)) : ℝ :=
  min 1 (max 0 (2 - distToBlock b y x / b))

private theorem capacity_outer_bounds (b : ℕ) {N : ℕ} (y : TorusSite N) (x : TorusSite (b * N)) :
    0 ≤ capacityOuterCutoff b y x ∧ capacityOuterCutoff b y x ≤ 1 :=
  ⟨le_min (by norm_num) (le_max_left ..), min_le_left ..⟩

private theorem capacity_outer_lip {b N : ℕ} [NeZero b] [NeZero N] (y : TorusSite N)
    (x x' : TorusSite (b * N)) :
    |capacityOuterCutoff b y x - capacityOuterCutoff b y x'| ≤ torusDist x x' / b := by
  let d := torusDist x x' / (b : ℝ)
  let a := 2 - distToBlock b y x / b
  let a' := 2 - distToBlock b y x' / b
  have hd : 0 ≤ d := div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  have he : |distToBlock b y x - distToBlock b y x'| ≤ torusDist x x' := by
    obtain ⟨z, hz, he, hle⟩ := capacity_distToBlock_min y x
    obtain ⟨z', hz', he', hle'⟩ := capacity_distToBlock_min y x'
    rw [abs_sub_le_iff]
    exact ⟨by linarith only [hle z' hz', he', coercive_dist_triangle x x' z'],
      by linarith only [hle' z hz, he, coercive_dist_triangle x' x z, coercive_dist_comm x' x]⟩
  have h : |a - a'| ≤ d := by
    dsimp only [a, a', d]
    rw [show (2 : ℝ) - distToBlock b y x / b - (2 - distToBlock b y x' / b) =
      (distToBlock b y x' - distToBlock b y x) / b by rw [sub_div]; ring,
      abs_div, abs_of_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b), abs_sub_comm]
    exact div_le_div_of_nonneg_right he (Nat.cast_nonneg _)
  have clamp {p q : ℝ} (hp : p ≤ q + d) : min 1 (max 0 p) ≤ min 1 (max 0 q) + d := by
    rw [← min_add_add_right]
    refine min_le_min (le_add_of_nonneg_right hd) ?_
    rw [← max_add_add_right]
    exact max_le_max (by simpa only [zero_add] using hd) hp
  rw [abs_sub_le_iff] at h ⊢
  change min 1 (max 0 a) - min 1 (max 0 a') ≤ d ∧
    min 1 (max 0 a') - min 1 (max 0 a) ≤ d
  exact ⟨sub_le_iff_le_add'.mpr (clamp (sub_le_iff_le_add'.mp h.1)),
    sub_le_iff_le_add'.mpr (clamp (sub_le_iff_le_add'.mp h.2))⟩

private theorem capacity_outer_radius {b N : ℕ} [NeZero b] [NeZero N] (y : TorusSite N)
    (x : TorusSite (b * N)) (hx : capacityOuterCutoff b y x ≠ 0) :
    torusDist x (scaleSite b y) < 3 * b := by
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hd : distToBlock b y x < 2 * b := by
    by_contra! h
    apply hx
    unfold capacityOuterCutoff
    rw [max_eq_left (sub_nonpos.mpr ((le_div_iff₀ hb).mpr h))]
    norm_num
  obtain ⟨z, hz, he, _⟩ := capacity_distToBlock_min y x
  linarith only [hd, he, coercive_block_radius y z hz, coercive_dist_triangle x z (scaleSite b y)]

private theorem capacity_outer_mul_cutoff {b N : ℕ} [NeZero b] (y : TorusSite N)
    (x : TorusSite (b * N)) :
    capacityOuterCutoff b y x * blockCutoff b y x = blockCutoff b y x := by
  by_cases hx : blockCutoff b y x = 0
  · rw [hx, mul_zero]
  · have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
    have h : distToBlock b y x < b := by
      by_contra! hi
      exact hx (by
        unfold blockCutoff
        rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi) (by positivity))]
        norm_num)
    have he : 1 ≤ 2 - distToBlock b y x / b := by
      have hh := (div_lt_iff₀ hb).mpr (h.trans_eq (one_mul _).symm)
      linarith only [hh]
    rw [capacityOuterCutoff, min_eq_left (he.trans (le_max_right _ _)), one_mul]

/-- Cutting off a field difference preserves it on the target cutoff
and makes its Lipschitz norm global. -/
public theorem capacity_comparison_cutoff {b N : ℕ} [NeZero b] [NeZero N]
    (y : TorusSite N) (f : TorusField (b * N)) (h : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hval : ∀ x, torusDist x (scaleSite b y) ≤ 3 * b + 1 → |h - (b : ℝ) * f x| ≤ s)
    (hgrad : ∀ x k, torusDist x (scaleSite b y) ≤ 3 * b + 1 →
      |(b : ℝ) * f (x + unitSite k) - (b : ℝ) * f x| ≤ s / b) :
    let a (x : TorusSite (b * N)) := capacityOuterCutoff b y x * (h - (b : ℝ) * f x)
    (∀ x, |a x| ≤ 4 * s) ∧ (∀ x z, |a x - a z| ≤ (4 * s / b) * torusDist x z) ∧
    ∀ x, a x * blockCutoff b y x = (h - (b : ℝ) * f x) * blockCutoff b y x := by
  intro a
  let τ := capacityOuterCutoff b y
  let g (x : TorusSite (b * N)) := h - (b : ℝ) * f x
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have ha (x : TorusSite (b * N)) : |a x| ≤ s := by
    change |τ x * g x| ≤ _
    by_cases h : τ x = 0
    · simpa only [h, zero_mul, abs_zero] using hs
    · have hR := capacity_outer_radius y x h
      rw [abs_mul, abs_of_nonneg (capacity_outer_bounds b y x).1]
      exact (mul_le_mul (capacity_outer_bounds b y x).2 (hval x (hR.le.trans (le_add_of_nonneg_right zero_le_one)))
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hstep (x : TorusSite (b * N)) (k : Fin 4) :
      |a (x + unitSite k) - a x| ≤ 2 * s / b := by
    let x' := x + unitSite k
    by_cases hne : τ x ≠ 0 ∨ τ x' ≠ 0
    · have hd : torusDist x' x ≤ 1 := (torusDist_le_dist1 _ _).trans (by
        simpa only [one_nsmul, Nat.cast_one] using (torusDist1_unit_nsmul_le x 1 k))
      have hr (z : TorusSite (b * N)) (hl : τ z ≠ 0) :
          torusDist x (scaleSite b y) ≤ torusDist x z + 3 * b :=
        (coercive_dist_triangle x z (scaleSite b y)).trans
          (add_le_add le_rfl (capacity_outer_radius y z hl).le)
      have hR : torusDist x (scaleSite b y) ≤ 3 * b + 1 := by
        rcases hne with hx | hx'
        · have hh := capacity_outer_radius y x hx
          linarith only [hh]
        · have hh := hr x' hx'
          rw [coercive_dist_comm x x'] at hh
          linarith only [hh, hd]
      have h : |g x' - g x| ≤ s / b := by
        change |h - (b : ℝ) * f x' - (h - (b : ℝ) * f x)| ≤ _
        rw [show h - (b : ℝ) * f x' - (h - (b : ℝ) * f x) =
          (b : ℝ) * f x - (b : ℝ) * f x' by ring, abs_sub_comm]
        exact hgrad x k hR
      change |τ x' * g x' - τ x * g x| ≤ _
      rw [show τ x' * g x' - τ x * g x =
        τ x' * (g x' - g x) + (τ x' - τ x) * g x by ring]
      refine (abs_add_le ..).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (capacity_outer_bounds b y x').1]
      have h₁ := (mul_le_mul (capacity_outer_bounds b y x').2 h (abs_nonneg _) zero_le_one)
      have h₂ := mul_le_mul ((capacity_outer_lip y x' x).trans (div_le_div_of_nonneg_right hd hb.le))
        (hval x hR) (abs_nonneg _) (div_nonneg zero_le_one hb.le)
      change τ x' * |g x' - g x| + |τ x' - τ x| * |g x| ≤ _
      change τ x' * |g x' - g x| ≤ _ at h₁
      change |τ x' - τ x| * |g x| ≤ _ at h₂
      exact (add_le_add h₁ h₂).trans_eq (by ring)
    · have hx : τ x = 0 := not_ne_iff.mp (fun h => hne (Or.inl h))
      have hx' : τ x' = 0 := not_ne_iff.mp (fun h => hne (Or.inr h))
      change |τ x' * g x' - τ x * g x| ≤ _
      simp only [hx, hx', zero_mul, sub_zero, abs_zero]
      positivity
  refine ⟨fun x => (ha x).trans (by linarith only [hs]), fun x z => ?_, fun x => ?_⟩
  · have hh := capacity_abs_sub_torus_path a z x (B := 2 * s / b) (fun u _ k => hstep u k)
    exact hh.trans ((mul_le_mul_of_nonneg_right (torusDist1_le_two_dist z x) (by positivity)).trans_eq (by
      rw [coercive_dist_comm z x]; ring))
  · change τ x * g x * blockCutoff b y x = g x * blockCutoff b y x
    rw [mul_right_comm, capacity_outer_mul_cutoff, mul_comm]

end Phi44.Proofs
