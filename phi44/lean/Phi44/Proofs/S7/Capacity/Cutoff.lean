module

public import Phi44.Defs.S7.Capacity
import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S7.Ref.BlockGeometry
import Phi44.Proofs.S7.Capacity.Weighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block cutoffs for the IMS estimates

Paper lines 1015 and 1093–1097. The cutoff is Lipschitz and the number
of cutoffs meeting a fixed fine site is uniformly bounded.
-/

open Matrix Finset
open scoped Matrix

namespace Phi44.Proofs

public theorem capacity_distToBlock_min {b N : ℕ} [NeZero b] [NeZero N]
    (y : TorusSite N) (x : TorusSite (b * N)) :
    ∃ z, inBlock b y z ∧ distToBlock b y x = torusDist x z ∧
      ∀ w, inBlock b y w → distToBlock b y x ≤ torusDist x w := by
  classical
  let B : Finset (TorusSite (b * N)) := univ.filter (inBlock b y)
  have hc : scaleSite b y ∈ B := by
    have hb : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have he : torusDistInf (scaleSite b y) (scaleSite b y) = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact Finset.sup_le (fun k _ => by simp [cdist])
    unfold inBlock
    rw [he, Nat.cast_zero]
    positivity
  obtain ⟨z, hz, hmin⟩ := exists_min_image B (torusDist x) ⟨_, hc⟩
  have hz' := (mem_filter.mp hz).2
  have hleast : IsLeast ((torusDist x) '' {z | inBlock b y z}) (torusDist x z) := by
    refine ⟨⟨z, hz', rfl⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hmin w (mem_filter.mpr ⟨mem_univ _, hw⟩)
  exact ⟨z, hz', hleast.csInf_eq, fun w hw => hleast.csInf_eq.trans_le (hleast.2 ⟨w, hw, rfl⟩)⟩

private theorem capacity_blockDistance_lipschitz {b N : ℕ} [NeZero b] [NeZero N]
    (y : TorusSite N) (x x' : TorusSite (b * N)) :
    |distToBlock b y x - distToBlock b y x'| ≤ torusDist x x' := by
  obtain ⟨z, hz, he, hle⟩ := capacity_distToBlock_min y x
  obtain ⟨z', hz', he', hle'⟩ := capacity_distToBlock_min y x'
  rw [abs_sub_le_iff]
  constructor
  · linarith only [hle z' hz', he', coercive_dist_triangle x x' z']
  · linarith only [hle' z hz, he, coercive_dist_triangle x' x z, coercive_dist_comm x' x]

public theorem capacity_cutoff_bounds {b N : ℕ} (y : TorusSite N) (x : TorusSite (b * N)) :
    0 ≤ blockCutoff b y x ∧ blockCutoff b y x ≤ 1 :=
  ⟨le_min (by norm_num) (le_max_left ..), min_le_left ..⟩

public theorem capacity_cutoff_lipschitz {b N : ℕ} [NeZero b] [NeZero N] (y : TorusSite N)
    (x x' : TorusSite (b * N)) :
    |blockCutoff b y x - blockCutoff b y x'| ≤ torusDist x x' / (3 * b / 4) := by
  have hb : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
  let d : ℝ := torusDist x x' / (3 * b / 4)
  have hd : 0 ≤ d := div_nonneg (Real.sqrt_nonneg _) (by positivity)
  let a : ℝ := (b - distToBlock b y x) / (3 * b / 4)
  let a' : ℝ := (b - distToBlock b y x') / (3 * b / 4)
  have h : |a - a'| ≤ d := by
    dsimp [a, a', d]
    rw [← sub_div, show (b : ℝ) - distToBlock b y x - (b - distToBlock b y x') =
      distToBlock b y x' - distToBlock b y x by ring, abs_div, abs_of_pos (by positivity : 0 < (3 : ℝ) * b / 4),
      abs_sub_comm]
    exact div_le_div_of_nonneg_right (capacity_blockDistance_lipschitz y x x') (by positivity)
  have clamp {p q : ℝ} (hp : p ≤ q + d) : min 1 (max 0 p) ≤ min 1 (max 0 q) + d := by
    rw [← min_add_add_right]
    refine min_le_min (le_add_of_nonneg_right hd) ?_
    rw [← max_add_add_right]
    exact max_le_max (by linarith) hp
  rw [abs_sub_le_iff] at h ⊢
  change min 1 (max 0 a) - min 1 (max 0 a') ≤ d ∧
    min 1 (max 0 a') - min 1 (max 0 a) ≤ d
  exact ⟨sub_le_iff_le_add'.mpr (clamp (sub_le_iff_le_add'.mp h.1)),
    sub_le_iff_le_add'.mpr (clamp (sub_le_iff_le_add'.mp h.2))⟩

/-- The block cutoff equals one on the quarter-block neighborhood. -/
public theorem capacity_cutoff_one {b N : ℕ} [NeZero b] (y : TorusSite N)
    (x : TorusSite (b * N)) (hx : distToBlock b y x ≤ (b : ℝ) / 4) :
    blockCutoff b y x = 1 := by
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have he : 1 ≤ ((b : ℝ) - distToBlock b y x) / (3 * b / 4) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [hx])
  unfold blockCutoff
  exact min_eq_left (he.trans (le_max_right _ _))

/-- The support lies within twice the block side of the center. -/
public theorem capacity_cutoff_radius {b N : ℕ} [NeZero b] [NeZero N] (y : TorusSite N)
    (x : TorusSite (b * N)) (hx : blockCutoff b y x ≠ 0) :
    torusDist x (scaleSite b y) < 2 * b := by
  have hd : distToBlock b y x < b := by
    by_contra! h
    apply hx
    unfold blockCutoff
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by positivity))]
    norm_num
  obtain ⟨z, hz, he, _⟩ := capacity_distToBlock_min y x
  have hr := coercive_block_radius y z hz
  linarith only [hd, he, hr, coercive_dist_triangle x z (scaleSite b y)]

/-- At each fine site only a bounded number of cutoffs can be nonzero. -/
public theorem capacity_cutoff_overlap :
    ∃ C > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N] (x : TorusSite (b * N)),
      ((univ.filter fun y : TorusSite N => blockCutoff b y x ≠ 0).card : ℝ) ≤ C := by
  obtain ⟨K, hK, hm⟩ := capacity_exp_mass (by norm_num : (0 : ℝ) < 1)
  refine ⟨Real.exp 8 * K, by positivity, ?_⟩
  intro b N _ _ x
  classical
  let A := univ.filter fun y : TorusSite N => blockCutoff b y x ≠ 0
  by_cases hA : A.Nonempty
  · obtain ⟨y, hy⟩ := hA
    have hy' := capacity_cutoff_radius y x (mem_filter.mp hy).2
    have hball (z : TorusSite N) (hz : z ∈ A) : torusDist y z ≤ 8 := by
      have hz' := capacity_cutoff_radius z x (mem_filter.mp hz).2
      have ht := coercive_dist_triangle (scaleSite b y) x (scaleSite b z)
      rw [coercive_dist_comm (scaleSite b y) x] at ht
      have hl := torusDist1_le_two_dist (scaleSite b y) (scaleSite b z)
      rw [torusDist1_scaleSite, Nat.cast_mul] at hl
      have h := torusDist_le_dist1 y z
      have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
      have hh := mul_le_mul_of_nonneg_left h hb.le
      by_contra! hbig
      nlinarith only [hy', hz', ht, hl, hh, mul_pos hb (sub_pos.mpr hbig)]
    change (A.card : ℝ) ≤ _
    calc
      _ = ∑ _z ∈ A, (1 : ℝ) := by simp
      _ ≤ ∑ z ∈ A, Real.exp 8 * Real.exp (-(1 : ℝ) * torusDist y z) :=
        sum_le_sum fun z hz => by
          rw [← Real.exp_add, Real.one_le_exp_iff]
          linarith only [hball z hz]
      _ ≤ _ := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ => (Real.exp_pos _).le)).trans (hm N y)
  · have h0 := not_nonempty_iff_eq_empty.mp hA
    change (A.card : ℝ) ≤ _
    simp only [h0, card_empty, Nat.cast_zero]
    positivity

end Phi44.Proofs
