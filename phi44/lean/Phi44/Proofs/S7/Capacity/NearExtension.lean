module

public import Phi44.Proofs.S7.Capacity.ExtensionEstimates
import Phi44.Proofs.S7.Ref.TorusDistance
import Mathlib.Tactic.Linarith

/-!
# Extension estimates near a block center

Convert the integer offsets in the Fourier estimate to the actual
sites used in the cutoff comparisons of paper lines 1074 and 1126.
-/

open Matrix Finset

namespace Phi44.Proofs

/-- Site estimates within the support of the outer cutoff and one unit step. -/
public theorem capacity_near_extension {b N : ℕ} [NeZero b] [NeZero N]
    (f : TorusField (b * N)) (h : TorusField N) (a K η : ℝ)
    (he : ∀ (y : TorusSite N) (s : Site), capacityOffsetSize s ≤ 8 * b →
      let H (v : Site) := (b : ℝ) * f (capacityOffsetSite b y v)
      |H s - h y| ≤ K * (capacityOscillation a h y + η * |h y|) ∧
      ∀ v, capacityOffsetSize v ≤ b →
        |H (s + v) - H s| ≤ K * (capacityOffsetSize v / b) * capacityOscillation a h y) :
    (∀ y x, torusDist x (scaleSite b y) ≤ 3 * b + 1 →
      |h y - (b : ℝ) * f x| ≤ K * (capacityOscillation a h y + η * |h y|)) ∧
    (∀ y x k, torusDist x (scaleSite b y) ≤ 3 * b + 1 →
      |(b : ℝ) * f (x + unitSite k) - (b : ℝ) * f x| ≤
        K * capacityOscillation a h y / b) := by
  have hb : (1 : ℝ) ≤ b := Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne b)
  have hc (y : TorusSite N) (x : TorusSite (b * N)) (hx : torusDist x (scaleSite b y) ≤ 3 * b + 1) :
      capacityOffsetSize (capacityDisplacement (scaleSite b y) x) ≤ 8 * b := by
    rw [capacity_displacement_size]
    linarith only [torusDist1_le_two_dist x (scaleSite b y), hb, hx]
  constructor
  · intro y x hx
    have hh := (he y (capacityDisplacement (scaleSite b y) x) (hc y x hx)).1
    dsimp only at hh
    rw [capacity_offset_displacement, abs_sub_comm] at hh
    exact hh
  · intro y x k hx
    let v : Site := Pi.single k 1
    have hv : capacityOffsetSize v = 1 := by
      unfold capacityOffsetSize
      rw [sum_eq_single k]
      · simp [v]
      · intro j _ hj
        simp [v, Pi.single_eq_of_ne hj]
      · simp
    have hcast : (fun i => (v i : ZMod (b * N))) = unitSite k := by
      funext i
      by_cases hi : i = k
      · subst i; simp [v, unitSite]
      · simp [v, unitSite, Pi.single_eq_of_ne hi]
    have hh := (he y (capacityDisplacement (scaleSite b y) x) (hc y x hx)).2 v (hv.trans_le hb)
    dsimp only at hh
    rw [capacity_offset_add, capacity_offset_displacement, hcast, hv] at hh
    exact hh.trans_eq (by ring)

end Phi44.Proofs
