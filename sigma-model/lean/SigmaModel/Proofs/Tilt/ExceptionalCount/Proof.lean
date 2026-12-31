module

public import SigmaModel.Statements.Tilt.Replay
import SigmaModel.Proofs.Tilt.ExceptionalCount.Geometry
import SigmaModel.Proofs.Tilt.ExceptionalCount.Tours
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-! # `TiltExceptionalCount` (P2:L5695–5704) -/

public section

namespace SigmaModel.TiltExceptionalCount

open Compact Hist Tilt

noncomputable section

variable {g : Grid} [LinearOrder g.TestLabel] {n P : ℕ} {C c₀ cPath : ℝ}
  {d : StepData g.X g.Y g.Y g.TestLabel n}

private theorem mem_connectedTouching_iff {y : g.Y} {A : Finset g.TestLabel} :
    A ∈ connectedTouching d y ↔
      Hist.connected d.rules A ∧ ∃ j ∈ A, y ∈ (d.rules j).patch := by
  classical
  simp [connectedTouching]

private theorem card_family_le (hp : RuleProperties d C P c₀ cPath) (y : g.Y) (a : ℕ) :
    ((connectedTouching d y).filter fun A => A.card = a).card ≤
      labelBound C P d.b * labelBound C P d.b ^ (2 * a) := by
  let N := labelBound C P d.b
  let R : g.TestLabel → g.TestLabel → Prop := fun j k =>
    siteDist (d.rules j).centre (d.rules k).centre ≤ 8 * patchRadius C P d.b
  refine (card_connected_family_le R (fun j => by simp [R, siteDist])
    (fun j k h => by
      change siteDist (d.rules k).centre (d.rules j).centre ≤ _
      rw [Bg.PathGeometry.dist_comm]
      exact h)
    (fun j => labelsNear d C P (d.rules j).centre) (fun _ _ h => mem_labelsNear_of_dist h)
    (labelsNear d C P y) _ a N (fun j => card_labelsNear hp _) ?_).trans
    (Nat.mul_le_mul_right _ (card_labelsNear hp y))
  intro A hA
  obtain ⟨hA, hcard⟩ := Finset.mem_filter.mp hA
  obtain ⟨hc, j, hj, hy⟩ := mem_connectedTouching_iff.mp hA
  exact ⟨hcard.le, j, mem_labelsNear_of_touch hp hy, hj,
    fun k hk => reachable_centres hp hc hj hk⟩

/-- The same bound absorbs the two extra steps in the padded walk enumeration. -/
private theorem sum_componentChildren_le (hp : RuleProperties d C P c₀ cPath)
    (hblock : d.block = g.index) (y : g.Y) {a : ℕ} (ha : 1 ≤ a) :
    (∑ A ∈ (connectedTouching d y).filter (fun A => A.card = a),
      (componentChildren d A).card) ≤ (2 * (labelBound C P d.b ^ 3) ^ 2) ^ a := by
  let N := labelBound C P d.b
  let F := (connectedTouching d y).filter fun A => A.card = a
  have hN : 0 < N := one_le_labelBound hp.positive.1 P d.b
  calc
    _ ≤ ∑ _A ∈ F, a * N ^ 3 := Finset.sum_le_sum fun A hA =>
      (card_componentChildren_le hp hblock A).trans_eq (by rw [(Finset.mem_filter.mp hA).2])
    _ = F.card * (a * N ^ 3) := by simp
    _ ≤ (N * N ^ (2 * a)) * (a * N ^ 3) :=
      Nat.mul_le_mul_right _ (card_family_le hp y a)
    _ = a * N ^ (2 * a + 4) := by
      rw [show 2 * a + 4 = 1 + 2 * a + 3 by omega, pow_add, pow_add, pow_one]
      ac_rfl
    _ ≤ 2 ^ a * N ^ (6 * a) :=
      Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_right hN (by omega))
    _ = (2 * (N ^ 3) ^ 2) ^ a := by
      symm
      rw [mul_pow, ← pow_mul, ← pow_mul, ← Nat.mul_assoc]

private theorem patchRadius_le_labelBound (hC : 1 ≤ C) (P : ℕ) (b : ℝ) :
    24 * patchRadius C P b ≤ labelBound C P b ^ 3 := by
  have hf : 0 < ⌊C⌋₊ := Nat.floor_pos.mpr hC
  calc
    _ ≤ (16 * patchRadius C P b + 1) ^ 2 := by
      nlinarith [Nat.zero_le (patchRadius C P b ^ 2)]
    _ ≤ labelBound C P b := Nat.le_mul_of_pos_left _ hf
    _ ≤ labelBound C P b ^ 3 := by
      simpa only [pow_one] using
        (Nat.pow_le_pow_right (one_le_labelBound hC P b) (show 1 ≤ 3 by decide))

private theorem labelBound_cube_le_ceil (hC : 1 ≤ C) (P : ℕ) {b : ℝ} (hb : 1 ≤ b) :
    labelBound C P b ^ 3 ≤ ⌈(1089 * C ^ 3) ^ 3 * (1 + Real.log b) ^ (6 * P)⌉₊ := by
  let W := (1 + Real.log b) ^ P
  have hW : 1 ≤ W := one_le_pow₀ (by linarith [Real.log_nonneg hb])
  have hCW : 1 ≤ C * W := one_le_mul_of_one_le_of_one_le hC hW
  have hr : (patchRadius C P b : ℝ) ≤ 2 * (C * W) := by
    change (⌈C * W⌉₊ : ℝ) ≤ _
    have hceil := Nat.ceil_lt_add_one (zero_le_one.trans hCW)
    linarith
  have hN : (labelBound C P b : ℝ) ≤ (1089 * C ^ 3) * W ^ 2 := by
    push_cast [labelBound]
    calc
      _ ≤ C * (33 * (C * W)) ^ 2 := by
        exact mul_le_mul (Nat.floor_le (zero_le_one.trans hC))
          (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity)
          (zero_le_one.trans hC)
      _ = _ := by ring
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow]
  refine ((pow_le_pow_left₀ (Nat.cast_nonneg _) hN 3).trans_eq ?_).trans (Nat.le_ceil _)
  rw [mul_pow, ← pow_mul]
  dsimp [W]
  rw [← pow_mul, show P * (2 * 3) = 6 * P by omega]

end

end SigmaModel.TiltExceptionalCount

namespace SigmaModel

open TiltExceptionalCount

/-- The number and reach of exceptional steps on a finite coarse torus (P2:L5695–5704). -/
theorem TiltExceptionalCount.proof : TiltExceptionalCount.Stmt := by
  intro C P c₀ cPath hC _ _
  refine ⟨(1089 * C ^ 3) ^ 3, 6 * P, ?_, ?_⟩
  · exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hC))
  intro g _ order n d hp hblock
  dsimp only
  intro y a ha
  have hM := labelBound_cube_le_ceil hC P hp.positive.2.1
  refine ⟨(sum_componentChildren_le hp hblock y ha).trans ?_, ?_⟩
  · exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM 2)) a
  · intro A hA hcard z hz
    obtain ⟨hc, j, hj, hy⟩ := mem_connectedTouching_iff.mp hA
    have hd := componentChildren_dist_le hp hc hj hy hz
    rw [hcard] at hd
    exact hd.trans (Nat.mul_le_mul_right a ((patchRadius_le_labelBound hC P d.b).trans hM))

end SigmaModel
