module

public import SigmaModel.Statements.Pin.Growth
public import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation
public import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff
public import SigmaModel.Proofs.Loc.Score.GoodCharts
public import SigmaModel.Proofs.Tools.SphereBasics.Geometry
public import SigmaModel.Proofs.Cost.FixedRotation.RotationAlgebra

/-! The clipped shortest rotation and rotation-coordinate estimates, L4610–L4635. -/

public section

namespace SigmaModel.PinVerticalProof

open Bg Shortest

/-- The explicit rotation used by pinTransport is isometric and satisfies
the global cap as well as the actual chord estimate. -/
theorem pinRotation_bounds {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/4)
    (a b : Sph n) :
    (∀ v, ‖pinRotation δ a b v‖ = ‖v‖) ∧
    ‖pinRotation δ a b - ContinuousLinearMap.id ℝ (Amb n)‖ ≤ 4 * min δ (dist a b) ∧
    (dist a b ≤ δ → pinRotation δ a b = shortestRotation a b) := by
  let d := ‖(b : Amb n) - a‖
  have hd : d = dist a b := by rw [dist_comm a b, Subtype.dist_eq, dist_eq_norm]
  let χ := Bg.descendingCutoff (δ ^ 2) ((2 * δ) ^ 2) (d ^ 2)
  let v := (a : Amb n) + χ • ((b : Amb n) - a)
  obtain ⟨_, _, hcut⟩ := Bg.RescaledCutoff.proof 0
  obtain ⟨_, hrange, hone, hzero, _⟩ := hcut (δ ^ 2) ((2 * δ) ^ 2) (by nlinarith)
  have hχ : 0 ≤ χ ∧ χ ≤ 1 := hrange _
  have hv : ‖v - (a : Amb n)‖ = χ * d := by
    dsimp [v, d]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hχ.1]
  have hcap : ‖v - (a : Amb n)‖ ≤ 2 * δ := by
    rw [hv]
    by_cases h : 2 * δ ≤ d
    · have hz : χ = 0 := hzero _ (pow_le_pow_left₀ (by positivity) h 2)
      rw [hz, zero_mul]
      positivity
    · exact (mul_le_of_le_one_left (norm_nonneg _) hχ.2).trans (le_of_not_ge h)
  have hdist : ‖v - (a : Amb n)‖ ≤ d := by
    rw [hv]
    exact mul_le_of_le_one_left (norm_nonneg _) hχ.2
  have hvpos : 0 < ‖v‖ := by
    have ht' : ‖(a : Amb n)‖ ≤ ‖v‖ + ‖v - (a : Amb n)‖ := by
      have he := norm_sub_le v (v - (a : Amb n))
      rwa [sub_sub_cancel] at he
    rw [norm_spin] at ht'
    linarith
  let u : Sph n := ⟨‖v‖⁻¹ • v, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne']⟩
  have hnear : dist u a ≤ 4 * δ := by
    change ‖‖v‖⁻¹ • v - (a : Amb n)‖ ≤ _
    exact (LocScore.normalize_near_spin v a hcap hvpos).trans_eq (by ring)
  have hnear' : dist u a ≤ 2 * d := LocScore.normalize_near_spin v a hdist hvpos
  have hi : -1 < inner ℝ (a : Amb n) (u : Amb n) := by
    have h := Tools.inner_ge_half_of_chord a u (by
      rw [← dist_eq_norm, ← Subtype.dist_eq]
      linarith)
    linarith
  have hR : pinRotation δ a b = shortestRotation a u := rfl
  obtain ⟨hiso, _, _, hop, _⟩ := ShortestRotation.proof n a u hi
  refine ⟨by simpa only [hR] using hiso, ?_, ?_⟩
  · rw [hR, hop, dist_comm a u, mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
    exact le_min hnear (by linarith [hnear', hd, dist_nonneg (x := a) (y := b)])
  · intro h
    have hh : d ≤ δ := hd.symm ▸ h
    have hχ' : χ = 1 := hone _ (pow_le_pow_left₀ (norm_nonneg _) hh 2)
    have hvb : v = (b : Amb n) := by simp [v, hχ']
    have hub : u = b := by
      apply Subtype.ext
      change ‖v‖⁻¹ • v = (b : Amb n)
      simp [hvb]
    rw [hR, hub]

end SigmaModel.PinVerticalProof
