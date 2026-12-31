module

public import SigmaModel.Defs.Spin.Harmonic
public import SigmaModel.Proofs.Spin.Contraction.Scales

/-!
# Seminorm bounds for SpinCentredContraction

L3445–L3454 and L3460–L3470. Compactness permits real-valued seminorm
estimates, and division by the output sizes yields the two contractions.
-/

public section

namespace SigmaModel.SpinContraction

open scoped ENNReal

private theorem one_le_spinSize {S : Finset Lattice} {n : ℕ} (o : S) (b J : ℝ)
    (q : Config S n) : 1 ≤ spinSize o b J q := by
  exact le_self_add

private theorem spinSize_ne_top {S : Finset Lattice} {n : ℕ} (o : S) (b J : ℝ)
    (q : Config S n) : spinSize o b J q ≠ ⊤ := by
  unfold spinSize
  exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, iSup_ne_top fun _ => ENNReal.ofReal_ne_top⟩

/-- A pointwise tangent bound implies the corresponding output seminorm bound. -/
theorem seminorm_le_of_pointwise {S : Finset Lattice} {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (o : S) (b J : ℝ) (m : ℕ)
    (F : (S → Amb n) → E) (B : ℝ≥0∞)
    (h : ∀ q : Config S n, spinGood b 3 q → ∀ u, SpinVelocity o b q u →
      ENNReal.ofReal ‖fderiv ℝ F (Bg.ambientConfig q) u‖ ≤ B * spinSize o b J q ^ m) :
    spinSemi o b J m F ≤ B := by
  refine iSup_le fun q => iSup_le fun hq => iSup_le fun u => iSup_le fun hu => ?_
  exact (ENNReal.div_le_iff (pow_ne_zero m
    (ne_of_gt (zero_lt_one.trans_le (one_le_spinSize o b J q))))
    (ENNReal.pow_ne_top (spinSize_ne_top o b J q))).2 (h q hq u hu)

/-- A convenience form for real-valued moment bounds. -/
theorem seminorm_le_of_real_bound {S : Finset Lattice} {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (o : S) (b J : ℝ) (m : ℕ)
    (F : (S → Amb n) → E) (B : ℝ)
    (h : ∀ q : Config S n, spinGood b 3 q → ∀ u, SpinVelocity o b q u →
      ‖fderiv ℝ F (Bg.ambientConfig q) u‖ ≤ B * (spinSize o b J q).toReal ^ m) :
    spinSemi o b J m F ≤ ENNReal.ofReal B := by
  refine seminorm_le_of_pointwise o b J m F _ fun q hq u hu => ?_
  have hp : 0 ≤ (spinSize o b J q).toReal ^ m := by positivity
  rw [mul_comm, ← ENNReal.ofReal_toReal (a := spinSize o b J q) (spinSize_ne_top o b J q),
    ← ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul hp]
  simpa only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg, mul_comm] using
    ENNReal.ofReal_le_ofReal (h q hq u hu)

/-- The good spin configurations form a compact subset of the ambient finite product. -/
private theorem compact_good_configs {S : Finset Lattice} {n : ℕ} (b : ℝ) :
    IsCompact {p : S → Amb n |
      (∀ y, ‖p y‖ = 1) ∧
      ∀ e ∈ spinBonds S, ‖p e.2 - p e.1‖ ≤ 3 * spinNoise b * Real.log b ^ 2} := by
  let K := {p : S → Amb n | (∀ y, ‖p y‖ = 1) ∧
    ∀ e ∈ spinBonds S, ‖p e.2 - p e.1‖ ≤ 3 * spinNoise b * Real.log b ^ 2}
  have hK : K = (⋂ y : S, {p : S → Amb n | ‖p y‖ = 1}) ∩
      ⋂ e : S × S, ⋂ _ : e ∈ spinBonds S,
        {p : S → Amb n | ‖p e.2 - p e.1‖ ≤ 3 * spinNoise b * Real.log b ^ 2} := by
    ext p
    simp [K]
  refine (isCompact_closedBall (0 : S → Amb n) 1).of_isClosed_subset ?_ ?_
  · change IsClosed K
    rw [hK]
    refine (isClosed_iInter fun y =>
      isClosed_eq (continuous_apply y).norm continuous_const).inter ?_
    exact isClosed_iInter fun e => isClosed_iInter fun _ =>
      isClosed_le ((continuous_apply e.2).sub (continuous_apply e.1)).norm continuous_const
  · intro p hp
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun y => (hp.1 y).le

/-- For a test smooth near the good set, the extended seminorm is finite. -/
theorem seminorm_ne_top {S : Finset Lattice} {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (o : S) (b J : ℝ) (m : ℕ)
    (F : (S → Amb n) → E) (hF : SpinTestNear b F) :
    spinSemi o b J m F ≠ ⊤ := by
  obtain ⟨U, hU, hdiff, hmem⟩ := hF
  let K := {p : S → Amb n | (∀ y, ‖p y‖ = 1) ∧
    ∀ e ∈ spinBonds S, ‖p e.2 - p e.1‖ ≤ 3 * spinNoise b * Real.log b ^ 2}
  have hK : IsCompact K := compact_good_configs b
  have hKU : K ⊆ U := by
    intro p hp
    let q : Config S n := fun y => ⟨p y, mem_sphere_zero_iff_norm.mpr (hp.1 y)⟩
    exact hmem q hp.2
  obtain ⟨B, hB⟩ := hK.bddAbove_image
    ((hdiff.continuousOn_fderiv_of_isOpen hU le_rfl).norm.mono hKU)
  let C := ∑ y : S, |spinNoise b| * euclNorm (y.1 - o.1) ^ 2
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => by positivity
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (seminorm_le_of_real_bound o b J m F (max 0 B * C) fun q hq u hu => ?_)
  have hqK : Bg.ambientConfig q ∈ K := ⟨fun y => by simp [Bg.ambientConfig], hq⟩
  have huC : ‖u‖ ≤ C := by
    refine (pi_norm_le_iff_of_nonneg hC).2 fun y => (hu y).2.trans ?_
    apply (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
    exact Finset.single_le_sum (f := fun z : S => |spinNoise b| * euclNorm (z.1 - o.1) ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ y)
  have hD : ‖fderiv ℝ F (Bg.ambientConfig q)‖ ≤ max 0 B :=
    (hB ⟨_, hqK, rfl⟩).trans (le_max_right _ _)
  have hsize : 1 ≤ (spinSize o b J q).toReal := by
    simpa using ENNReal.toReal_mono (spinSize_ne_top o b J q) (one_le_spinSize o b J q)
  exact ((fderiv ℝ F (Bg.ambientConfig q)).le_opNorm u).trans
    ((mul_le_mul hD huC (norm_nonneg u) (le_max_left _ _)).trans
      (le_mul_of_one_le_right (mul_nonneg (le_max_left _ _) hC) (one_le_pow₀ hsize)))

end SigmaModel.SpinContraction
