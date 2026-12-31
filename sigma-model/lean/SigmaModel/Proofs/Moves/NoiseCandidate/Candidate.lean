module

public import SigmaModel.Proofs.Moves.NoiseCandidate.Jacobian
public import SigmaModel.Proofs.Moves.InitialSelectors.Candidate

/-!
# CompactNoiseCandidate: candidate and path clauses (P2:L1708–1722)

The constant `B` collects the bounds of order ten of the maps, of order nine of the weight and
of the area Jacobian. It does not depend on the grid.
-/

public section

open MeasureTheory SigmaModel.Compact Set

namespace SigmaModel.CompactNoiseCandidate

open SigmaModel.MovesMixture SigmaModel.MovesInitialSelectors

variable {n : ℕ} (hn : 3 ≤ n) {φ : ℝ → ℝ} {g : Grid} {δ ν B : ℝ} {Y : g.Y}

theorem abs_t₀ : |t₀| ≤ t₀ := (abs_of_pos t₀_pos).le

theorem abs_time {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : |t₀ * t| ≤ t₀ := by
  rw [abs_of_nonneg (mul_nonneg t₀_pos.le h0)]
  exact mul_le_of_le_one_right t₀_pos.le h1

/-! ### The maps and the weight -/

theorem smoothMaps_rule
    (hj : ∀ η : ℝ, |η| ≤ t₀ →
      smoothBound (fun r x => (stateMap (tri hn g φ Y η) r x : Amb n)) 10 B)
    (hA : ∀ η : ℝ, |η| ≤ t₀ → ∀ q, B⁻¹ ≤ areaJac (stateMap (tri hn g φ Y η)) q ∧
      areaJac (stateMap (tri hn g φ Y η)) q ≤ B)
    (hm : ∀ m : ℕ, ∃ D : ℝ, ∀ η : ℝ, |η| ≤ t₀ →
      smoothBound (fun r x => (stateMap (tri hn g φ Y η) r x : Amb n)) m D) :
    (rule hn g φ δ ν Y).SmoothMaps B := by
  have h1 : |t₀| ≤ t₀ := abs_t₀
  have h2 : |(-t₀)| ≤ t₀ := by rw [abs_neg]; exact abs_t₀
  refine ⟨fun mark => ?_, fun m => ?_⟩
  · dsimp only
    rw [rule_map_symm, rule_map]
    exact ⟨hj _ h1, hj _ h2, fun q => ⟨(hA _ h1 q).1, (hA _ h1 q).2,
      (hA _ h2 q).1, (hA _ h2 q).2⟩⟩
  · obtain ⟨D, hD⟩ := hm m
    refine ⟨D, fun mark => ?_⟩
    rw [rule_map_symm, rule_map]
    exact ⟨hD _ h1, hD _ h2⟩

theorem weightBounds_rule (hB : 1 ≤ B)
    (h9 : smoothBound (fun r : Config (g.X ⊕ g.Y) n => weight g φ δ ν Y (splitState r)) 9 B)
    (hm : ∀ m : ℕ, ∃ D : ℝ,
      smoothBound (fun r : Config (g.X ⊕ g.Y) n => weight g φ δ ν Y (splitState r)) m D) :
    (rule hn g φ δ ν Y).WeightBounds 1 B := by
  have h1 : B * (1 : ℝ) ^ B = B := by rw [Real.one_rpow, mul_one]
  refine ⟨?_, fun r mark => (weightForm_le_one _ _ _ _).trans hB, fun mark => ?_, fun k => ?_⟩
  · rw [h1]
    exact smoothBound_const 1 B 9 (by rwa [abs_one])
  · rw [h1]
    exact h9
  · obtain ⟨D, hD⟩ := hm k
    exact ⟨D, fun _ => hD⟩

/-! ### The paths -/

theorem timeAt_mul (Y Z : g.Y) (η t : ℝ) : timeAt g Y (η * t) Z = timeAt g Y η Z * t := by
  unfold timeAt
  split_ifs <;> simp

theorem tri_obs_coe (Y Z : g.Y) (t : ℝ) (r : Config g.X n × Config g.Y n) :
    ((tri hn g φ Y (t₀ * t) r).2 Z : Amb n) =
      projectedFlow (timeAt g Y t₀ Z * meanCut (g.mean φ r.1 Z)) t
        (dir hn (g.mean φ r.1 Z)) (r.2 Z) := by
  rw [tri_snd, spinMap, flowSphere_coe, timeAt_mul, projectedFlow_scale (_ * _)]
  congr 1
  ring

theorem time_bounds (Y Z : g.Y) (m : Amb n) :
    0 ≤ timeAt g Y t₀ Z * meanCut m ∧ timeAt g Y t₀ Z * meanCut m ≤ t₀ := by
  have h : 0 ≤ timeAt g Y t₀ Z ∧ timeAt g Y t₀ Z ≤ t₀ := by
    unfold timeAt
    split_ifs
    · exact ⟨t₀_pos.le, le_rfl⟩
    · exact ⟨le_rfl, t₀_pos.le⟩
  exact ⟨mul_nonneg h.1 (meanCut_nonneg _),
    (mul_le_of_le_one_right h.1 (meanCut_le_one _)).trans h.2⟩

theorem pathMaps_rule (hB : 1 ≤ B)
    (hA : ∀ η : ℝ, |η| ≤ t₀ → ∀ q, areaJac (stateMap (tri hn g φ Y η)) q ≤ B) :
    (rule hn g φ δ ν Y).PathMaps B := by
  refine ⟨fun mark r => ⟨?_, ?_⟩, fun mark t h0 h1 => ?_, fun mark r x => ?_,
    fun mark r s t _ _ _ _ x => ?_⟩
  · rw [rule_path, mul_zero, tri_zero]
  · rw [rule_path, mul_one, rule_map]
  · have ht : |t₀ * t| ≤ t₀ := abs_time h0 h1
    have ht' : |(-(t₀ * t))| ≤ t₀ := by rwa [abs_neg]
    refine ⟨Equiv.refl _, fun q => obsMap hn g φ Y (t₀ * t) q,
      fun r => ⟨rfl, ?_, fun x _ => rfl, fun Z hZ => ?_⟩, blockwise_tri hn g φ _, ?_,
      contDiffOn_radialMap_tri hn g φ Y _, ?_, ?_⟩
    · change tri hn g φ Y (t₀ * -t) r = (tri hn g φ Y (t₀ * t)).symm r
      rw [tri_symm, mul_neg]
    · have h : Z ≠ Y := fun h => hZ (Finset.mem_singleton.mpr h)
      exact tri_other hn g φ h _ r
    · change Blockwise g.index id (tri hn g φ Y (t₀ * t)).symm
      rw [tri_symm]
      exact blockwise_tri hn g φ _
    · change ContDiffOn ℝ (⊤ : ℕ∞) (radialMap (stateMap (tri hn g φ Y (t₀ * t)).symm)) _
      rw [tri_symm]
      exact contDiffOn_radialMap_tri hn g φ Y _
    · intro q
      change areaJac (stateMap (tri hn g φ Y (t₀ * t)).symm) q ≤ B
      rw [tri_symm]
      exact hA _ ht' q
  · cases x with
    | inl x => exact (contDiff_const (c := (r.1 x : Amb n)) : ContDiff ℝ (⊤ : ℕ∞) fun _ : ℝ => _)
    | inr Z =>
      have he : (fun t => (joinState ((rule hn g φ δ ν Y).path mark t r) (.inr Z) : Amb n)) =
          fun t => projectedFlow (timeAt g Y t₀ Z * meanCut (g.mean φ r.1 Z)) t
            (dir hn (g.mean φ r.1 Z)) (r.2 Z) :=
        funext fun t => tri_obs_coe hn Y Z t r
      rw [he]
      exact contDiff_projectedFlow _ _ _
  · cases x with
    | inl x =>
      change ‖(r.1 x : Amb n) - r.1 x‖ ≤ B * |s - t|
      rw [sub_self, norm_zero]
      exact mul_nonneg (zero_le_one.trans hB) (abs_nonneg _)
    | inr Z =>
      change ‖((tri hn g φ Y (t₀ * s) r).2 Z : Amb n) - (tri hn g φ Y (t₀ * t) r).2 Z‖ ≤
        B * |s - t|
      rw [tri_obs_coe, tri_obs_coe]
      obtain ⟨h0, h1⟩ := time_bounds (n := n) Y Z (g.mean φ r.1 Z)
      refine projectedFlow_lipschitz h0 ?_ _ _ s t
      have : t₀ = 1 / 2 := rfl
      linarith

end SigmaModel.CompactNoiseCandidate
