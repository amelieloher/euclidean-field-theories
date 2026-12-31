module

public import KPZ.Proofs.Foundations.Bridge.Schauder
public import KPZ.Proofs.Foundations.Bridge.Coefficients

/-!
# The supremum of the bridge series is controlled by its level maxima

If `g` makes the Lévy–Ciesielski series summable and `amp_n · max_k ‖g_{n,k}‖ ≤ w_n` for all `n`,
then `‖levyCiesielski g‖ ≤ ∑ w_n`. Each level `n` has the sup-norm bound of `level_partial_bound`.
-/

namespace KPZ.Foundations.BridgeTail

open KPZ Foundations.Bridge MeasureTheory
open scoped unitInterval

noncomputable section

/-- The largest norm of a coefficient of level `n`. -/
@[expose] public def lvlMax (g : ℕ → Plane) (n : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (2 ^ n) => ‖g (levelIndex ⟨n, k⟩)‖)

public theorem norm_le_lvlMax (g : ℕ → Plane) (n : ℕ) (k : Fin (2 ^ n)) :
    ‖g (levelIndex ⟨n, k⟩)‖ ≤ lvlMax g n :=
  Finset.le_sup' (fun k : Fin (2 ^ n) => ‖g (levelIndex ⟨n, k⟩)‖) (Finset.mem_univ k)

public theorem lvlMax_le {g : ℕ → Plane} {n : ℕ} {x : ℝ}
    (h : ∀ k : Fin (2 ^ n), ‖g (levelIndex ⟨n, k⟩)‖ ≤ x) : lvlMax g n ≤ x :=
  (Finset.sup'_le_iff _ _).2 fun k _ => h k

private theorem lvlMax_nonneg (g : ℕ → Plane) (n : ℕ) : 0 ≤ lvlMax g n :=
  (norm_nonneg _).trans (norm_le_lvlMax g n ⟨0, by positivity⟩)

private def levelPath (g : ℕ → Plane) (n : ℕ) : C(unitInterval, Plane) :=
  ∑ k : Fin (2 ^ n), schauderPath (levelIndex ⟨n, k⟩ + 1) (g (levelIndex ⟨n, k⟩))

private theorem levelPath_norm (g : ℕ → Plane) (n : ℕ) :
    ‖levelPath g n‖ ≤ schauderAmp n * lvlMax g n := by
  classical
  have hb : 0 ≤ schauderAmp n * lvlMax g n :=
    mul_nonneg (schauderAmp_pos n).le (lvlMax_nonneg _ _)
  apply (ContinuousMap.norm_le _ hb).2
  intro t
  simp only [levelPath, ContinuousMap.sum_apply]
  have hterm (k : Fin (2 ^ n)) :
      ‖(schauderPath (levelIndex ⟨n, k⟩ + 1) (g (levelIndex ⟨n, k⟩))) t‖ ≤
        schauderAmp n * lvlMax g n := by
    change ‖schauder (levelIndex ⟨n, k⟩ + 1) t • g (levelIndex ⟨n, k⟩)‖ ≤ _
    rw [schauder_levelIndex, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (schauder_nonneg _ _ _)]
    exact mul_le_mul (schauder_le_amp _ _ _) (norm_le_lvlMax _ _ _) (norm_nonneg _)
      (schauderAmp_pos _).le
  by_cases h : ∃ k : Fin (2 ^ n), levelSchauder n k t ≠ 0
  · obtain ⟨k, hk⟩ := h
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · exact hterm k
    · intro k' _ hne
      change schauder (levelIndex ⟨n, k'⟩ + 1) t • g (levelIndex ⟨n, k'⟩) = 0
      rw [schauder_levelIndex, show levelSchauder n k' t = 0 from by
        by_contra hz
        exact hne (Fin.ext (schauder_unique hz hk)), zero_smul]
  · push Not at h
    rw [Finset.sum_eq_zero fun k _ => by
      change schauder (levelIndex ⟨n, k⟩ + 1) t • g (levelIndex ⟨n, k⟩) = 0
      rw [schauder_levelIndex, h k, zero_smul], norm_zero]
    exact hb

private theorem hasSum_levelPath (g : ℕ → Plane)
    (hg : Summable (fun m => schauderPath (m + 1) (g m))) :
    HasSum (levelPath g) (levyCiesielski g) :=
  (levelIndex.hasSum_iff.mpr hg.hasSum).sigma (fun _ => hasSum_fintype _)

/-- The sup norm of the Lévy–Ciesielski series is at most the sum of the weighted level maxima. -/
public theorem norm_levyCiesielski_le (g : ℕ → Plane)
    (hg : Summable (fun m => schauderPath (m + 1) (g m))) {w : ℕ → ℝ} {s : ℝ}
    (hw : HasSum w s) (h : ∀ n, schauderAmp n * lvlMax g n ≤ w n) :
    ‖levyCiesielski g‖ ≤ s :=
  (hasSum_levelPath g hg).norm_le_of_bounded hw fun n => (levelPath_norm g n).trans (h n)

end

end KPZ.Foundations.BridgeTail
