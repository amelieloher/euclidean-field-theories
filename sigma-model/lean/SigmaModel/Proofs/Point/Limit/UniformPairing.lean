module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! Uniform convergence of pairings on compact families, for L7458–L7463. -/

public section

open Filter
open scoped Topology InnerProductSpace

namespace SigmaModel.PointLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem pairing_bound (B : E →L[ℂ] E) {K : ℝ} (hB : ‖B‖ ≤ K)
    (x y : E) : ‖⟪x, B y⟫_ℂ‖ ≤ K * ‖x‖ * ‖y‖ := by
  calc
    _ ≤ ‖x‖ * ‖B y‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (K * ‖y‖) := mul_le_mul_of_nonneg_left
      ((B.le_opNorm y).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

/-- Bounded matrix elements that converge on a dense set converge on all pairs. -/
theorem pairing_tendsto_of_dense {D : Type*} (d : D → E) (hd : DenseRange d)
    (B : ℕ → E →L[ℂ] E) (B₀ : E →L[ℂ] E)
    (K : ℝ) (hK : 0 < K) (hB : ∀ᶠ R in atTop, ‖B R‖ ≤ K) (hB₀ : ‖B₀‖ ≤ K)
    (h : ∀ a b : D, Tendsto (fun R => ⟪d a, B R (d b)⟫_ℂ) atTop (𝓝 ⟪d a, B₀ (d b)⟫_ℂ))
    (x y : E) : Tendsto (fun R => ⟪x, B R y⟫_ℂ) atTop (𝓝 ⟪x, B₀ y⟫_ℂ) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := min 1 (ε / (8 * K * (‖x‖ + ‖y‖ + 1)))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨a, ha⟩ := hd.exists_dist_lt x hη
  obtain ⟨b, hb⟩ := hd.exists_dist_lt y hη
  rw [dist_eq_norm] at ha hb
  have hda : ‖x - d a‖ < η := by simpa [norm_sub_rev] using ha
  have hdb : ‖y - d b‖ < η := by simpa [norm_sub_rev] using hb
  have ha' : ‖d a‖ ≤ ‖x‖ + 1 := by
    calc
      _ ≤ ‖d a - x‖ + ‖x‖ := by simpa using norm_sub_le_norm_sub_add_norm_sub (d a) x 0
      _ ≤ _ := by
        rw [norm_sub_rev]
        have hη₁ : η ≤ 1 := min_le_left _ _
        linarith
  have hη' : η * (8 * K * (‖x‖ + ‖y‖ + 1)) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have herr (L : E →L[ℂ] E) (hL : ‖L‖ ≤ K) :
      ‖⟪x, L y⟫_ℂ - ⟪d a, L (d b)⟫_ℂ‖ ≤ ε / 4 := by
    rw [show ⟪x, L y⟫_ℂ - ⟪d a, L (d b)⟫_ℂ =
        ⟪x - d a, L y⟫_ℂ + ⟪d a, L (y - d b)⟫_ℂ by
      simp [inner_sub_left, inner_sub_right]]
    calc
      _ ≤ ‖⟪x - d a, L y⟫_ℂ‖ + ‖⟪d a, L (y - d b)⟫_ℂ‖ := norm_add_le _ _
      _ ≤ K * η * ‖y‖ + K * (‖x‖ + 1) * η := by
        apply add_le_add
        · exact (pairing_bound L hL _ _).trans
            (by gcongr)
        · exact (pairing_bound L hL _ _).trans (by gcongr)
      _ = η * (8 * K * (‖x‖ + ‖y‖ + 1)) / 8 := by ring
      _ ≤ ε / 4 := by linarith
  filter_upwards [hB, (Metric.tendsto_nhds.mp (h a b)) (ε / 2) (by positivity)] with R hR hnear
  rw [dist_eq_norm] at hnear ⊢
  calc
    _ ≤ ‖⟪x, B R y⟫_ℂ - ⟪d a, B R (d b)⟫_ℂ‖ +
        ‖⟪d a, B R (d b)⟫_ℂ - ⟪d a, B₀ (d b)⟫_ℂ‖ +
        ‖⟪d a, B₀ (d b)⟫_ℂ - ⟪x, B₀ y⟫_ℂ‖ := by
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ _ _) le_rfl)
    _ < ε := by
      rw [norm_sub_rev ⟪d a, B₀ (d b)⟫_ℂ]
      linarith [herr (B R) hR, herr B₀ hB₀]

/-- Pointwise convergence of uniformly bounded matrix elements is uniform on compact sets
in the second variable. -/
theorem pairing_uniform_of_compact
    (B : ℕ → E →L[ℂ] E) (B₀ : E →L[ℂ] E) (K : ℝ) (hK : 0 < K)
    (hB : ∀ᶠ R in atTop, ‖B R‖ ≤ K) (hB₀ : ‖B₀‖ ≤ K)
    (x : E) (S : Set E) (hS : IsCompact S)
    (h : ∀ y, Tendsto (fun R => ⟪x, B R y⟫_ℂ) atTop (𝓝 ⟪x, B₀ y⟫_ℂ))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ y ∈ S, ‖⟪x, B R y⟫_ℂ - ⟪x, B₀ y⟫_ℂ‖ ≤ ε := by
  let η := ε / (4 * K * (‖x‖ + 1))
  have hη : 0 < η := by positivity
  obtain ⟨s, hs⟩ := hS.finite_cover_balls hη
  classical
  have hnear : ∀ᶠ R in atTop, ∀ z ∈ s,
      ‖⟪x, B R z⟫_ℂ - ⟪x, B₀ z⟫_ℂ‖ < ε / 2 :=
    (hs.2.1.eventually_all).mpr fun z _ => by
      simpa only [dist_eq_norm] using
        (Metric.tendsto_nhds.mp (h z)) (ε / 2) (by positivity)
  filter_upwards [hB, hnear] with R hR hnear
  intro y hy
  obtain ⟨z, hz, hdist⟩ := Set.mem_iUnion₂.mp (hs.2.2 hy)
  have hdy : ‖y - z‖ ≤ η := by simpa only [dist_eq_norm] using (Metric.mem_ball.mp hdist).le
  have herr (L : E →L[ℂ] E) (hL : ‖L‖ ≤ K) :
      ‖⟪x, L y⟫_ℂ - ⟪x, L z⟫_ℂ‖ ≤ ε / 4 := by
    rw [← inner_sub_right, ← map_sub]
    refine (pairing_bound L hL _ _).trans ?_
    have hηeq : (4 * K * (‖x‖ + 1)) * η = ε := by
      dsimp [η]
      field_simp
    calc
      _ ≤ K * (‖x‖ + 1) * η := by gcongr; linarith
      _ = ε / 4 := by nlinarith only [hηeq]
  calc
    _ ≤ ‖⟪x, B R y⟫_ℂ - ⟪x, B R z⟫_ℂ‖ +
        ‖⟪x, B R z⟫_ℂ - ⟪x, B₀ z⟫_ℂ‖ + ‖⟪x, B₀ z⟫_ℂ - ⟪x, B₀ y⟫_ℂ‖ :=
      (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ _ _) le_rfl)
    _ ≤ ε := by
      rw [norm_sub_rev ⟪x, B₀ z⟫_ℂ]
      linarith [herr (B R) hR, herr B₀ hB₀, hnear z hz]

end SigmaModel.PointLimit

