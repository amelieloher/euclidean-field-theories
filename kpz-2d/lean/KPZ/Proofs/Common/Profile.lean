module

public import KPZ.Defs.Noise
public import KPZ.Proofs.Foundations.Profile.Continuity
public import KPZ.Proofs.Foundations.Profile.Covariance

/-!
# Continuity of a path profile

For a fixed start time, the profile depends continuously on the end time
and on the path.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

open KPZ.Foundations

namespace KPZ

/-- The end time and path may vary together. -/
theorem continuous_time_profile (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (s : ℝ) :
    Continuous (fun p : ℝ × Path => pathProfile η d v l (Icc s p.1) p.2) := by
  let F (t : ℝ) := pathProfile η d v l (Icc s t)
  let W := periodize l (pairPotential η d v) 0
  let L (t : ℝ) := max (t - s) 0
  have hL : Continuous L := (continuous_id.sub continuous_const).max continuous_const
  have hvol (t : ℝ) : volume (Icc s t) < ∞ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hcov (t u : ℝ) (X : Path) : ⟪F t X, F u X⟫_ℝ = L (min t u) * W := by
    rw [Profile.inner_profile η hd hv hl measurableSet_Icc (hvol t) measurableSet_Icc (hvol u)]
    simp only [sub_self]
    rw [Icc_inter_Icc, sup_idem, integral_const, measureReal_restrict_apply_univ,
      Real.volume_real_Icc, smul_eq_mul]
  have hdist (t u : ℝ) (X : Path) :
      ‖F t X - F u X‖ ^ 2 = L t * W + L u * W - 2 * (L (min t u) * W) := by
    rw [← real_inner_self_eq_norm_sq, real_inner_sub_sub_self, hcov, hcov, hcov, min_self, min_self]
    ring
  rw [continuous_iff_continuousAt]
  intro q
  have hsq : Tendsto (fun p : ℝ × Path => ‖F p.1 p.2 - F q.1 p.2‖ ^ 2) (𝓝 q) (𝓝 0) := by
    simp only [hdist]
    have hc : Continuous (fun t => L t * W + L q.1 * W - 2 * (L (min t q.1) * W)) :=
      ((hL.mul continuous_const).add continuous_const).sub
        (continuous_const.mul ((hL.comp (continuous_id.min continuous_const)).mul continuous_const))
    have hz : L q.1 * W + L q.1 * W - 2 * (L (min q.1 q.1) * W) = 0 := by
      rw [min_self]
      ring
    rw [← hz]
    exact hc.continuousAt.tendsto.comp continuous_fst.continuousAt.tendsto
  have hnorm : Tendsto (fun p : ℝ × Path => ‖F p.1 p.2 - F q.1 p.2‖) (𝓝 q) (𝓝 0) := by
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
  have hdiff : Tendsto (fun p : ℝ × Path => F p.1 p.2 - F q.1 p.2) (𝓝 q) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [sub_zero] using hnorm)
  have hfixed : Continuous (F q.1) :=
    Profile.continuous_profile η hd hv hl measurableSet_Icc (hvol q.1)
  have hfixed' : Tendsto (fun p : ℝ × Path => F q.1 p.2) (𝓝 q) (𝓝 (F q.1 q.2)) :=
    (hfixed.comp continuous_snd).continuousAt
  exact show Tendsto (fun p : ℝ × Path => F p.1 p.2) (𝓝 q) (𝓝 (F q.1 q.2)) from
    by simpa only [sub_add_cancel, zero_add] using hdiff.add hfixed'

end KPZ
