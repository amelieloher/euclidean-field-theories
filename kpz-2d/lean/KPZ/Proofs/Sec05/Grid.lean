module

public import KPZ.Statements.Sec05.Grid
import KPZ.Proofs.Sec05.Grid.Gaussian
import KPZ.Proofs.Sec05.Grid.LiftEnergy
import KPZ.Proofs.Sec08.Resolvent.Mollifier

/-!
# Pairs at distance `h`

Lemma 5.9. The two bounds use the same
uniform constant, obtained as the maximum of the close-pair and
lifted Gaussian constants.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ

public theorem pairsAtDistance : PairsAtDistance.Stmt := by
  intro η
  obtain ⟨C₁, _, hclose⟩ := grid_close_pairs η
  obtain ⟨C₂, _, hlift⟩ := grid_lift_energy η
  obtain ⟨G, hG, hgauss⟩ := grid_gaussian_le_energy (a := 1 / 8) (by norm_num)
  refine ⟨max C₁ (G * C₂), ?_⟩
  intro l hl hlt h hh hh₁
  constructor
  · intro A D hA hD
    refine (hclose l hl hlt h hh hh₁ A D hA hD).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg h)) (Real.sqrt_nonneg _)
  · intro A hA B hB hB₂
    have hL : 1 ≤ l.toReal := by exact_mod_cast ENNReal.toReal_mono hlt.ne hl
    have hL₀ : 0 < l.toReal := zero_lt_one.trans_le hL
    obtain ⟨N, hN, hs₀, hs₁⟩ := grid_mesh_size (L := l.toReal) (t := h / 4)
      (by positivity) (by linarith)
    let : NeZero N := ⟨hN.ne'⟩
    have hM : IsProbabilityMeasure (liftedMeans l B A) :=
      grid_liftedMeans_probability hL₀ (zero_lt_one.trans_le hB) A
    have hg := hgauss hL₀ hh (N := N) (by linarith) (liftedMeans l B A)
      (inferInstance : IsFiniteMeasure (liftedMeans l B A))
    have hE := hlift hl hlt hh hh₁ (N := N) (by linarith) A hA hB hB₂
    have hρ : 0 ≤ pairDensity η l h A := by
      unfold pairDensity
      exact integral_nonneg fun _ => integral_nonneg fun _ =>
        tsum_nonneg fun _ => resolvent_rescale_autocorr_nonneg η _
    calc
      _ ≤ G * _ := hg
      _ ≤ G * (C₂ * h ^ 2 * pairDensity η l h A) := mul_le_mul_of_nonneg_left hE hG
      _ = G * C₂ * h ^ 2 * pairDensity η l h A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg h)) hρ

end KPZ
