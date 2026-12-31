module

public import SigmaModel.Statements.Obs.Law
import SigmaModel.Proofs.Bg.Sphere.Polar.Polar

/-!
# Normaliser

The spherical Gaussian normaliser has the bounds in L773–L775. Rotation invariance
gives independence of the pole in L769–L770.
-/

public section

open MeasureTheory

namespace SigmaModel

private theorem normaliser_dist {n : ℕ} (b : ℝ) (e : Sph n) :
    (∫ v : Sph n, Real.exp (-b * ‖(v : Amb n) - e‖ ^ 2 / 2) ∂sphUnif n) =
      ∫ v : Sph n, Real.exp (-b * dist e v ^ 2 / 2) ∂sphUnif n := by
  simp only [dist_comm e, Subtype.dist_eq, dist_eq_norm_sub]

private theorem normaliser_rotation {n : ℕ} (b : ℝ) (e e' : Sph n) :
    (∫ v : Sph n, Real.exp (-b * dist e' v ^ 2 / 2) ∂sphUnif n) =
      ∫ v : Sph n, Real.exp (-b * dist e v ^ 2 / 2) ∂sphUnif n := by
  obtain ⟨g, hg⟩ := Bg.SpherePolar.exists_spinRotation e e'
  have h := (Bg.SpherePolar.spinRotation_measurePreserving g).integral_comp
    (Bg.SpherePolar.spinRotation g).measurableEmbedding
    (fun v : Sph n => Real.exp (-b * dist e' v ^ 2 / 2))
  simpa only [← hg, Bg.SpherePolar.spinRotation_dist] using h.symm

theorem Normaliser.proof : Normaliser.Stmt := by
  intro n hn
  have hn₁ : 1 ≤ n := by omega
  obtain ⟨c, C, hc, hC, h⟩ := Bg.SpherePolarNormalizer.proof n (by omega)
  refine ⟨c, C, hc, hC, fun b e hb => ?_⟩
  have hcast : (↑(n - 1) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn₁, Nat.cast_one]
  obtain ⟨hl, hu⟩ := h b hb e
  refine ⟨?_, ?_, fun e' => ?_⟩
  · simpa only [hcast, normaliser_dist] using hl
  · simpa only [hcast, normaliser_dist] using hu
  · simpa only [normaliser_dist] using normaliser_rotation b e e'

end SigmaModel
