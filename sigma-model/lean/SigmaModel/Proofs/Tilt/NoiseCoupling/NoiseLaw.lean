module

public import SigmaModel.Proofs.Bg.Laws.Tower.Density
public import SigmaModel.Proofs.Bg.Sphere.Group.Uniform
public import SigmaModel.Proofs.Cal.RestrictedCoupling.NoiseObservation

/-! Radial density transport and finite positive mass for TiltNoiseCoupling (P2:L5597–5603). -/

public section

open MeasureTheory SigmaModel.Bg SigmaModel.Compact
open scoped ENNReal

namespace SigmaModel.TiltNoiseCoupling

/-- The normalized observation law written using the product of the site densities. -/
theorem noiseLaw_eq_density {g : Grid} {n : ℕ} (φ : ℝ → ℝ) (t : Tests) (b : ℝ)
    (v : Config g.X n) :
    g.noiseLaw φ t b v = normalize ((productUnif g.Y n).withDensity
      (fun w => CalRestrictedCoupling.noiseDensity g φ t b (v, w))) := by
  unfold Grid.noiseLaw
  simp only [CalRestrictedCoupling.noiseDensity_eq]

/-- When the block means are nonzero, the observation density has finite positive mass. -/
theorem noise_mass {g : Grid} {n : ℕ} (hn : 0 < n) (φ : ℝ → ℝ)
    {t : Tests} (ht : t.Valid) {b : ℝ} (hb : 0 ≤ b) (v : Config g.X n)
    (hv : ∀ y, g.mean φ v y ≠ 0) :
    let μ := (productUnif g.Y n).withDensity
      (fun w => CalRestrictedCoupling.noiseDensity g φ t b (v, w))
    μ Set.univ ≠ 0 ∧ μ Set.univ ≠ ⊤ := by
  dsimp only
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact ⟨CalRestrictedCoupling.lintegral_noiseDensity_ne_zero hn φ ht hb v hv,
    CalRestrictedCoupling.lintegral_noiseDensity_ne_top hn φ ht hb v⟩

private theorem noiseChord_siteRot {g : Grid} {n : ℕ} {φ : ℝ → ℝ} {v v' : Config g.X n}
    (R : g.Y → Amb n ≃ₗᵢ[ℝ] Amb n)
    (hR : ∀ y, R y (hat (g.mean φ v y)) = hat (g.mean φ v' y))
    (w : Config g.Y n) (y : g.Y) :
    g.noiseChord φ v' (siteRot R w) y = g.noiseChord φ v w y := by
  change ‖R y (w y : Amb n) - hat (g.mean φ v' y)‖ = _
  rw [← hR y, ← map_sub, (R y).norm_map]
  rfl

/-- Independent block isometries sending the normalized means to their partners transport the
observation law. In particular this gives invariance under isometries fixing the means. -/
theorem map_noiseLaw {g : Grid} {n : ℕ} (φ : ℝ → ℝ) (t : Tests) (b : ℝ)
    {v v' : Config g.X n} (R : g.Y → Amb n ≃ₗᵢ[ℝ] Amb n)
    (hR : ∀ y, R y (hat (g.mean φ v y)) = hat (g.mean φ v' y)) :
    (g.noiseLaw φ t b v).map (siteRot R) = g.noiseLaw φ t b v' := by
  let T : Config g.Y n → Config g.Y n := siteRot R
  let μ : Measure (Config g.Y n) := productUnif g.Y n
  let F (q : Config g.X n) (w : Config g.Y n) :=
    CalRestrictedCoupling.noiseDensity g φ t b (q, w)
  have hpres : MeasurePreserving T μ μ := ProductRotation.proof (ι := g.Y) n R
  have hv' : Measurable (F v') :=
    (CalRestrictedCoupling.measurable_noiseDensity (n := n) (g := g) φ t b).comp
      (measurable_prodMk_left (x := v'))
  have heq (w : Config g.Y n) :
      g.noiseWeight φ t b v w = g.noiseWeight φ t b v' (T w) := by
    dsimp only [T, Grid.noiseWeight, Grid.Wzero, Grid.Nzero]
    simp only [noiseChord_siteRot (φ := φ) R hR]
  have hF (q : Config g.X n) (w : Config g.Y n) :
      F q w = ENNReal.ofReal (g.noiseWeight φ t b q w) :=
    CalRestrictedCoupling.noiseDensity_eq φ t b q w
  have hf : F v = F v' ∘ T := by
    funext w
    change F v w = F v' (T w)
    rw [hF, hF, heq]
  have hLaw (q : Config g.X n) : g.noiseLaw φ t b q = normalize (μ.withDensity (F q)) :=
    noiseLaw_eq_density φ t b q
  change (g.noiseLaw φ t b v).map T = g.noiseLaw φ t b v'
  rw [hLaw, hLaw, LawTower.normalize_map _ hpres.measurable, hf,
    LawTower.map_withDensity_comp hpres hv']

end SigmaModel.TiltNoiseCoupling

