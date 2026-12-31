module

public import Phi44.Statements.Foundations.S9.Correlation
import Phi44.Proofs.S9.GHS.Cumulant
import Phi44.Proofs.S9.GHS.Energy

/-!
# Griffiths–Hurst–Sherman for the torus quartic potential

This supplies the inequality cited in Proposition 9.3, Step 1
(paper line 2822), using four independent copies of the finite-volume law.
-/

open MeasureTheory Finset

namespace Phi44.Proofs

private theorem torus_hasJointMoments (h : DataGibbsIsProbability.Stmt)
    {g : ℝ} (hg : 0 < g) (N : ℕ) [NeZero N] (mass field : ℝ) (xs : Fin 3 → TorusSite N) :
    HasJointMoments (torusGibbsField N mass g field) (fun i (φ : TorusField N) => φ (xs i)) := by
  intro Q
  let e := (Fintype.equivFin Q).symm
  have hμ : dataTorusGibbs N g (SiteData.uniform mass field) = torusGibbsField N mass g field := by
    simp only [dataTorusGibbs, torusGibbsField, dataTorusEnergy_uniform]
  have hi := ((h g hg).2.1 N (SiteData.uniform mass field)).2 _ (fun i => xs (e i))
  rw [hμ] at hi
  convert hi using 1
  funext φ
  rw [e.prod_comp (fun j => φ (xs j)), ← attach_eq_univ]
  exact (prod_attach Q (fun j => φ (xs j))).symm

/-- GHS for the finite torus with arbitrary mass and nonnegative uniform field. -/
public theorem ghsInequality_of (h : Phi44.DataGibbsIsProbability.Stmt) :
    Phi44.GHSInequality.Stmt := by
  intro g hg N _ mass field hfield xs
  classical
  have hm := torus_hasJointMoments h hg N mass field xs
  refine ⟨hm, ?_⟩
  let W (φ : TorusField N) := -torusFieldEnergy N mass g field φ
  let F (i : Fin 3) (φ : TorusField N) := φ (xs i)
  have hW := ((h g hg).2.2 N mass field).1
  have hZ : 0 < ∫ φ, Real.exp (W φ) := hW.2
  have : IsProbabilityMeasure (volume.tilted W) := hW.isProbabilityMeasure
  obtain ⟨hraw, hcalc⟩ := GHS.weighted_observable W F hW.1 hZ hm
  let f (z : (Fin 4 × TorusSite N) → ℝ) :=
    (GHS.rotate.symm z) (1, xs 0) * (GHS.rotate.symm z) (2, xs 1) *
      (GHS.rotate.symm z) (3, xs 2) * Real.exp (∑ i : Fin 4, W (fun u => z (i, u)))
  have he (z : Fin 4 → TorusField N) :
      f (GHS.curry.symm z) =
        (((F 0 (z 0) + F 0 (z 1) - F 0 (z 2) - F 0 (z 3)) / 2) *
         ((F 1 (z 0) - F 1 (z 1) + F 1 (z 2) - F 1 (z 3)) / 2) *
         ((-F 2 (z 0) + F 2 (z 1) + F 2 (z 2) - F 2 (z 3)) / 2)) *
           Real.exp (∑ i, W (z i)) := by
    have hc (i : Fin 4) (u : TorusSite N) : GHS.curry.symm z (i, u) = z i u := rfl
    simpa only [f, F, hc] using congrArg (fun a => a * Real.exp (∑ i, W (z i)))
      (GHS.unrotate_observable (GHS.curry.symm z) (xs 0) (xs 1) (xs 2))
  have hf : Integrable f :=
    (GHS.curry_symm_preserving.integrable_comp_emb GHS.curry.symm.measurableEmbedding).1
      (by simpa only [Function.comp_def, he] using hraw)
  have hrot (z : (Fin 4 × TorusSite N) → ℝ) :
      f (GHS.rotate z) = z (1, xs 0) * z (2, xs 1) * z (3, xs 2) *
        Real.exp (∑ i : Fin 4, -torusFieldEnergy N mass g field (fun u => GHS.rotate z (i, u))) := by
    simp only [f, LinearEquiv.symm_apply_apply, W]
  have hrotI := GHS.integrable_rotate f hf
  simp only [hrot] at hrotI
  have hsign := GHS.rotated_integral_nonneg mass g field hg.le hfield (xs 0) (xs 1) (xs 2) hrotI
  have hnonneg : 0 ≤ ∫ z, f z :=
    GHS.rotation_integral_nonneg f (by simpa only [hrot] using hsign)
  rw [← GHS.curry_symm_preserving.integral_comp GHS.curry.symm.measurableEmbedding f] at hnonneg
  simp only [he, hcalc] at hnonneg
  have hs := nonneg_of_mul_nonneg_right hnonneg (pow_pos hZ 4)
  change jointCumulant (volume.tilted W) F ≤ 0
  linarith only [hs]

end Phi44.Proofs
