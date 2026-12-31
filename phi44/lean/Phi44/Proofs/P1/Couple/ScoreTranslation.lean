module

public import Phi44.Proofs.P1.Couple.DirectionalScore
public import Phi44.Proofs.P1.Couple.ScoreRegularity
public import Phi44.Proofs.S1011.Cov.Transition
import Mathlib.MeasureTheory.Constructions.Pi

/-! Stationarity of the covariance-relative force, used in paper line 3318. -/

namespace Phi44.Proofs

open Matrix MeasureTheory
open scoped ENNReal ContDiff

/-- A permutation preserving the energy also preserves its Gibbs measure. -/
public theorem coupling_gibbsLaw_permutation {X : Type*} [Fintype X]
    (H : (X → ℝ) → ℝ) (hH : Measurable H) (σ : Equiv.Perm X)
    (hσ : ∀ φ, H (φ ∘ σ) = H φ) :
    (gibbsLaw H).map (fun φ => φ ∘ σ) = gibbsLaw H := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : X => ℝ) σ.symm
  have he (φ : X → ℝ) : e φ = φ ∘ σ := by
    funext x
    simp only [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast,
      Equiv.symm_symm, cast_eq]
    rfl
  have hpres : MeasurePreserving e volume volume := volume_measurePreserving_piCongrLeft _ _
  have hw : Measurable (fun φ => ENNReal.ofReal
      (Real.exp (-H φ) / ∫ ψ, Real.exp (-H ψ))) := (hH.neg.exp.div_const _).ennreal_ofReal
  change (gibbsLaw H).map (fun φ => φ ∘ σ) = _
  simp_rw [← he]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf e.measurable]
  let w (φ : X → ℝ) := ENNReal.ofReal (Real.exp (-H φ) / ∫ ψ, Real.exp (-H ψ))
  change (∫⁻ φ, f (e φ) ∂volume.withDensity w) = ∫⁻ φ, f φ ∂volume.withDensity w
  have heq := lintegral_withDensity_eq_lintegral_mul volume hw (hf.comp e.measurable)
  simp only [Function.comp_apply] at heq
  rw [heq, lintegral_withDensity_eq_lintegral_mul _ hw hf]
  change (∫⁻ φ, w φ * f (e φ)) = ∫⁻ φ, w φ * f φ
  have ht := hpres.lintegral_comp_emb e.measurableEmbedding (fun φ => w φ * f φ)
  have hew (φ : X → ℝ) : w (e φ) = w φ := by dsimp only [w]; rw [he, hσ]
  simpa only [hew] using ht

/-- The covariance-relative energy inherits the translations of the original
energy. -/
public theorem coupling_relative_energy_permutation {X : Type*} [Fintype X] [DecidableEq X]
    {H : (X → ℝ) → ℝ} (hH : Measurable H) (σ : Equiv.Perm X)
    (hσ : ∀ φ, H (φ ∘ σ) = H φ) :
    let P := (covariance_secondMoments (gibbsLaw H))⁻¹
    let V := fun φ => H φ - 1 / 2 * (φ ⬝ᵥ (P *ᵥ φ))
    ∀ φ, V (φ ∘ σ) = V φ := by
  intro P V φ
  let C := covariance_secondMoments (gibbsLaw H)
  have hc : C.submatrix σ σ = C := by
    ext x y
    have hm : StronglyMeasurable (fun z : X → ℝ => z x * z y) :=
      ((measurable_pi_apply x).mul (measurable_pi_apply y)).stronglyMeasurable
    have hs : Measurable (fun z : X → ℝ => z ∘ σ) :=
      Measurable.of_eval fun i => measurable_pi_apply (σ i)
    have h := integral_map (μ := gibbsLaw H) hs.aemeasurable hm.aestronglyMeasurable
    rw [coupling_gibbsLaw_permutation H hH σ hσ] at h
    exact h.symm
  have hp : P.submatrix σ σ = P := by
    change C⁻¹.submatrix σ σ = C⁻¹
    rw [← Matrix.inv_submatrix_equiv, hc]
  have hEntry (x y : X) : P (σ x) (σ y) = P x y := congrFun (congrFun
    (congrArg Matrix.of.symm hp) x) y
  have hMul (x : X) : (P *ᵥ (φ ∘ σ)) x = (P *ᵥ φ) (σ x) := by
    unfold Matrix.mulVec dotProduct
    exact Fintype.sum_equiv σ _ _ fun y => by simp only [Function.comp_apply, hEntry]
  change H (φ ∘ σ) - 1 / 2 * ((φ ∘ σ) ⬝ᵥ (P *ᵥ (φ ∘ σ))) =
    H φ - 1 / 2 * (φ ⬝ᵥ (P *ᵥ φ))
  rw [hσ]
  congr 2
  unfold dotProduct
  exact Fintype.sum_equiv σ _ _ fun x => by rw [hMul]; rfl

/-- The squared directional force satisfies the translation averaging bound
as soon as the forces on individual normalized waves are bounded. -/
public theorem coupling_relative_directional_score {N : ℕ} [NeZero N]
    {H : TorusField N → ℝ} (hH : Measurable H)
    (hSym : ∀ a : TorusSite N, ∀ φ : TorusField N, H (φ ∘ Equiv.addRight a) = H φ)
    {K : ℝ} (hK : 0 ≤ K) :
    let P := (covariance_secondMoments (gibbsLaw H))⁻¹
    let V := fun φ => H φ - 1 / 2 * (φ ⬝ᵥ (P *ᵥ φ))
    ContDiff ℝ ∞ V →
    (∀ x, MemLp (sitePartial x V) 2 (gibbsLaw H)) →
    (∀ j, (∫ φ, ‖wave j (fun x => sitePartial x V φ)‖ ^ 2 ∂gibbsLaw H) ≤ K ^ 2) →
    ∀ u : TorusField N, ∑ x, u x ^ 2 = 1 →
      (∫⁻ φ, ENNReal.ofReal ((∑ x, u x * sitePartial x V φ) ^ 2) ∂gibbsLaw H) ^
        (1 / 2 : ℝ) ≤ ENNReal.ofReal K := by
  intro P V hV hL hWave u hu
  let F (φ : TorusField N) (x : TorusSite N) := sitePartial x V φ
  have hF : Measurable F := Measurable.of_eval fun x => by
    change Measurable (fun z => fderiv ℝ V z (Pi.single x (1 : ℝ)))
    exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single x (1 : ℝ))).continuous.comp
      ((hV.fderiv_right (m := 0) (by simp)).continuous)).measurable
  have hsh (a z : TorusSite N) (φ : TorusField N) : F (φ ∘ Equiv.addRight a) z = F φ (z + a) :=
    coupling_sitePartial_permutation (hV.differentiable (by simp)) (Equiv.addRight a)
      (coupling_relative_energy_permutation hH _ (hSym a)) φ z
  have hstation (x y : TorusSite N) :
      (∫ z, F z x * F z (y + x) ∂gibbsLaw H) = ∫ z, F z 0 * F z y ∂gibbsLaw H := by
    have hm : Measurable (fun z : TorusField N => z ∘ Equiv.addRight x) :=
      Measurable.of_eval fun i => measurable_pi_apply (i + x)
    have hf : Measurable (fun z => F z 0 * F z y) :=
      ((measurable_pi_apply 0).comp hF).mul ((measurable_pi_apply y).comp hF)
    have h := integral_map (μ := gibbsLaw H) hm.aemeasurable hf.aestronglyMeasurable
    rw [coupling_gibbsLaw_permutation H hH _ (hSym x)] at h
    simpa only [hsh, zero_add] using h.symm
  have h := coupling_directional_score_of_wave (gibbsLaw H) F hF hL hstation hK hWave u
  simpa only [dotProduct, F, hu, Real.sqrt_one, ENNReal.ofReal_one, mul_one] using h

end Phi44.Proofs
