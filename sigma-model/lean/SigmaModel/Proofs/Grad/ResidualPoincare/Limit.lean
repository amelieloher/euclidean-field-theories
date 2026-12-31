module

public import SigmaModel.Proofs.Grad.ResidualPoincare.Spin
public import SigmaModel.Proofs.Euclid.Covariance.Closed.EuclidPoincare
public import SigmaModel.Proofs.Euclid.Gibbs.Normalize

/-!
# GradResidualPoincare: the Poincare inequality in the limit (P2:L3597–3601)

If the images of the strongly convex laws under the truncated spin chart converge to a spin
law on smooth tests, the limit law satisfies the Poincare inequality with the same constant.
-/

public section

namespace SigmaModel.GradResidualPoincare

open SigmaModel.Compact SigmaModel.Grad MeasureTheory Filter Set
open scoped Topology

variable {X : Type} [Fintype X] [DecidableEq X] {d : ℕ}

omit [DecidableEq X] in
/-- A test which is smooth on all configurations is continuous. -/
theorem continuous_of_ambient {n : ℕ} (H : Config X n → ℝ)
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension H) (ambientChart Set.univ)) :
    Continuous H := by
  have hamb : Continuous (fun q : Config X n => fun x => (q x : Amb n)) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  have h := hH.continuousOn.comp_continuous hamb
    fun q => CompactLocalCentres.ambientChart_coe _ q trivial
  refine h.congr fun q => ?_
  exact CompactLocalCentres.normalizedExtension_coe H q

/-- The Poincare inequality for a smooth test under a limit of images of strongly convex
Euclidean laws. -/
theorem poincare_of_limit (χ : PassProfile (1/32) (1/16)) {τ K γ b : ℝ}
    (hτ : 0 < τ) (hτ1 : τ < 1) (hb : 0 < b)
    (T : X → Amb (d+1)) (e : X → Amb d →ₗᵢ[ℝ] Amb (d+1))
    (hT : ∀ x, ‖T x‖ = 1) (he : ∀ x a, inner ℝ (T x) (e x a) = 0)
    (hA : ∀ x (z : Amb d), ∃ A : Amb d →L[ℝ] Amb (d+1),
      HasFDerivAt (fun y => SigmaModel.Stiff.spinAt (T x) (e x)
        (SigmaModel.Stiff.cutCoord χ τ y)) A z ∧
      ∀ v, inner ℝ (SigmaModel.Stiff.spinAt (T x) (e x) (SigmaModel.Stiff.cutCoord χ τ z))
        (A v) = 0 ∧ ‖A v‖ ≤ K * ‖v‖)
    (W : ℕ → EuclidCoords X d → ℝ) (hW : ∃ N₀ : ℕ, ∀ m ≥ N₀, EuclidPotential (W m) γ)
    (μ : Measure (Config X (d+1)))
    (hlim : ∀ H : Config X (d+1) → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension H) (ambientChart Set.univ) →
      Tendsto (fun m => ∫ z, normalizedExtension H (siteSpins T e (cutSites χ τ z))
        ∂euclidLaw b (W m)) atTop (𝓝 (∫ q, H q ∂μ)))
    (G : Config X (d+1) → ℝ)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension G) (ambientChart Set.univ)) :
    b * ((∫ q, G q ^ 2 ∂μ) - (∫ q, G q ∂μ) ^ 2) ≤
      K^2 / γ * ∫ q, ∑ x, siteDerivativeSq G q x ∂μ := by
  set Φ : EuclidCoords X d → X → Amb (d+1) := fun z => siteSpins T e (cutSites χ τ z) with hΦ
  set S : Config X (d+1) → ℝ := fun q => ∑ x, siteDerivativeSq G q x with hS
  have hSs : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension S) (ambientChart Set.univ) :=
    contDiffOn_sum_siteDerivativeSq G hG
  have hsq : normalizedExtension (fun q => G q ^ 2) = fun v => normalizedExtension G v ^ 2 := by
    funext v
    unfold normalizedExtension
    by_cases h : ∀ x, v x ≠ 0
    · rw [dite_eq_left h, dite_eq_left h]
    · rw [dite_eq_right h, dite_eq_right h, zero_pow two_ne_zero]
  have hGs : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun q => G q ^ 2))
      (ambientChart Set.univ) := by
    rw [hsq]
    exact hG.pow 2
  have hunit : ∀ z x, ‖Φ z x‖ = 1 := fun z x => by
    have h := ConditionalConvexity.norm_cut_le (d := d) χ hτ (euclidSite z x)
    exact ConditionalWallLimit.norm_spinAt (e x) (hT x) (he x) (h.trans (by linarith))
  have hstep : ∀ m, EuclidPotential (W m) γ →
      b * ((∫ z, normalizedExtension (fun q => G q ^ 2) (Φ z) ∂euclidLaw b (W m)) -
        (∫ z, normalizedExtension G (Φ z) ∂euclidLaw b (W m)) ^ 2) ≤
      K^2 / γ * ∫ z, normalizedExtension S (Φ z) ∂euclidLaw b (W m) := by
    intro m hm
    have hγ : 0 < γ := hm.1
    have hjG : Bg.HasPolynomialJets (fun z => normalizedExtension G (Φ z)) :=
      hasPolynomialJets_spin χ hτ hτ1 T e hT he G hG
    have hjS : Bg.HasPolynomialJets (fun z => normalizedExtension S (Φ z)) :=
      hasPolynomialJets_spin χ hτ hτ1 T e hT he S hSs
    have hP : b * euclidCov (euclidLaw b (W m)) (fun z => normalizedExtension G (Φ z))
        (fun z => normalizedExtension G (Φ z)) ≤
        γ⁻¹ * ∫ z, ∑ c, euclidGrad (fun z => normalizedExtension G (Φ z)) z c ^ 2
          ∂euclidLaw b (W m) :=
      EuclidPoincare.proof d γ b (W m) _ hb hm hjG
    have hcov : euclidCov (euclidLaw b (W m)) (fun z => normalizedExtension G (Φ z))
        (fun z => normalizedExtension G (Φ z)) =
        (∫ z, normalizedExtension (fun q => G q ^ 2) (Φ z) ∂euclidLaw b (W m)) -
        (∫ z, normalizedExtension G (Φ z) ∂euclidLaw b (W m)) ^ 2 := by
      rw [euclidCov, pow_two (∫ z, normalizedExtension G (Φ z) ∂euclidLaw b (W m))]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      rw [hsq]
      exact (pow_two _).symm
    have hint : Integrable (fun z => normalizedExtension S (Φ z)) (euclidLaw b (W m)) :=
      memLp_one_iff_integrable.mp (by
        exact_mod_cast EuclidGibbs.polynomial_memLp hb hm hjS 1)
    have hmono : (∫ z, ∑ c, euclidGrad (fun z => normalizedExtension G (Φ z)) z c ^ 2
          ∂euclidLaw b (W m)) ≤
        ∫ z, K^2 * normalizedExtension S (Φ z) ∂euclidLaw b (W m) := by
      refine integral_mono_of_nonneg
        (ae_of_all _ fun z => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (hint.const_mul _) (ae_of_all _ fun z => ?_)
      let q : Config X (d+1) := fun x => ⟨Φ z x, by
        rw [Metric.mem_sphere, dist_zero_right]
        exact hunit z x⟩
      have hq : normalizedExtension S (Φ z) = S q :=
        CompactLocalCentres.normalizedExtension_coe S q
      change _ ≤ K^2 * normalizedExtension S (Φ z)
      rw [hq]
      exact sum_sq_coordDeriv_spin_le χ T e hA G hG z q rfl
    rw [hcov] at hP
    refine hP.trans ?_
    rw [integral_const_mul] at hmono
    refine (mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hγ.le)).trans_eq ?_
    ring
  obtain ⟨N₀, hN⟩ := hW
  have hleft := ((hlim _ hGs).sub ((hlim _ hG).pow 2)).const_mul b
  have hright := (hlim _ hSs).const_mul (K^2 / γ)
  refine le_of_tendsto_of_tendsto hleft hright ?_
  filter_upwards [eventually_ge_atTop N₀] with m hm
  exact hstep m (hN m hm)

end SigmaModel.GradResidualPoincare
