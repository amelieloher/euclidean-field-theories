module

public import KPZ.Statements.Foundations.GeneralGaussian
import KPZ.Proofs.Foundations.Noise.PointwiseConvergence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import KPZ.Proofs.Foundations.Profile.Gaussian
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Coordinates of the white noise

The Gaussian laws and orthogonality give independent coordinates as used in
Step 1 of the proof of Lemma 8.2 and the proof of Lemma 8.10. The pointwise convergence
theorem for white-noise expansions supplies measurable versions of all evaluations in the
basis coordinates.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProductSpace Topology

namespace KPZ.Foundations

@[instance_reducible]
private def coordinateEventVersions {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : MeasurableSpace Ω) : MeasurableSpace Ω where
  MeasurableSet' A := ∃ A', MeasurableSet[G] A' ∧ A =ᵐ[P] A'
  measurableSet_empty := ⟨∅, @MeasurableSet.empty Ω G, EventuallyEq.rfl⟩
  measurableSet_compl := by
    rintro _ ⟨A', hA', hA⟩
    exact ⟨A'ᶜ, hA'.compl, hA.compl⟩
  measurableSet_iUnion := by
    intro f hf
    choose g hg he using hf
    exact ⟨⋃ n, g n, MeasurableSet.iUnion hg, EventuallyEqSet.countable_iUnion he⟩

/-- Orthogonal white-noise evaluations are independent and an orthonormal basis
determines the σ-algebra of the white noise up to null events. -/
theorem noiseCoordinates : NoiseCoordinates.Stmt := by
  intro l Ω mΩ P _ ξ hξ
  constructor
  · intro ι e he
    constructor
    · rw [iIndepFun_iff_finset]
      intro s
      apply ((hξ.isGaussianProcess.comp_right e).hasGaussianLaw s).iIndepFun_of_covariance_eq_zero
      intro i j hij
      change cov[ξ (e i), ξ (e j); P] = 0
      rw [covariance_eq_sub (Noise.memLp_eval hξ _) (Noise.memLp_eval hξ _),
        hξ.integral_eq_zero, zero_mul, sub_zero]
      exact (hξ.integral_mul _ _).trans (he (Subtype.val_injective.ne hij))
    · intro i
      have h := (hξ.hasLaw_eval (e i)).map_eq
      refine h.trans (congrArg (gaussianReal 0) ?_)
      apply NNReal.coe_injective
      rw [Real.coe_toNNReal _ (sq_nonneg _), NNReal.coe_pow]
      rfl
  · intro e
    have he : Pairwise (fun i j => ⟪e i, e j⟫_ℝ = 0) :=
      fun _ _ hij => (orthonormal_iff_ite.mp e.orthonormal _ _).trans (ite_eq_right hij)
    have hsum (h : NoiseSpace l) : HasSum (fun j => ⟪e j, h⟫_ℝ • e j) h := by
      simpa only [e.repr_apply_apply] using e.hasSum_repr h
    refine ⟨fun h => Noise.ae_tendsto_seriesPartial_of_hasSum hξ he (hsum h), ?_⟩
    let G : MeasurableSpace Ω := ⨆ j, MeasurableSpace.comap (ξ (e j)) inferInstance
    intro A hA
    have hle : noiseSigma ξ Set.univ ≤ @coordinateEventVersions Ω mΩ P G := by
      unfold noiseSigma
      refine iSup₂_le fun h _ => MeasurableSpace.comap_le_iff_le_map.2 fun B hB => ?_
      let f := Noise.seriesVersion e (ξ ∘ e) h
      have hm : Measurable[G] f := by
        have hcoord (j : ℕ) : Measurable[G] (ξ (e j)) :=
          Measurable.of_comap_le (le_iSup (fun j => MeasurableSpace.comap (ξ (e j)) _) j)
        exact (Noise.measurable_seriesVersion e hcoord).of_uncurry_left
      refine ⟨f ⁻¹' B, hm hB, ?_⟩
      let := mΩ
      filter_upwards [Noise.seriesVersion_ae_eq_of_hasSum hξ he (hsum h)] with ω hω
      exact congrArg (· ∈ B) hω.symm
    exact hle A hA

end KPZ.Foundations
