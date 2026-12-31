module

public import SigmaModel.Proofs.Model.Literal.MeanSpinNonzero
public import SigmaModel.Proofs.Mob.TrialGradient.Matrix
public import SigmaModel.Proofs.Bg.Laws.Tower.Rotation
public import SigmaModel.Proofs.Bg.Sphere.Group.Isotropy

/-! Rotation averaging of the exterior direction, L5645–L5649. -/

public section

open MeasureTheory

namespace SigmaModel.MobResponseLowerProof

private theorem meanDir_measurable {ι : Type*} {n : ℕ} (Q : Finset ι) :
    Measurable (fun q : Config ι n => meanDir q Q) := by
  have hm : Measurable (fun q : Config ι n => ∑ x ∈ Q, (q x : Amb n)) :=
    Finset.measurable_sum _ fun x _ => continuous_subtype_val.measurable.comp
      (measurable_pi_apply x)
  exact hm.norm.inv.smul hm

private theorem meanDir_rotate {ι : Type*} {n : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (q : Config ι n) (Q : Finset ι) :
    meanDir (rotConfig g q) Q = g (meanDir q Q) := by
  unfold meanDir
  have h : ∑ x ∈ Q, ((rotConfig g q) x : Amb n) = g (∑ x ∈ Q, (q x : Amb n)) := by
    rw [map_sum]
    rfl
  rw [h, LinearIsometryEquiv.norm_map, map_smul]

/-- The normalized direction of a nonempty spin sum has isotropic second moments. -/
theorem rotation_average {R n : ℕ} [NeZero R] (hn : 2 ≤ n) (β : ℝ)
    (Q : Finset (Site R R)) (hQ : Q.Nonempty) :
    let μ := torusLaw β R R n
    let f := fun q : Config (Site R R) n =>
      ‖Matrix.toEuclideanLin (mobTrialRotation (meanDir q Q)) (meanDir q Q)‖ ^ 2
    Integrable f μ ∧ (∫ q, f q ∂μ) = ((n : ℝ)-1)/n := by
  dsimp only
  have hn' : 0 < n := by omega
  let μ := torusLaw β R R n
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw hn' β R R
  let d := fun q : Config (Site R R) n => meanDir q Q
  have hd : Measurable d := meanDir_measurable Q
  have hunit : ∀ᵐ q ∂μ, ‖d q‖ = 1 :=
    (MeanSpinNonzero.proof n hn β R Q hQ).mono fun q h => h.2
  let ν := μ.map d
  have hrot (g : Amb n ≃ₗᵢ[ℝ] Amb n) : MeasurePreserving g ν ν := by
    have hc : Continuous (rotConfig g : Config (Site R R) n → Config (Site R R) n) := by
      refine continuous_pi fun y => Continuous.subtype_mk ?_ _
      exact g.continuous.comp (continuous_subtype_val.comp (continuous_apply y))
    have hm := hc.measurable
    let η : Config (Site R R) n := fun _ =>
      ⟨EuclideanSpace.single ⟨0, hn'⟩ 1, by simp⟩
    have hmap : μ.map (rotConfig g) = μ :=
      (Bg.CondLawRotation.proof n R R β ∅ η g).2.2
    refine ⟨g.continuous.measurable, ?_⟩
    change (μ.map d).map g = μ.map d
    calc
      _ = μ.map (g ∘ d) := Measure.map_map g.continuous.measurable hd
      _ = μ.map (d ∘ rotConfig g) := by
        congr 1
        funext q
        exact (meanDir_rotate g q Q).symm
      _ = (μ.map (rotConfig g)).map d := (Measure.map_map hd hm).symm
      _ = _ := congrArg (fun m => m.map d) hmap
  have hnrm : Continuous (fun a : Amb n => ‖a‖ ^ 2) := continuous_norm.pow 2
  have hnorm : (fun q => ‖d q‖ ^ 2) =ᵐ[μ] fun _ => (1 : ℝ) :=
    hunit.mono fun q h => by change ‖d q‖ ^ 2 = 1; rw [h, one_pow]
  have hint : Integrable (fun a : Amb n => ‖a‖ ^ 2) ν :=
    (integrable_map_measure hnrm.aestronglyMeasurable hd.aemeasurable).2
      ((integrable_const 1).congr hnorm.symm)
  have hmass : (∫ a, ‖a‖ ^ 2 ∂ν) = 1 := by
    change (∫ a, ‖a‖ ^ 2 ∂μ.map d) = 1
    rw [integral_map hd.aemeasurable hnrm.aestronglyMeasurable, integral_congr_ae hnorm]
    simp
  let i : Fin n := ⟨0, hn'⟩
  have h := Bg.SphereIsotropyTrace.proof n ν hint hrot i i
  have hi : Continuous (fun a : Amb n => a i * a i) :=
    (EuclideanSpace.proj i).continuous.mul (EuclideanSpace.proj i).continuous
  have hint' : Integrable (fun q => d q i * d q i) μ :=
    (integrable_map_measure hi.aestronglyMeasurable hd.aemeasurable).1 h.1
  have hval := h.2
  simp only [hmass, ite_true] at hval
  change (∫ a, a i * a i ∂μ.map d) = _ at hval
  rw [integral_map hd.aemeasurable hi.aestronglyMeasurable] at hval
  have heq : (fun q => ‖Matrix.toEuclideanLin (mobTrialRotation (d q)) (d q)‖ ^ 2)
      =ᵐ[μ] fun q => 1 - d q i * d q i := by
    filter_upwards [hunit] with q hq
    rw [MobTrialGradientProof.rotation_sq hn' _ hq,
      MobTrialGradientProof.projection_diag, pow_two]
  refine ⟨((integrable_const 1).sub hint').congr heq.symm, ?_⟩
  change (∫ q, ‖Matrix.toEuclideanLin (mobTrialRotation (d q)) (d q)‖ ^ 2 ∂μ) = _
  rw [integral_congr_ae heq, integral_sub (integrable_const _) hint', hval]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  field_simp

end SigmaModel.MobResponseLowerProof
