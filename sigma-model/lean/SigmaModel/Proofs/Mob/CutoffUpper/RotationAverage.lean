module

public import SigmaModel.Defs.Mob.Waves
public import SigmaModel.Proofs.Model.Literal.MeanSpinNonzero
public import SigmaModel.Proofs.Bg.Laws.Tower.Rotation
public import SigmaModel.Proofs.Bg.Sphere.Group.Isotropy
public import SigmaModel.Proofs.Mass.MeanChord.Geometry

/-! The rotation average at L5666 and L5646. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.MobCutoffUpperProof

noncomputable section

private theorem rotation_sq {n : ℕ} (hn : 0 < n) (e : Amb n) (he : ‖e‖ = 1) :
    ‖Matrix.toEuclideanLin (mobTrialRotation e) e‖ ^ 2 = 1 - (e ⟨0, hn⟩) ^ 2 := by
  let i : Fin n := ⟨0, hn⟩
  let v : Amb n := EuclideanSpace.single i 1
  have hv : ‖v‖ = 1 := by simp [v]
  have hve : inner ℝ v e = e i := by simp [v, EuclideanSpace.inner_single_left]
  have hdot (u w : Amb n) : (u : Fin n → ℝ) ⬝ᵥ (w : Fin n → ℝ) = inner ℝ u w := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hv' : (WithLp.toLp 2 (fun j : Fin n => if j.val = 0 then (1:ℝ) else 0)) = v := by
    apply PiLp.ext
    intro j
    by_cases hj : j = i
    · subst j
      simp [v,i]
    · have hj' : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [v, hj, hj']
  have hrot : Matrix.toEuclideanLin (mobTrialRotation e) e = v - (e i) • e := by
    unfold mobTrialRotation
    rw [hv']
    change WithLp.toLp 2 ((Matrix.vecMulVec v e - Matrix.vecMulVec e v).mulVec e.ofLp) = _
    rw [Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec, hdot, hdot,
      real_inner_self_eq_norm_sq, he, one_pow, hve]
    simp [WithLp.toLp_sub, WithLp.toLp_smul, op_smul_eq_smul]
  rw [hrot, norm_sub_sq_real, norm_smul, he, hv, mul_one,
    real_inner_smul_right, hve, Real.norm_eq_abs, sq_abs]
  ring

private theorem meanDir_rotation {ι : Type} {n : ℕ} (Q : Finset ι)
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config ι n) :
    meanDir (rotConfig g q) Q = g (meanDir q Q) := by
  unfold meanDir
  have h : ∑ x ∈ Q, ((rotConfig g q) x : Amb n) = g (∑ x ∈ Q, (q x : Amb n)) := by
    rw [map_sum]
    rfl
  rw [h, g.norm_map, map_smul]

/-- The squared rotation amplitude of the normalized mean of any nonempty
finite subset is integrable and has mean `(n-1)/n` in the orthogonally invariant law. -/
theorem meanDir_rotation_average {R n : ℕ} [NeZero R] (hn : 2 ≤ n) (β : ℝ)
    (Q : Finset (Site R R)) (hQ : Q.Nonempty) :
    let A := fun q : Config (Site R R) n =>
      ‖Matrix.toEuclideanLin (mobTrialRotation (meanDir q Q)) (meanDir q Q)‖ ^ 2
    Integrable A (torusLaw β R R n) ∧
      (∫ q, A q ∂torusLaw β R R n) = ((n : ℝ) - 1) / n := by
  intro A
  let μ := torusLaw β R R n
  have hn' : 0 < n := by omega
  let := isProbabilityMeasure_torusLaw hn' β R R
  let e := fun q : Config (Site R R) n => meanDir q Q
  let i : Fin n := ⟨0, hn'⟩
  have hm : Measurable e := measurable_meanDir Q
  have hunit : ∀ᵐ q ∂μ, ‖e q‖ = 1 :=
    (MeanSpinNonzero.proof n hn β R Q hQ).mono fun q h => h.2
  let ν := μ.map e
  have hrot (g : Amb n ≃ₗᵢ[ℝ] Amb n) : MeasurePreserving g ν ν := by
    have hc : Continuous (rotConfig g : Config (Site R R) n → Config (Site R R) n) := by
      refine continuous_pi fun y => Continuous.subtype_mk ?_ _
      exact g.continuous.comp (continuous_subtype_val.comp (continuous_apply y))
    let η : Config (Site R R) n := fun _ => ⟨EuclideanSpace.single i 1, by simp⟩
    have hmap : μ.map (rotConfig g) = μ :=
      (Bg.CondLawRotation.proof n R R β ∅ η g).2.2
    refine ⟨g.continuous.measurable, ?_⟩
    change (μ.map e).map g = μ.map e
    calc
      _ = μ.map (g ∘ e) := Measure.map_map g.continuous.measurable hm
      _ = μ.map (e ∘ rotConfig g) := by
        congr 1
        funext q
        exact (meanDir_rotation Q g q).symm
      _ = (μ.map (rotConfig g)).map e := (Measure.map_map hm hc.measurable).symm
      _ = _ := congrArg (fun m => m.map e) hmap
  have hnorm : Integrable (fun q : Amb n => ‖q‖ ^ 2) ν := by
    apply (integrable_map_measure (continuous_norm.pow 2).aestronglyMeasurable
      hm.aemeasurable).2
    exact (integrable_const (1 : ℝ)).congr (hunit.mono fun q h => by simp [h])
  have hmass : (∫ q : Amb n, ‖q‖ ^ 2 ∂ν) = 1 := by
    have hc : Continuous (fun q : Amb n => ‖q‖ ^ 2) := continuous_norm.pow 2
    change (∫ q : Amb n, ‖q‖ ^ 2 ∂μ.map e) = 1
    rw [integral_map hm.aemeasurable hc.aestronglyMeasurable]
    calc
      _ = ∫ _ : Config (Site R R) n, (1 : ℝ) ∂μ :=
        integral_congr_ae (hunit.mono fun q h => by simp [h])
      _ = _ := by simp
  obtain ⟨hint, hcoord⟩ := Bg.SphereIsotropyTrace.proof n ν hnorm hrot i i
  have hi : Continuous (fun v : Amb n => v i * v i) := by fun_prop
  have hint' := (integrable_map_measure hi.aestronglyMeasurable hm.aemeasurable).1 hint
  change Integrable (fun q => e q i * e q i) μ at hint'
  rw [ite_eq_left rfl, hmass, integral_map hm.aemeasurable hi.aestronglyMeasurable] at hcoord
  have heq : A =ᵐ[μ] fun q => 1 - (e q i) * (e q i) :=
    hunit.mono fun q hq => by
      change ‖Matrix.toEuclideanLin (mobTrialRotation (e q)) (e q)‖ ^ 2 = _
      rw [rotation_sq hn' _ hq]
      ring
  refine ⟨((integrable_const _).sub hint').congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_sub (integrable_const _) hint', hcoord]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn'.ne'
  field_simp

end

end SigmaModel.MobCutoffUpperProof
