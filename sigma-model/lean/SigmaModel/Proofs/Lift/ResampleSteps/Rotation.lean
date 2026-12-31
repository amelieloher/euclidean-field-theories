module

public import SigmaModel.Proofs.Lift.ResampleSteps.Maximal
public import SigmaModel.Proofs.Lift.ResampleSteps.KernelPatch
public import SigmaModel.Proofs.Bg.Sphere.Shortest.Coupling
public import SigmaModel.Proofs.Bg.Laws.Tower.Density
public import SigmaModel.Proofs.Bg.Sphere.Polar.Caps

/-! Common-rotation resampling step for l.lift.resample, L3830–L3835. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace SigmaModel
namespace LiftResampleSteps

private noncomputable def isometryOfMatrix {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ v, ‖Matrix.toEuclideanLin M v‖ = ‖v‖) : Amb n ≃ₗᵢ[ℝ] Amb n :=
  let L : Amb n →ₗᵢ[ℝ] Amb n := ⟨Matrix.toEuclideanLin M, hM⟩
  LinearIsometryEquiv.ofSurjective L (LinearMap.injective_iff_surjective.mp L.injective)

private theorem measurable_rotate {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : Ω → Matrix (Fin n) (Fin n) ℝ) (hm : ∀ i j, Measurable fun q => M q i j)
    (hM : ∀ q v, ‖Matrix.toEuclideanLin (M q) v‖ = ‖v‖) :
    Measurable (fun p : Ω × Sph n => rotSpin (isometryOfMatrix (M p.1) (hM p.1)) p.2) := by
  have hmeas : Measurable M := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    exact hm i
  let L₀ : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] (Amb n →L[ℝ] Amb n) :=
    Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  let L := L₀.toLinearMap.toContinuousLinearMap
  have hl : Measurable fun p : Ω × Sph n => L (M p.1) :=
    L.continuous.measurable.comp (hmeas.comp measurable_fst)
  apply Measurable.subtype_mk
  change Measurable (fun p : Ω × Sph n => L (M p.1) (p.2 : Amb n))
  have heval : Continuous (fun p : (Amb n →L[ℝ] Amb n) × Amb n => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact heval.measurable.comp (hl.prodMk (measurable_subtype_coe.comp measurable_snd))

private theorem rotate_noise {n : ℕ} (b : ℝ) (R : Amb n ≃ₗᵢ[ℝ] Amb n)
    (u v : Sph n) :
    outputDensity b (rotSpin R u) (rotSpin R v) = outputDensity b u v := by
  have hp := Bg.SphereUniform.proof n R
  have hnorm (w : Sph n) : ‖(rotSpin R w : Amb n) - (rotSpin R u : Amb n)‖ =
      ‖(w : Amb n) - (u : Amb n)‖ := by
    change ‖R (w : Amb n) - R (u : Amb n)‖ = _
    rw [← map_sub, R.norm_map]
  have hc : Continuous (rotSpin R) :=
    (R.continuous.comp continuous_subtype_val).subtype_mk _
  have hi : Function.Injective (rotSpin R) := fun x y h =>
    Subtype.ext (R.injective (congrArg Subtype.val h))
  have hZ := hp.integral_comp (hc.measurableEmbedding hi)
    (fun v : Sph n => Real.exp (-b * ‖(v : Amb n) - (rotSpin R u : Amb n)‖ ^ 2 / 2))
  change (∫ v : Sph n, Real.exp (-b * ‖(rotSpin R v : Amb n) -
    (rotSpin R u : Amb n)‖ ^ 2 / 2) ∂sphUnif n) = _ at hZ
  unfold outputDensity
  simp only [hnorm] at hZ ⊢
  rw [← hZ]

private theorem rotate_law {n : ℕ} {g : StepGrid} {b : ℝ}
    (e : Sph n) (q q' : Config g.block n)
    (hq : 3 / 4 ≤ ‖liftBlockMean g q‖) (hq' : 3 / 4 ≤ ‖liftBlockMean g q'‖)
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) (hR : rotSpin R (pole g e q) = pole g e q') :
    (liftBlockLaw g b q).map (rotSpin R) = liftBlockLaw g b q' := by
  have hp := Bg.SphereUniform.proof n R
  let f : Sph n → ℝ≥0∞ := fun v => ENNReal.ofReal (outputDensity b (pole g e q') v)
  have hf : Measurable f := by
    apply Measurable.ennreal_ofReal
    apply Continuous.measurable
    unfold outputDensity
    fun_prop
  have he : (fun v => ENNReal.ofReal (density g b q v)) = f ∘ rotSpin R := by
    funext v
    change ENNReal.ofReal (density g b q v) =
      ENNReal.ofReal (outputDensity b (pole g e q') (rotSpin R v))
    rw [pole_density g e b q hq, ← hR, rotate_noise]
  have he' : (fun v => ENNReal.ofReal (density g b q' v)) = f := by
    funext v
    exact congrArg ENNReal.ofReal (pole_density g e b q' hq' v)
  change ((sphUnif n).withDensity (fun v => ENNReal.ofReal (density g b q v))).map
    (rotSpin R) = (sphUnif n).withDensity (fun v => ENNReal.ofReal (density g b q' v))
  rw [he, he']
  exact Bg.LawTower.map_withDensity_comp hp hf

private theorem rotate_chord {n : ℕ} (R : Amb n ≃ₗᵢ[ℝ] Amb n) (v : Sph n) :
    ‖(v : Amb n) - (rotSpin R v : Amb n)‖ ≤
      ‖R.toContinuousLinearMap - ContinuousLinearMap.id ℝ (Amb n)‖ := by
  rw [norm_sub_rev]
  change ‖(R.toContinuousLinearMap - ContinuousLinearMap.id ℝ (Amb n)) (v : Amb n)‖ ≤ _
  simpa using (R.toContinuousLinearMap - ContinuousLinearMap.id ℝ (Amb n)).le_opNorm
    (v : Amb n)

private theorem shortest_family {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 2 ≤ n)
    (a b : Ω → Sph n) (ha : Measurable a) (hb : Measurable b) :
    ∃ R : Ω → Amb n ≃ₗᵢ[ℝ] Amb n,
      Measurable (fun p : Ω × Sph n => rotSpin (R p.1) p.2) ∧
      (∀ p, rotSpin (R p) (a p) = b p) ∧
      (∀ p, ‖(R p).toContinuousLinearMap - ContinuousLinearMap.id ℝ (Amb n)‖ =
        dist (a p) (b p)) := by
  obtain ⟨S, hS, hrot⟩ := Bg.ShortestRotationCoupling.proof n hn
  let M : Ω → Matrix (Fin n) (Fin n) ℝ := fun p => S (a p, b p)
  have hM (p : Ω) (v : Amb n) : ‖Matrix.toEuclideanLin (M p) v‖ = ‖v‖ :=
    (hrot (a p) (b p)).1 v
  let R : Ω → Amb n ≃ₗᵢ[ℝ] Amb n := fun p => isometryOfMatrix (M p) (hM p)
  refine ⟨R, ?_, ?_, ?_⟩
  · apply measurable_rotate M _ hM
    intro i j
    exact (hS i j).comp (ha.prodMk hb)
  · intro p
    exact Subtype.ext (hrot (a p) (b p)).2.2.1
  · intro p
    exact (hrot (a p) (b p)).2.2.2.1

end LiftResampleSteps

open LiftResampleSteps in
theorem LiftResampleRotationStep.proof : LiftResampleRotationStep.Stmt := by
  classical
  intro n hn A
  refine ⟨54 * max 1 (A 0), by positivity, ?_⟩
  intro g b hg hb
  obtain ⟨κ, hκ, h⟩ := maximal_kernel (by omega : 2 ≤ n) hg hb
  let _ : IsMarkovKernel κ := hκ
  let e : Sph n := ⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin n) 1, by simp⟩
  let Ω := Config g.block n × Config g.block n
  let a : Ω → Sph n := fun p => pole g e p.1
  let a' : Ω → Sph n := fun p => pole g e p.2
  have ha : Measurable a := (pole_measurable g e).comp measurable_fst
  have ha' : Measurable a' := (pole_measurable g e).comp measurable_snd
  obtain ⟨R, hRM, hR, hnorm⟩ := shortest_family (by omega : 2 ≤ n) a a' ha ha'
  let good : Set Ω := {p | 3 / 4 ≤ ‖liftBlockMean g p.1‖ ∧ 3 / 4 ≤ ‖liftBlockMean g p.2‖}
  have hgood : MeasurableSet good :=
    (measurableSet_le measurable_const ((mean_measurable g).comp measurable_fst).norm).inter
      (measurableSet_le measurable_const ((mean_measurable g).comp measurable_snd).norm)
  obtain ⟨κ', hκ', hκmap⟩ := replace_second κ good hgood
    (fun p => rotSpin (R p.1) p.2) hRM
  refine ⟨κ', hκ', fun q q' => ?_⟩
  by_cases hg' : (q, q') ∈ good
  · have hmap : κ' (q, q') =
        (liftBlockLaw g b q).map (fun v => (v, rotSpin (R (q, q')) v)) := by
      rw [(hκmap (q, q')).1 hg', (h q q').1.1]
    have hr := (Bg.SphereUniform.proof n (R (q, q'))).measurable
    have hp : Measurable (fun v : Sph n => (v, rotSpin (R (q, q')) v)) :=
      measurable_id.prodMk hr
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hmap, Measure.map_map measurable_fst hp]
      exact Measure.map_id
    · rw [hmap, Measure.map_map measurable_snd hp]
      exact rotate_law e q q' hg'.1 hg'.2 _ (hR _)
    · rintro rfl
      rw [hmap, ae_map_iff hp.aemeasurable (measurableSet_eq_fun measurable_fst measurable_snd)]
      exact Filter.Eventually.of_forall fun v => Subtype.ext (by
        have hh := rotate_chord (R (q, q)) v
        rw [hnorm, dist_self] at hh
        exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))))
    · intro δ hδ hd hc hq hq'
      rw [hmap, ae_map_iff hp.aemeasurable]
      · exact Filter.Eventually.of_forall fun v => by
          calc
            _ ≤ _ := rotate_chord (R (q, q')) v
            _ = dist (pole g e q) (pole g e q') := hnorm _
            _ ≤ 3 * ‖liftBlockMean g q - liftBlockMean g q'‖ := pole_sub_le g e q q' hq hq'
            _ ≤ 3 * (18 * max 1 (A 0) / g.side ^ 2 * δ) :=
              mul_le_mul_of_nonneg_left (mean_sub_le g hg q q' hδ hd hc) (by norm_num)
            _ = _ := by ring
      · exact measurableSet_le
          ((measurable_subtype_coe.comp measurable_fst).sub
            (measurable_subtype_coe.comp measurable_snd)).norm measurable_const
  · have he : κ' (q, q') = κ (q, q') := (hκmap (q, q')).2 hg'
    rw [he]
    refine ⟨(h q q').1.1, (h q q').1.2, (h q q').2.1, ?_⟩
    intro δ hδ hd hc hq hq'
    exact False.elim (hg' ⟨hq, hq'⟩)

end SigmaModel



