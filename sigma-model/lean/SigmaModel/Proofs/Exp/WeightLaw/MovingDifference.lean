module

public import SigmaModel.Proofs.Exp.WeightLaw.IntegralDifference
public import SigmaModel.Proofs.Exp.TransferBound.MovingIntegral

/-! # Comparing moving Gaussian sampling laws using common physical coordinates
(L7080–L7092).
-/

public section

namespace SigmaModel.WeightLaw

open GaussianCoordinates MeasureTheory Matrix Bg Filter Set DensityTransferBound
open scoped Matrix Topology

noncomputable section

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ProperSpace E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]
    {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ProperSpace E] in
private theorem moving_weight_measurable (T : ι → Sph n) (S : Finset ι)
    (R : E → ι → Amb n ≃ₗᵢ[ℝ] Amb n) (m : E → ι → Amb n) (g : ℝ)
    (C : Matrix ι ι ℝ) (t : E) :
    Measurable (fun v : transportDomain T S => movingWeight T S R m g C v t) := by
  have hs : ContDiffOn ℝ 2 (transportField T S (R t)) (transportDomain T S) :=
    fun v hv => (transportField_smooth_along T S (fun _ : ι → Amb n => R t)
      (fun _ => contDiffAt_const) contDiffAt_id hv).contDiffWithinAt
  have hc := hs.continuousOn.domRestrict
  have hj := (hs.continuousOn_fderiv_of_isOpen (transportDomain_open T S) (by norm_num)).domRestrict
  have hJ : Continuous (fun v : transportDomain T S =>
      |(fderiv ℝ (transportField T S (R t)) v).det|) :=
    (ContinuousLinearMap.continuous_det.comp hj).abs
  have hE : Continuous (fun v : transportDomain T S => movingExponent T S (R t) (m t) g C v) := by
    unfold movingExponent
    have hc' (i : ι) : Continuous (fun v : transportDomain T S =>
        transportField T S (R t) v i) := (continuous_apply i).comp hc
    unfold flatten dotProduct Matrix.mulVec
    fun_prop
  exact ((Real.continuous_exp.comp hE).mul hJ).measurable

/-- The smooth test of a mixed-chart integral has a common reference-coordinate representation.
Changing its Gaussian law costs precisely the integrated difference of the density jets. -/
theorem moving_integral_difference (r : ℕ) (T : ι → Sph n) (S : Finset ι)
    (R : E → ι → Amb n ≃ₗᵢ[ℝ] Amb n) (m m' : E → ι → Amb n)
    (g : ℝ) (hg : 0 < g) (C C' : Matrix ι ι ℝ)
    (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hC : C.PosDef) (hC' : C'.PosDef)
    (hcl : (C - γ • (1 : Matrix ι ι ℝ)).PosSemidef)
    (hcl' : (C' - γ • (1 : Matrix ι ι ℝ)).PosSemidef)
    (hR₀ : ∀ i, R 0 i = LinearIsometryEquiv.refl ℝ (Amb n))
    (hR : ∀ i, ContDiffAt ℝ r
      (fun z => (R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap) 0)
    (hm : ContDiffAt ℝ r m 0) (hm' : ContDiffAt ℝ r m' 0)
    (hNear : ∀ᶠ z in nhds (0 : E), ∀ i ∈ S, ‖R z i (T i : Amb n) - T i‖ < 1 / 8)
    (Φ : E → Config ι n → W) (hΦ : ∀ z, Measurable (Φ z))
    (hCap : ∀ z q, Φ z q ≠ 0 → ∀ i ∈ S, ‖(q i : Amb n) - R z i (T i : Amb n)‖ ≤ 1 / 8)
    (K : ℝ) (hK : 0 ≤ K)
    (hF : ∀ᶠ z in nhds (0 : E), ∀ v,
      LiftFlatScore.JetAt r (fun t => Φ t (heldRead T S (R t) v)) z K)
    (Kbase : ℝ)
    (hF₀ : ∀ v, jetNorm r (fun t => Φ t (heldRead T S (R t) v)) 0 ≤ Kbase)
    (hL : Integrable (fun v => jetNorm r (fun z =>
        movingWeight T S R m g C v z - movingWeight T S R m' g C' v z) 0)
      (volume.restrict (transportDomain T S))) :
    let I := fun z => ∫ Z, Φ z (movedSample T (R z) (m z) g Z) ∂gaussianCoords 0 (componentwise n C)
    let I' := fun z => ∫ Z, Φ z (movedSample T (R z) (m' z) g Z)
      ∂gaussianCoords 0 (componentwise n C')
    ContDiffAt ℝ r (fun z => I z-I' z) 0 ∧
    jetNorm r (fun z => I z-I' z) 0 ≤
      gaussianScale (Fintype.card (AmbientIndex ι n)) g * Kbase *
        ∫ v in transportDomain T S, jetNorm r (fun z =>
          movingWeight T S R m g C v z - movingWeight T S R m' g C' v z) 0 := by
  intro I I'
  let D := transportDomain T S
  let μ : Measure D := volume.comap Subtype.val
  let c := gaussianScale (Fintype.card (AmbientIndex ι n)) g
  have hc := gaussianScale_pos (Fintype.card (AmbientIndex ι n)) hg
  have hD : IsOpen D := transportDomain_open T S
  let f : E → D → W := fun t v => Φ t (heldRead T S (R t) v)
  let p : E → D → ℝ := fun t v => movingWeight T S R m g C v t
  let q : E → D → ℝ := fun t v => movingWeight T S R m' g C' v t
  let a : E → D → ℝ := fun t v =>
    movingExponent T S (R t) (m t) g C v + chartLogWeight T S R v t
  let b : E → D → ℝ := fun t v =>
    movingExponent T S (R t) (m' t) g C' v + chartLogWeight T S R v t
  obtain ⟨M,d,hM,hd,hLog⟩ := moving_log_dom r T S R m g hg C γ hγ hγ₁ hcl hR₀ hR hm
  obtain ⟨M',d',hM',hd',hLog'⟩ := moving_log_dom r T S R m' g hg C' γ hγ hγ₁
    hcl' hR₀ hR hm'
  have hEq := movingWeight_log_uniform T S R m g C 0 hR₀ (fun i => (hR i).continuousAt)
  have hEq' := movingWeight_log_uniform T S R m' g C' 0 hR₀ (fun i => (hR i).continuousAt)
  have h := hF.and (hLog.and (hLog'.and (hEq.and (hEq'.and hNear))))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp h
  let U := Metric.ball (0 : E) δ
  have hU : IsOpen U := Metric.isOpen_ball
  have h0 : 0 ∈ U := Metric.mem_ball_self hδ
  have hTest (t : E) (ht : t ∈ U) (v : D) : LiftFlatScore.JetAt r (f · v) t K :=
    (hδ' (Metric.mem_ball.mp ht)).1 v
  have hGauss (e : ℝ) (he : 0 < e) :
      Integrable (fun v : D => Real.exp (-(e / 2) * ‖(v : ι → Amb n)‖ ^ 2)) μ := by
    let i := MeasurableEmbedding.subtype_coe hD.measurableSet
    change Integrable ((fun v : ι → Amb n => Real.exp (-(e / 2) * ‖v‖ ^ 2)) ∘ Subtype.val) μ
    apply i.integrable_map_iff.mp
    rw [map_comap_subtype_coe hD.measurableSet]
    exact (integrable_ambient_gauss (ι := ι) (n := n) (e / 2) (by positivity)).restrict
  obtain ⟨L,hL₁,hDom₁⟩ := gaussian_jet_majorant μ r U f a
    (fun v => ‖(v : ι → Amb n)‖ ^ 2) d M K hd hM hK (hGauss d hd)
    (fun _ => sq_nonneg _) hTest
    (fun t ht v => (hδ' (Metric.mem_ball.mp ht)).2.1 v v.property)
  obtain ⟨L',hL₂,hDom₂⟩ := gaussian_jet_majorant μ r U f b
    (fun v => ‖(v : ι → Amb n)‖ ^ 2) d' M' K hd' hM' hK (hGauss d' hd')
    (fun _ => sq_nonneg _) hTest
    (fun t ht v => (hδ' (Metric.mem_ball.mp ht)).2.2.1 v v.property)
  have heqp (t : E) (ht : t ∈ U) (v : D) :
      (p · v) =ᶠ[nhds t] fun z => Real.exp (a z v) :=
    Filter.mem_of_superset (hU.mem_nhds ht) fun z hz =>
      (hδ' (Metric.mem_ball.mp hz)).2.2.2.1 v v.property
  have heqq (t : E) (ht : t ∈ U) (v : D) :
      (q · v) =ᶠ[nhds t] fun z => Real.exp (b z v) :=
    Filter.mem_of_superset (hU.mem_nhds ht) fun z hz =>
      (hδ' (Metric.mem_ball.mp hz)).2.2.2.2.1 v v.property
  have hm₁ (t : E) (_ht : t ∈ U) :
      AEStronglyMeasurable (fun v : D => p t v • f t v) μ ∧
        AEStronglyMeasurable (fun v : D => q t v • f t v) μ := by
    have hf : Measurable (f t) :=
      ((hΦ t).comp (heldRead_measurable T S (R t))).comp measurable_subtype_coe
    exact ⟨((moving_weight_measurable T S R m g C t).smul hf).aestronglyMeasurable,
      ((moving_weight_measurable T S R m' g C' t).smul hf).aestronglyMeasurable⟩
  have hD₁ : ∀ v : D, 0 ≤ L v ∧ 0 ≤ L' v := fun v =>
    ⟨(norm_nonneg _).trans ((hDom₁ 0 h0 v).2 0 (Nat.zero_le r)),
      (norm_nonneg _).trans ((hDom₂ 0 h0 v).2 0 (Nat.zero_le r))⟩
  have hDom : ∀ᵐ v ∂μ, ContDiffOn ℝ r (fun z => p z v • f z v) U ∧
      ContDiffOn ℝ r (fun z => q z v • f z v) U ∧
      ∀ t ∈ U, ∀ k ≤ r,
        ‖iteratedFDeriv ℝ k (fun z => p z v • f z v) t‖ ≤ L v + L' v ∧
          ‖iteratedFDeriv ℝ k (fun z => q z v • f z v) t‖ ≤ L v + L' v := by
    filter_upwards with v
    have hp (t : E) (ht : t ∈ U) :
        (fun z => p z v • f z v) =ᶠ[nhds t] fun z => Real.exp (a z v) • f z v :=
      (heqp t ht v).mono fun z hz => congrArg (fun a : ℝ => a • f z v) hz
    have hq (t : E) (ht : t ∈ U) :
        (fun z => q z v • f z v) =ᶠ[nhds t] fun z => Real.exp (b z v) • f z v :=
      (heqq t ht v).mono fun z hz => congrArg (fun a : ℝ => a • f z v) hz
    refine ⟨fun t ht => ((hDom₁ t ht v).1.congr_of_eventuallyEq (hp t ht)).contDiffWithinAt,
      fun t ht => ((hDom₂ t ht v).1.congr_of_eventuallyEq (hq t ht)).contDiffWithinAt,
      fun t ht k hk => ⟨?_, ?_⟩⟩
    · rw [((hp t ht).iteratedFDeriv ℝ k).eq_of_nhds]
      exact ((hDom₁ t ht v).2 k hk).trans (le_add_of_nonneg_right (hD₁ v).2)
    · rw [((hq t ht).iteratedFDeriv ℝ k).eq_of_nhds]
      exact ((hDom₂ t ht v).2 k hk).trans (le_add_of_nonneg_left (hD₁ v).1)
  have hTest' : ∀ᵐ v ∂μ, ContDiffAt ℝ r (f · v) 0 ∧
      jetNorm r (f · v) 0 ≤ Kbase := by
    filter_upwards with v
    exact ⟨(hTest 0 h0 v).smooth, hF₀ v⟩
  have hpq : ∀ᵐ v ∂μ, ContDiffAt ℝ r (p · v) 0 ∧ ContDiffAt ℝ r (q · v) 0 := by
    filter_upwards with v
    exact ⟨((hδ' (Metric.mem_ball.mp h0)).2.1 v v.property).1.exp.congr_of_eventuallyEq
      (heqp 0 h0 v),
      ((hδ' (Metric.mem_ball.mp h0)).2.2.1 v v.property).1.exp.congr_of_eventuallyEq
        (heqq 0 h0 v)⟩
  have hL' : Integrable (fun v : D => jetNorm r (fun z => p z v-q z v) 0) μ := by
    let i := MeasurableEmbedding.subtype_coe hD.measurableSet
    let H := fun v : ι → Amb n => jetNorm r (fun z =>
      movingWeight T S R m g C v z - movingWeight T S R m' g C' v z) 0
    change Integrable (H ∘ Subtype.val) μ
    apply i.integrable_map_iff.mp
    rwa [map_comap_subtype_coe hD.measurableSet]
  obtain ⟨hs,hJ⟩ := integral_difference_jet μ r hU h0 f p q (fun v => L v + L' v)
    (hL₁.add hL₂) hTest' hpq hm₁ hDom hL'
  have he : (fun z => I z - I' z) =ᶠ[nhds (0 : E)] fun z => c •
      ((∫ v : D, p z v • f z v ∂μ) - ∫ v : D, q z v • f z v ∂μ) := by
    filter_upwards [hU.mem_nhds h0] with z hz
    dsimp [I,I']
    rw [mixed_gaussian_integral T S (R z) (m z) g hg C hC γ hγ hγ₁ hcl
      (hδ' (Metric.mem_ball.mp hz)).2.2.2.2.2 (Φ z) (hΦ z) (hCap z),
      mixed_gaussian_integral T S (R z) (m' z) g hg C' hC' γ hγ hγ₁ hcl'
      (hδ' (Metric.mem_ball.mp hz)).2.2.2.2.2 (Φ z) (hΦ z) (hCap z)]
    rw [← integral_subtype_comap hD.measurableSet, ← integral_subtype_comap hD.measurableSet,
      smul_sub]
    rfl
  refine ⟨(contDiffAt_const.smul hs).congr_of_eventuallyEq he, ?_⟩
  have hJ' : jetNorm r (fun z => I z-I' z) 0 =
      c * jetNorm r (fun z => (∫ v : D, p z v • f z v ∂μ) -
        ∫ v : D, q z v • f z v ∂μ) 0 := by
    unfold jetNorm jetNormOver
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
    let F := fun z => (∫ v : D, p z v • f z v ∂μ) - ∫ v : D, q z v • f z v ∂μ
    change (k.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ k (c • F) 0‖ =
      c * ((k.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ k F 0‖)
    rw [iteratedFDeriv_const_smul_apply (hs.of_le (by
      exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk))),
      norm_smul, Real.norm_of_nonneg hc.le]
    ring
  rw [hJ']
  have hJ'' : (∫ v : D, jetNorm r (fun z => p z v-q z v) 0 ∂μ) =
      ∫ v in D, jetNorm r (fun z =>
        movingWeight T S R m g C v z - movingWeight T S R m' g C' v z) 0 :=
    by
      let F := fun v : ι → Amb n => jetNorm r (fun z =>
        movingWeight T S R m g C v z - movingWeight T S R m' g C' v z) 0
      change (∫ v : D, F v ∂μ) = ∫ v in D, F v
      exact integral_subtype_comap hD.measurableSet F
  rw [hJ''] at hJ
  exact (mul_le_mul_of_nonneg_left hJ hc.le).trans_eq (by ring)

end
end SigmaModel.WeightLaw



