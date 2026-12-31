module

public import SigmaModel.Proofs.Exp.TransferBound.MovingDom
public import SigmaModel.Proofs.Exp.TransferBound.BaseMeasure

/-!
# Differentiate the mixed Gaussian integral (DensityTransferBound, L1507–L1514)
-/

public section

namespace SigmaModel.DensityTransferBound

open GaussianCoordinates MeasureTheory Matrix Bg Set Filter
open scoped Matrix Topology

local notation "PointJet" => LiftFlatScore.JetAt

noncomputable section

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ProperSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]
  {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- The base relative pointwise weight estimate controls every mixed integral derivative. -/
theorem moving_integral_derivative (r : ℕ) (T : ι → Sph n) (S : Finset ι)
    (R : E → ι → Amb n ≃ₗᵢ[ℝ] Amb n) (m : E → ι → Amb n)
    (g : ℝ) (hg : 0 < g) (C : Matrix ι ι ℝ)
    (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hC : C.PosDef) (hCl : (C - γ • (1 : Matrix ι ι ℝ)).PosSemidef)
    (hR₀ : ∀ i, R 0 i = LinearIsometryEquiv.refl ℝ (Amb n))
    (hR : ∀ i, ContDiffAt ℝ r
      (fun z => (R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap) 0)
    (hm : ContDiffAt ℝ r m 0)
    (hNear : ∀ᶠ z in nhds (0 : E), ∀ i ∈ S, ‖R z i (T i : Amb n) - T i‖ < 1 / 8)
    (Φ : E → Config ι n → W) (hΦ : ∀ z, Measurable (Φ z))
    (hCap : ∀ z q, Φ z q ≠ 0 → ∀ i ∈ S, ‖(q i : Amb n) - R z i (T i : Amb n)‖ ≤ 1 / 8)
    (hF : ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ z in nhds (0 : E), ∀ v,
      PointJet r (fun t => Φ t (heldRead T S (R t) v)) z K)
    (B : (ι → Amb n) → ℝ) (hB : Integrable B (volume.restrict (transportDomain T S)))
    (hBase : ∀ v ∈ transportDomain T S,
      jetNorm r (movingWeight T S R m g C v) 0 *
        jetNorm r (fun t => Φ t (heldRead T S (R t) v)) 0 ≤ B v) :
    ∀ k ≤ r, ‖iteratedFDeriv ℝ k (fun t =>
      ∫ Z, Φ t (movedSample T (R t) (m t) g Z) ∂gaussianCoords 0 (componentwise n C)) 0‖ ≤
      r.factorial * gaussianScale (Fintype.card (AmbientIndex ι n)) g *
        ∫ v in transportDomain T S, B v := by
  let D := transportDomain T S
  let c := gaussianScale (Fintype.card (AmbientIndex ι n)) g
  have hc : 0 < c := gaussianScale_pos _ hg
  have hD : IsOpen D := transportDomain_open T S
  let μ : Measure D := volume.comap Subtype.val
  let f : E → D → W := fun t v => Φ t (heldRead T S (R t) v)
  let p : E → D → ℝ := fun t v => movingWeight T S R m g C v t
  let a : E → D → ℝ := fun t v =>
    movingExponent T S (R t) (m t) g C v + chartLogWeight T S R v t
  obtain ⟨K,hK,hF'⟩ := hF
  obtain ⟨M,b,hM,hb,hLog⟩ := moving_log_dom r T S R m g hg C γ hγ hγ₁ hCl hR₀ hR hm
  have hEq := movingWeight_log_uniform T S R m g C 0 hR₀ (fun i => (hR i).continuousAt)
  have h := hF'.and (hLog.and (hEq.and hNear))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp h
  let U := Metric.ball (0 : E) δ
  have hU : IsOpen U := Metric.isOpen_ball
  have h0 : 0 ∈ U := Metric.mem_ball_self hδ
  have hF'' (t : E) (ht : t ∈ U) (v : D) : PointJet r (f · v) t K :=
    (hδ' (Metric.mem_ball.mp ht)).1 v
  have hg' (t : E) (ht : t ∈ U) (v : D) :=
    (hδ' (Metric.mem_ball.mp ht)).2.1 v v.property
  have hEq' (t : E) (ht : t ∈ U) (v : D) : p t v = Real.exp (a t v) :=
    (hδ' (Metric.mem_ball.mp ht)).2.2.1 _ v.property
  have hI : Integrable (fun v : D => Real.exp (-(b / 2) * ‖(v : ι → Amb n)‖ ^ 2)) μ := by
    let e := MeasurableEmbedding.subtype_coe hD.measurableSet
    change Integrable ((fun v : ι → Amb n => Real.exp (-(b / 2) * ‖v‖ ^ 2)) ∘ Subtype.val) μ
    apply (e.integrable_map_iff).mp
    rw [map_comap_subtype_coe hD.measurableSet]
    exact (integrable_ambient_gauss (ι := ι) (n := n) (b / 2) (by positivity)).restrict
  obtain ⟨L,hL,hDom⟩ := gaussian_jet_majorant μ r U f a
    (fun v => ‖(v : ι → Amb n)‖ ^ 2) b M K hb hM (zero_le_one.trans hK) hI
    (fun _ => sq_nonneg _) hF'' hg'
  have hMeas (t : E) (ht : t ∈ U) :
      AEStronglyMeasurable (fun v : D => p t v • f t v) μ := by
    have hp : Measurable (fun v : D => p t v) := by
      have hs : ContDiffOn ℝ 2 (transportField T S (R t)) D :=
        fun v hv => (transportField_smooth_along T S (fun _ : ι → Amb n => R t)
          (fun _ => contDiffAt_const) contDiffAt_id hv).contDiffWithinAt
      have hc' := hs.continuousOn.domRestrict
      have hj := (hs.continuousOn_fderiv_of_isOpen hD (by norm_num)).domRestrict
      have hJ : Continuous (fun v : D => |(fderiv ℝ (transportField T S (R t)) v).det|) :=
        (ContinuousLinearMap.continuous_det.comp hj).abs
      have hE : Continuous (fun v : D => movingExponent T S (R t) (m t) g C v) := by
        unfold movingExponent
        have hc'' (i : ι) : Continuous (fun v : D => transportField T S (R t) v i) :=
          (continuous_apply i).comp hc'
        unfold flatten dotProduct Matrix.mulVec
        fun_prop
      exact ((Real.continuous_exp.comp hE).mul hJ).measurable
    have hf : Measurable (fun v : D => f t v) :=
      ((hΦ t).comp (heldRead_measurable T S (R t))).comp measurable_subtype_coe
    exact (hp.smul hf).aestronglyMeasurable
  have hdom : ∀ᵐ v ∂μ, ContDiffOn ℝ r (fun t => p t v • f t v) U ∧
      ∀ t ∈ U, ∀ k ≤ r, ‖iteratedFDeriv ℝ k (fun t => p t v • f t v) t‖ ≤ L v := by
    filter_upwards with v
    refine ⟨fun t ht => ?_, fun t ht k hk => ?_⟩
    · have he : (fun t => p t v • f t v) =ᶠ[nhds t] fun t => Real.exp (a t v) • f t v :=
        Filter.mem_of_superset (hU.mem_nhds ht) fun t ht =>
          congrArg (fun c : ℝ => c • f t v) (hEq' t ht v)
      exact ((hDom t ht v).1.congr_of_eventuallyEq he).contDiffWithinAt
    · have he : (fun t => p t v • f t v) =ᶠ[nhds t] fun t => Real.exp (a t v) • f t v :=
        Filter.mem_of_superset (hU.mem_nhds ht) fun t ht =>
          congrArg (fun c : ℝ => c • f t v) (hEq' t ht v)
      rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
      exact (hDom t ht v).2 k hk
  have hB' : Integrable (fun v : D => B v) μ := by
    let e := MeasurableEmbedding.subtype_coe hD.measurableSet
    change Integrable (B ∘ Subtype.val) μ
    apply (e.integrable_map_iff).mp
    rw [map_comap_subtype_coe hD.measurableSet]
    exact hB
  have hJ := integrate_relative_smul μ r hU 0 h0 f p L (fun v : D => B v)
    hL hB' hMeas hdom (Filter.Eventually.of_forall fun v => by
      have he : (p · v) =ᶠ[nhds (0 : E)] fun t => Real.exp (a t v) :=
        Filter.mem_of_superset (hU.mem_nhds h0) fun t ht => hEq' t ht v
      exact ⟨((hg' 0 h0 v).1.exp.congr_of_eventuallyEq he),
        (hF'' 0 h0 v).smooth, hBase v v.property⟩)
  have he : (fun t => ∫ Z, Φ t (movedSample T (R t) (m t) g Z) ∂
      gaussianCoords 0 (componentwise n C)) =ᶠ[nhds (0 : E)]
        fun t => c • ∫ v : D, p t v • f t v ∂μ := by
    filter_upwards [hU.mem_nhds h0] with t ht
    rw [mixed_gaussian_integral T S (R t) (m t) g hg C hC γ hγ hγ₁ hCl
      (hδ' (Metric.mem_ball.mp ht)).2.2.2 (Φ t) (hΦ t) (hCap t)]
    rw [← integral_subtype_comap hD.measurableSet]
    rfl
  intro k hk
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
  have hsm : ContDiffAt ℝ r (fun t => ∫ v : D, p t v • f t v ∂μ) 0 := by
    let F : E → D → W := fun t v => p t v • f t v
    have hmeas := IteratedFDerivMeasurable.proof μ r U F hU hMeas (hdom.mono fun _ h => h.1)
    exact ((ParametricIntegralJet.proof μ r U F L hU hL hmeas hdom).1).contDiffAt (hU.mem_nhds h0)
  rw [iteratedFDeriv_const_smul_apply' (hsm.of_le (by exact_mod_cast hk)), norm_smul,
    Real.norm_of_nonneg hc.le]
  calc
    _ ≤ c * (r.factorial * jetNorm r (fun t => ∫ v : D, p t v • f t v ∂μ) 0) :=
      mul_le_mul_of_nonneg_left (ChartEstimates.derivativeLeJet hk _ _) hc.le
    _ ≤ c * (r.factorial * ∫ v : D, B v ∂μ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ (by positivity)) hc.le
    _ = _ := by rw [integral_subtype_comap hD.measurableSet]; ring

end

end SigmaModel.DensityTransferBound


