module

public import SigmaModel.Proofs.Exp.TransferSmooth.NoiseBounds
public import SigmaModel.Proofs.Exp.TransferSmooth.SmoothIntegral
public import Mathlib.MeasureTheory.Function.Jacobian

/-! Smoothness of integration in the mixed fixed/moving coordinates of
`DensityTransferSmooth` (L1487–L1491, L1507–L1514). -/

public section

namespace SigmaModel.TransferSmooth

open MeasureTheory Set Filter GaussianCoordinates Matrix
open scoped Topology Matrix

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
  {P W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [ProperSpace P] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]

omit [CompleteSpace W] [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W] in
private theorem noise_integral_eq (T : ι → Sph n) (S : Finset ι)
    (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n) (m : ι → Amb n) (C : Matrix ι ι ℝ)
    {g : ℝ} (hg : g ≠ 0) (Φ : Config ι n → W)
    (hnear : ∀ i ∈ S, ‖R i (T i : Amb n) - T i‖ < 1 / 8)
    (hcap : ∀ q, Φ q ≠ 0 → ∀ i ∈ S, ‖(q i : Amb n) - R i (T i : Amb n)‖ ≤ 1 / 8) :
    let N := noiseChange T S R g m
    (∫ w, fieldDensity C w • Φ (spinSample T R g m w)) =
      ∫ v in heldDomain T S (1 / 3),
        |(fderiv ℝ N v).det| • (fieldDensity C (N v) • Φ (fixedRead T S R v)) := by
  intro N
  let D := heldDomain T S (1 / 3)
  have hD : IsOpen D := heldDomain_open _ _ _
  let f := fun w => fieldDensity C w • Φ (spinSample T R g m w)
  have hsup : Function.support f ⊆ N '' D := by
    intro w hw
    apply noiseChange_coverage T S R hg m w hnear
    apply hcap
    intro hz
    exact hw (by simp [f, hz])
  have hinj := noiseChange_injOn T S R hg m (by norm_num : (1 / 3 : ℝ) ≤ 1)
    (noiseChange_good T S R hnear)
  have hdiff (v) (hv : v ∈ D) : HasFDerivWithinAt N (fderiv ℝ N v) D v :=
    ((noiseChange_spatial_smooth T S R g m (r := 1) hv).differentiableAt
      (by norm_num)).hasFDerivAt.hasFDerivWithinAt
  change (∫ w, f w) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := N '' D)
    (fun w hw => by by_contra hn; exact hw (hsup hn)),
    integral_image_eq_integral_abs_det_fderiv_smul volume hD.measurableSet hdiff hinj]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hD.measurableSet] with v hv
  have hr := spinSample_noiseChange T S R hg m v
    (fun i hi => noiseChange_good T S R hnear i hi (v i) (hv i hi))
  dsimp only [f, N]
  rw [hr]

/-- The moving marginal integral, with physical spins held on the set S. -/
theorem movingGaussianSmooth (r : ℕ) (T : ι → Sph n) (S : Finset ι)
    (R : P → ι → Amb n ≃ₗᵢ[ℝ] Amb n) (m : P → ι → Amb n) (C : Matrix ι ι ℝ)
    (hC : C.PosDef) {g : ℝ} (hg : 0 < g) (Φ : P → Config ι n → W)
    (hR : ∀ i, ContDiff ℝ (r + 1 : ℕ) (fun t =>
      (R t i).toContinuousLinearEquiv.toContinuousLinearMap))
    (hRi : ∀ i, ContDiff ℝ (r + 1 : ℕ) (fun t =>
      (R t i).symm.toContinuousLinearEquiv.toContinuousLinearMap))
    (hR₀ : ∀ i, R 0 i = LinearIsometryEquiv.refl ℝ (Amb n))
    (hm : ContDiff ℝ (r + 1 : ℕ) m)
    (hcap : ∀ t q, Φ t q ≠ 0 →
      ∀ i ∈ S, ‖(q i : Amb n) - R t i (T i : Amb n)‖ ≤ 1 / 8)
    (hF : ∃ K ≥ 1, ∀ᶠ t in 𝓝 (0 : P), ∀ v,
      ContDiffAt ℝ r (fun p => Φ p (fixedRead T S (R p) v)) t ∧
      ∀ j ≤ r, ‖iteratedFDeriv ℝ j (fun p => Φ p (fixedRead T S (R p) v)) t‖ ≤ K)
    (hMeas : ∀ t, Measurable (fun v => Φ t (fixedRead T S (R t) v))) :
    ContDiffAt ℝ r (fun t =>
      ∫ w, fieldDensity C w • Φ t (spinSample T (R t) g (m t) w)) 0 := by
  let E := ι → Amb n
  let D := heldDomain T S (1 / 3)
  have hD : IsOpen D := heldDomain_open _ _ _
  let N (t : P) (v : E) := noiseChange T S (R t) g (m t) v
  let F (t : P) (v : E) := Φ t (fixedRead T S (R t) v)
  let J (t : P) (v : E) := |(fderiv ℝ (N t) v).det|
  let B : E →L[ℝ] E →L[ℝ] ℝ := (-1 / 2 : ℝ) • fieldPrecision (n := n) C
  let c := (Real.sqrt (componentwise n C).det *
    (2 * Real.pi) ^ ((Fintype.card (AmbientIndex ι n) : ℝ) / 2))⁻¹
  have hB (v : E) (hv : v ≠ 0) : 0 < -B v v := by
    have h := fieldPrecision_pos C hC v hv
    change 0 < -((-1 / 2 : ℝ) * fieldPrecision C v v)
    linarith
  have hRnear : ∀ᶠ t in 𝓝 (0 : P), ∀ i ∈ S,
      ‖R t i (T i : Amb n) - T i‖ < 1 / 8 := by
    apply (eventually_all_finset S).mpr
    intro i hi
    have h : Continuous (fun t => R t i (T i : Amb n) - T i) :=
      ((hR i).continuous.clm_apply continuous_const).sub continuous_const
    have h₀ : ‖R 0 i (T i : Amb n) - T i‖ < 1 / 8 := by
      rw [hR₀, LinearIsometryEquiv.coe_refl, id_eq, sub_self, norm_zero]
      norm_num
    exact h.continuousAt.norm.eventually_lt continuousAt_const h₀
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp hRnear
  obtain ⟨ε, hε, K, hK, hN⟩ := noiseChange_bounds T S R m hg r hR hRi hR₀ hm
  obtain ⟨K', hK', hF'⟩ := hF
  obtain ⟨ρ, hρ, hFρ⟩ := Metric.eventually_nhds_iff.mp hF'
  let U := Metric.ball (0 : P) (min δ (min ε ρ))
  have hU : IsOpen U := Metric.isOpen_ball
  have h0 : 0 ∈ U := Metric.mem_ball_self (lt_min hδ (lt_min hε hρ))
  have hnear' (t : P) (ht : t ∈ U) : ∀ i ∈ S, ‖R t i (T i : Amb n) - T i‖ < 1 / 8 :=
    hnear ((Metric.mem_ball.mp ht).trans_le (min_le_left _ _))
  have hN' (t : P) (ht : t ∈ U) (v : D) :=
    hN t (Metric.ball_subset_ball ((min_le_right δ _).trans (min_le_left ε ρ)) ht) v v.property
  have hF'' (t : P) (ht : t ∈ U) :=
    hFρ ((Metric.mem_ball.mp ht).trans_le ((min_le_right δ _).trans (min_le_right ε ρ)))
  let μ : Measure D := volume.comap Subtype.val
  have hmG (a : ℝ) (ha : 0 < a) :
      Integrable (fun v : D => Real.exp (-a * ‖(v : E)‖ ^ 2)) μ := by
    let e := MeasurableEmbedding.subtype_coe hD.measurableSet
    change Integrable ((fun v : E => Real.exp (-a * ‖v‖ ^ 2)) ∘ Subtype.val) μ
    apply (e.integrable_map_iff).mp
    rw [map_comap_subtype_coe hD.measurableSet]
    exact (integrable_wideGaussian (ι := ι) (n := n) ha).restrict
  have hmeas (t : P) (_ : t ∈ U) : AEStronglyMeasurable
      (fun v : D => Real.exp (B (N t v) (N t v)) • (J t v • F t v)) μ := by
    have hs : ContDiffOn ℝ 2 (N t) D :=
      fun v hv => (noiseChange_spatial_smooth T S (R t) g (m t) hv).contDiffWithinAt
    have hn := hs.continuousOn.domRestrict
    have hj := (hs.continuousOn_fderiv_of_isOpen hD (by norm_num)).domRestrict
    have hmJ : Measurable (fun v : D => J t v) :=
      (ContinuousLinearMap.continuous_det.comp hj).abs.measurable
    have hf : Measurable (fun v : D => F t v) := (hMeas t).comp measurable_subtype_coe
    exact ((Real.continuous_exp.comp ((B.continuous.comp hn).clm_apply hn)).measurable.smul
      (hmJ.smul hf)).aestronglyMeasurable
  have hsm := smooth_transport μ r U hU (fun t (v : D) => F t v)
    (fun t (v : D) => N t v) (fun t (v : D) => J t v) (fun v => ‖(v : E)‖)
    B hB g⁻¹ (max K K') (inv_pos.mpr hg) (hK.trans (le_max_left _ _))
    (fun _ => norm_nonneg _) hmG hmeas
    (fun t ht v => ⟨(hF'' t ht v).1, fun j hj =>
      ((hF'' t ht v).2 j hj).trans (le_max_right _ _)⟩)
    (fun t ht v => ⟨(hN' t ht v).1.1, fun j hj =>
      ((hN' t ht v).1.2 j hj).trans (by gcongr; exact le_max_left _ _)⟩)
    (fun t ht v => ⟨(hN' t ht v).2.1.1, fun j hj =>
      ((hN' t ht v).2.1.2 j hj).trans (le_max_left _ _)⟩)
    (fun t ht v => (hN' t ht v).2.2.trans (by gcongr; exact le_max_left _ _))
  have he (t : P) (ht : t ∈ U) :
      (∫ w, fieldDensity C w • Φ t (spinSample T (R t) g (m t) w)) =
        c • ∫ v : D, Real.exp (B (N t v) (N t v)) • (J t v • F t v) ∂μ := by
    rw [noise_integral_eq T S (R t) (m t) C hg.ne' (Φ t) (hnear' t ht) (hcap t)]
    rw [← integral_subtype_comap hD.measurableSet, ← integral_smul]
    apply integral_congr_ae
    filter_upwards with v
    change J t v • (fieldDensity C (N t v) • F t v) =
      c • (Real.exp (B (N t v) (N t v)) • (J t v • F t v))
    have hb : B (N t v) (N t v) =
        -(flatten (N t v) ⬝ᵥ ((componentwise n C)⁻¹ *ᵥ flatten (N t v))) / 2 := by
      change (-1 / 2 : ℝ) * fieldPrecision C (N t v) (N t v) = _
      rw [fieldPrecision_apply C (N t v) (N t v)]
      ring
    simp only [fieldDensity, hb, F, smul_smul, c]
    congr 1
    ring
  apply (hsm.contDiffAt (hU.mem_nhds h0)).const_smul c |>.congr_of_eventuallyEq
  exact Filter.mem_of_superset (hU.mem_nhds h0) fun t ht => he t ht

end

end SigmaModel.TransferSmooth


