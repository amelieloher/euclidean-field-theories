module

public import SigmaModel.Proofs.Bg.Sphere.Zonal.Smoothing
public import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.ZonalSmoothingWeighted

/-!
# Weighted patch averages for SpinActionSmoothing

Apply the density-ratio estimate of L3282 only in the coordinates that move.
The frozen coordinates are integrated afterward.
-/

public section

open MeasureTheory Set Filter

namespace SigmaModel.SpinSmoothing

open Bg ZonalWeighted

private theorem continuous_zonal_pair {n : ℕ} (hn : 0 < n) (ε : ℝ) :
    Continuous (fun z : Sph n × Sph n => zonalDensity ε z.1 z.2) := by
  let o : Sph n := ⟨EuclideanSpace.single (⟨0, hn⟩ : Fin n) 1, by simp⟩
  have he (z : Sph n × Sph n) :
      zonalDensity ε z.1 z.2 = zonalProfile ε z.1 z.2 / normalizer ε o := by
    change zonalProfile ε z.1 z.2 / normalizer ε z.1 = _
    rw [normalizer_eq ε z.1 o]
  simp_rw [he]
  apply Continuous.div_const
  let a : Sph n × Sph n → Amb n := fun z => z.1
  let b : Sph n × Sph n → Amb n := fun z => z.2
  have ha : Continuous a := continuous_subtype_val.comp continuous_fst
  have hb : Continuous b := continuous_subtype_val.comp continuous_snd
  have hd : Continuous (fun z => inner ℝ (a z) (b z)) := ha.inner hb
  have hproj : Continuous (fun z => b z - inner ℝ (a z) (b z) • a z) :=
    hb.sub (hd.smul ha)
  have hexp : Continuous expNegInvGlue :=
    (show ContDiff ℝ (⊤ : ENat) expNegInvGlue from expNegInvGlue.contDiff).continuous
  unfold zonalProfile spinProj
  exact ((Real.smoothTransition.continuous.comp
    ((continuous_const.mul hd).sub continuous_const)).mul hd).mul
    (hexp.comp
      (continuous_const.sub ((hproj.norm.pow 2).div_const (ε ^ 2))))

private theorem continuous_kernel_product {ι E : Type*} [Fintype ι] [TopologicalSpace E]
    {f : E × E → ℝ} (hf : Continuous f) :
    Continuous (fun z : (ι → E) × (ι → E) => ∏ x, f (z.1 x, z.2 x)) := by
  refine continuous_finsetProd _ fun x _ => ?_
  exact hf.comp (((continuous_apply x).comp continuous_fst).prodMk
    ((continuous_apply x).comp continuous_snd))

theorem continuous_zonal_slices {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace Ω] [FirstCountableTopology Ω] [CompactSpace Ω] {n : ℕ} (hn : 0 < n)
    {ε : ℝ}
    {F : Ω × Config ι n → ℝ} (hF : Continuous F) :
    Continuous (fun z : Ω × Config ι n => zonalAverage ε (fun v => F (z.1, v)) z.2) := by
  let k (z : Config ι n × Config ι n) := ∏ x, zonalDensity ε (z.1 x) (z.2 x)
  have hk : Continuous k := continuous_kernel_product (continuous_zonal_pair hn ε)
  let f (z : (Ω × Config ι n) × Config ι n) := k (z.1.2, z.2) * F (z.1.1, z.2)
  have hf : Continuous f :=
    (hk.comp (continuous_fst.snd.prodMk continuous_snd)).mul
      (hF.comp (continuous_fst.fst.prodMk continuous_snd))
  have : IsFiniteMeasure (productUnif ι n) := by unfold productUnif sphUnif; infer_instance
  have he (z : Ω × Config ι n) :
      zonalAverage ε (fun v => F (z.1, v)) z.2 = ∫ v, f (z, v) ∂productUnif ι n := by
    unfold zonalAverage
    apply integral_congr_ae
    exact .of_forall fun v => by simp only [f, k, smul_eq_mul]
  simp_rw [he, continuous_iff_continuousAt]
  intro z
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => B)
  · exact .of_forall fun z' =>
      (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact .of_forall fun z' => .of_forall fun v => hB (z', v) (mem_univ _)
  · exact integrable_const B
  · exact .of_forall fun v =>
      (hf.comp (continuous_id.prodMk continuous_const)).continuousAt

theorem weighted_zonal_slices (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
        [TopologicalSpace Ω] [FirstCountableTopology Ω] [CompactSpace Ω]
        [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
        (μ : Measure Ω) [IsFiniteMeasure μ]
        (ε p K : ℝ) (u F : Ω × Config ι n → ℝ),
        0 < ε → ε ≤ 1 / 2 → 1 ≤ p → 1 ≤ K → Continuous u → Continuous F →
        (∀ z, 0 ≤ u z) →
        (∀ a q v, (∀ x, dist (q x) (v x) ≤ 2 * ε) → u (a, q) ≤ K * u (a, v)) →
        (∫ z, u z * ‖zonalAverage ε (fun v => F (z.1, v)) z.2‖ ^ p
          ∂μ.prod (productUnif ι n)) ≤
            C ^ p * K * ∫ z, u z * ‖F z‖ ^ p ∂μ.prod (productUnif ι n) := by
  obtain ⟨C, hC, hweighted⟩ := ZonalSmoothingWeighted.proof n hn 0
  obtain ⟨D, hD, hsmooth⟩ := ZonalSmoothing.proof n hn
  refine ⟨C, hC, ?_⟩
  intro Ω ι _ _ _ _ _ _ _ μ _ ε p K u F hε hε' hp hK hu hF hu0 hratio
  have : IsFiniteMeasure (productUnif ι n) := by unfold productUnif sphUnif; infer_instance
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  let h (z : Ω × Config ι n) := zonalAverage ε (fun v => F (z.1, v)) z.2
  have hh : Continuous h := continuous_zonal_slices hn hF
  have hInt (f : Ω × Config ι n → ℝ) (hf : Continuous f) :
      Integrable (fun z => u z * ‖f z‖ ^ p) (μ.prod (productUnif ι n)) :=
    (hu.mul
      (hf.norm.rpow_const fun _ => Or.inr (zero_le_one.trans hp))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ (hInt h hh), integral_prod _ (hInt F hF), ← integral_const_mul]
  refine integral_mono (hInt h hh).integral_prod_left
    ((hInt F hF).integral_prod_left.const_mul _) fun a => ?_
  let f (v : Config ι n) := F (a, v)
  let d (v : Config ι n) := u (a, v)
  have hf : Continuous f := hF.comp (continuous_const.prodMk continuous_id)
  have hd : Continuous d := hu.comp (continuous_const.prodMk continuous_id)
  have hfa : ∀ v, ‖f v‖ ≤ max B 0 := fun v => (hB (a, v) (mem_univ _)).trans (le_max_left _ _)
  obtain ⟨G, hG, hG0, _⟩ :=
    hsmooth ε (max B 0) f hε hε' (le_max_right _ _) hf.stronglyMeasurable hfa
  have hDInt := hd.integrable_of_hasCompactSupport
    (μ := productUnif ι n) (HasCompactSupport.of_compactSpace _)
  have hs := hweighted ε p K d f G hε hε' hp hK hDInt (fun v => hu0 (a, v))
    (hratio a) hf.stronglyMeasurable ⟨max B 0, hfa⟩ hG hG0 [] rfl (by simp)
  simpa only [rotWord, hG0, pow_zero, div_one, f, d, h] using hs

end SigmaModel.SpinSmoothing
