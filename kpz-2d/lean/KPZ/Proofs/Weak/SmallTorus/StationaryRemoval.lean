module

public import KPZ.Statements.Weak.SmallTorus
import KPZ.Proofs.Common.NoiseRegions
public import KPZ.Proofs.Sec08.StationaryRemoval.Restriction
import KPZ.Proofs.Sec08.StationaryRemoval.Geometry
import KPZ.Proofs.Sec08.StationaryRemoval.Laws
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Closed.FoundationsStationaryInvariance
import KPZ.Proofs.Closed.RemovalPartRatio
import KPZ.Proofs.Foundations.Flow.Pullback.Blocks
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import KPZ.Proofs.Weak.SmallTorus.NoiseOneInterval

/-!
# Lemma 8.5 at a stationary start

Copy of `lean/KPZ/Proofs/Sec08/StationaryRemoval.lean` (original paper) for tori of side `1 ≤ l` in place of
`8 ≤ l`, in a namespace with the suffix `SmallTorus`, for paper 1, Lemma A.7 (`l.input`). The side
enters only through lemmas of the original paper, replaced here by their copies for `1 ≤ l`:
`KPZ.Weak.noiseOneInterval` (Lemma 8.5), `KPZ.Weak.longHeights` (Lemma 8.6) and
`KPZ.Weak.stationaryRemoval` (Lemma 8.5 at a stationary start).

At time `-t₀/2` start with an independent sample from the stationary law.
Apply the ordinary removal estimate on the interval, then use stationarity and independence
of the future to recover the original start, as in Step 5 of the proof of Lemma 8.5.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SmallTorus

open Foundations Foundations.StationaryRemovalProof

private theorem flow_product_future_indep {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height}
    [IsProbabilityMeasure μ] {η : Mollifier} {d v a : ℝ} (ha : 0 < a)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P)
    (hper : ∀ᵐ h : Height ∂μ, IsPeriodic l h) :
    let ζ : NoiseSpace l → Height × Ω → ℝ := fun f q => ξ f q.2
    let H : Height × Ω → Height := fun q => flow η d v ζ (-a) 0 q.1 q
    Indep (MeasurableSpace.comap H inferInstance) (noiseSigma ζ (Ici 0 ×ˢ univ)) (μ.prod P) := by
  intro ζ H
  have hζ := StationaryProof.product_noise hξ μ
  have hslab : Icc (-a) 0 ⊆ Iic (0 : ℝ) := Icc_subset_Iic_self
  have hle := Regional.noiseSigma_mono (ξ := ζ) (prod_mono hslab (Subset.rfl : (univ : Set Plane) ⊆ univ))
  let ambient : MeasurableSpace (Height × Ω) := inferInstance
  let A := MeasurableSpace.comap (Prod.fst : Height × Ω → Height) inferInstance
  let B := noiseSigma ζ (Icc (-a) 0 ×ˢ univ)
  let C := noiseSigma ζ (Ici 0 ×ˢ univ)
  let _ : MeasurableSpace (Height × Ω) := ambient
  have hBC : Indep B C (μ.prod P) :=
    indep_of_indep_of_le_left (Pullback.time_indep hζ.toIsWhiteNoise 0) hle
  have hi : Indep (A ⊔ B) C (μ.prod P) := by
    apply indep_join_left measurable_fst.comap_le (Regional.noiseSigma_le hζ.toIsWhiteNoise)
      (Regional.noiseSigma_le hζ.toIsWhiteNoise) hBC
    exact indep_of_indep_of_le_right (StationaryProof.product_indep hξ μ univ)
      (sup_le (Regional.noiseSigma_mono (subset_univ _)) (Regional.noiseSigma_mono (subset_univ _)))
  obtain ⟨Ψ, hΨ, hΨeq⟩ :=
    (flowBasic η d v l hd hv hdl hlt _ (μ.prod P) ζ hζ (-a) 0 (neg_nonpos.mpr ha.le)).2.1
  let U (q : Height × Ω) := Ψ ((0, q.1), q)
  have hU : Measurable[A ⊔ B] U := by
    have hfst : Measurable[A ⊔ B] (Prod.fst : Height × Ω → Height) :=
      measurable_iff_comap_le.2 le_sup_left
    exact hΨ.comp ((measurable_const.prodMk hfst).prodMk (measurable_id'' le_sup_right))
  have hUeq : H =ᵐ[μ.prod P] U := by
    filter_upwards [hΨeq 0 ⟨neg_nonpos.mpr ha.le, le_rfl⟩,
      (measurePreserving_fst (μ := μ) (ν := P)).quasiMeasurePreserving.ae hper] with q hq hp
    exact hq _ hp
  have hh : @IndepFun (Height × Ω) Height (Height × Ω) _ _ C U id (μ.prod P) := by
    rw [@IndepFun_iff_Indep (Height × Ω) Height (Height × Ω) ambient inferInstance C
      U id (μ.prod P), MeasurableSpace.comap_id]
    exact indep_of_indep_of_le_left hi hU.comap_le
  have hh' := hh.congr hUeq.symm (EventuallyEq.rfl : id =ᵐ[μ.prod P] id)
  change Indep (MeasurableSpace.comap H inferInstance) (C.comap id) (μ.prod P) at hh'
  simpa only [MeasurableSpace.comap_id] using hh'

private theorem measurable_mass_moment (p : ℝ) :
    Measurable (fun z : ℝ≥0∞ × ℝ≥0∞ => (z.1 / z.2) ^ (2 : ℝ) + (z.1 / z.2) ^ (-p)) :=
  ((measurable_fst.div measurable_snd).pow_const _).add
    ((measurable_fst.div measurable_snd).pow_const _)

public theorem removal_partStationary : KPZ.Weak.StationaryRemoval.Stmt := by
  classical
  intro η C₀ hC₀ p hp
  obtain ⟨C, hC, hratio⟩ := KPZ.Weak.noiseOneInterval η C₀ hC₀ p hp
  refine ⟨C, hC, ?_⟩
  intro d v hw l hl₈ hdl hlt Ω _ P _ ξ hξ μ hμ H₀ hH₀ hper₀ hHlaw hi₀
    t b t₀ ht₀ ht₀t ht₀two hb y J hJ hJt ν₀ hν₀ hν₀eq G hG
  let a := t₀ / 2
  let u := t + b
  let K := J \ Icc 0 t₀
  let J' := Icc (-a) 0 ∪ J
  let K' := J' \ middleHalf (-a) (3 * a)
  have ha : 0 < a := half_pos ht₀
  have hu : 0 < u := by dsimp [u]; linarith
  have h3a : 3 * a ≤ u := by dsimp [a, u]; linarith
  have hmid : middleHalf (-a) (3 * a) = Icc 0 t₀ := by
    rw [middle_half_stationary, show 2 * a = t₀ by dsimp [a]; ring]
  have hK : MeasurableSet K := hJ.diff measurableSet_Icc
  have hJ' : MeasurableSet J' := measurableSet_Icc.union hJ
  have hK' : MeasurableSet K' := hJ'.diff measurableSet_Icc
  have hbound : Bornology.IsBounded J' :=
    (Metric.isBounded_Icc _ _).union ((Metric.isBounded_Icc _ _).subset hJt)
  have hJ₀ : J ⊆ Ici 0 := fun _ h => (hJt h).1
  have hK₀ : K ⊆ Ici 0 := fun _ h => hJ₀ h.1
  have hl := (ENNReal.ofReal_pos.2 hw.d_pos).trans_le hdl
  have hc := StationaryProof.measurable_center hl hlt
  have ⟨hGm, hGp, hG₁, hGext, hGclamp⟩ := stationary_insert ha hu (G := G) (by
    rcases hG with h | ⟨r, q, hr, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨r, q, by simpa only [a, mul_div_assoc] using hr, h⟩)
  -- Compare the evolved independent start and the original start on the same space.
  let : IsProbabilityMeasure μ := hμ.1
  let Q := μ.prod P
  let ζ : NoiseSpace l → Height × Ω → ℝ := fun f q => ξ f q.2
  let H : Height × Ω → Height := fun q => flow η d v ζ (-a) 0 q.1 q
  let U : Height × Ω → Height := center l ∘ H
  let V : Height × Ω → Height := center l ∘ H₀ ∘ Prod.snd
  have hζ : IsRegularWhiteNoise l ζ Q := StationaryProof.product_noise hξ μ
  have hsnd : MeasurePreserving (Prod.snd : Height × Ω → Ω) Q P := measurePreserving_snd
  have hfst : MeasurePreserving (Prod.fst : Height × Ω → Height) Q μ := measurePreserving_fst
  have hH : Measurable H := StationaryProof.measurable_random_flow hw.d_pos hw.v_pos.le hdl
    hζ (neg_nonpos.mpr ha.le) measurable_fst
  have hU : Measurable U := hc.comp hH
  have hV : Measurable V := hc.comp (hH₀.comp measurable_snd)
  have hper : ∀ᵐ q ∂Q, IsPeriodic l ((q : Height × Ω).1) :=
    hfst.quasiMeasurePreserving.ae (hμ.2.1.mono fun _ h => h.1)
  have hHper : ∀ᵐ q ∂Q, IsPeriodic l (H q) := by
    filter_upwards [hper, (flowBasic η d v l hw.d_pos hw.v_pos.le hdl hlt
      _ Q ζ hζ (-a) 0 (neg_nonpos.mpr ha.le)).2.2.1] with q hq hω
    exact (hω _ hq).1
  have hUlaw : Q.map U = μ := by
    exact (stationaryInvariance η d v l hw.d_pos hw.v_pos.le hdl hlt μ hμ).1
      _ Q ζ hζ (-a) Prod.fst measurable_fst hfst.map_eq
      (StationaryProof.product_indep hξ μ _) 0 (neg_neg_of_pos ha)
  have hVlaw : Q.map V = μ := by
    change Q.map ((center l ∘ H₀) ∘ Prod.snd) = μ
    rw [← Measure.map_map (hc.comp hH₀) measurable_snd, hsnd.map_eq]
    exact hHlaw
  have hUi : Indep (MeasurableSpace.comap U inferInstance) (noiseSigma ζ (Ici 0 ×ˢ univ)) Q := by
    apply indep_of_indep_of_le_left
      (flow_product_future_indep (η := η) ha hw.d_pos hw.v_pos.le hdl hlt hξ
        (hμ.2.1.mono fun _ h => h.1))
    change (MeasurableSpace.comap (center l ∘ H) inferInstance) ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hc.comap_le
  have hVi : Indep (MeasurableSpace.comap V inferInstance) (noiseSigma ζ (Ici 0 ×ˢ univ)) Q := by
    change Indep (MeasurableSpace.comap ((center l ∘ H₀) ∘ Prod.snd) inferInstance) _ Q
    rw [noiseSigma_pullback ξ Prod.snd, ← MeasurableSpace.comap_comp]
    apply indep_pullback hsnd _ (hc.comp hH₀).comap_le (Regional.noiseSigma_le hξ.toIsWhiteNoise)
    apply indep_of_indep_of_le_left hi₀
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hc.comap_le
  obtain ⟨κ₀, hκ₀, hκ₀eq⟩ := maximiserMeasurable.2.2.2 u hu l hl hlt y
  obtain ⟨κ₁, hκ₁, hκ₁eq⟩ := maximiserMeasurable.2.2.2 (u + a) (add_pos hu ha) l hl hlt y
  let κ := κ₀ ×ₖ Kernel.const Height (Measure.dirac y)
  let κext := κ₁ ×ₖ Kernel.const Height (Measure.dirac y)
  let N := κ.comap U hU
  let M := κ.comap V hV
  let L : Kernel (Height × Ω) (Plane × Plane) := κext.comap Prod.fst measurable_fst
  have hNeq : ∀ᵐ q ∂Q, N q = (maximiser u (H q) y).prod (Measure.dirac y) := by
    filter_upwards [hHper] with q hq
    simp only [N, κ, Kernel.comap_apply, Kernel.prod_apply, Kernel.const_apply,
      hκ₀eq _ (Pullback.periodic_center hq), U, Function.comp_apply,
      maximiser_center hl hlt hu hq]
  have hLeq : ∀ᵐ q ∂Q, L q = (maximiser (u + a) q.1 y).prod (Measure.dirac y) := by
    filter_upwards [hper] with q hq
    simp only [L, κext, Kernel.comap_apply, Kernel.prod_apply, Kernel.const_apply, hκ₁eq _ hq]
  have hMeq : ∀ᵐ q ∂Q, M q = ν₀ q.2 := by
    filter_upwards [hsnd.quasiMeasurePreserving.ae hper₀,
      hsnd.quasiMeasurePreserving.ae hν₀eq] with q hq hqe
    simp only [M, κ, Kernel.comap_apply, Kernel.prod_apply, Kernel.const_apply,
      hκ₀eq _ (Pullback.periodic_center hq), V, Function.comp_apply,
      maximiser_center hl hlt hu hq, hqe, u]
  have hEqJ := stationaryRemoval η d v l hw.d_pos hw.v_pos.le hdl hlt _ Q ζ hζ
    a u ha hu y Prod.fst measurable_fst hper N L inferInstance inferInstance hNeq hLeq J hJ hJ₀
  have hEqK := stationaryRemoval η d v l hw.d_pos hw.v_pos.le hdl hlt _ Q ζ hζ
    a u ha hu y Prod.fst measurable_fst hper N L inferInstance inferInstance hNeq hLeq K hK hK₀
  let factor (q : Height × Ω) := ENNReal.ofReal (Real.exp
      (smoothedHeight (u + a) q.1 y - smoothedHeight u (H q) y))
  have hcases : ∀ᵐ q ∂Q,
      pathMass η d v ζ J 0 u N G q = factor q * pathMass η d v ζ J' (-a) u L G q ∧
      pathMass η d v ζ K 0 u N G q = factor q * pathMass η d v ζ K' (-a) u L G q := by
    filter_upwards [hEqJ, hEqK] with q hqJ hqK
    refine ⟨(hqJ G hGm).trans ?_, (hqK G hGm).trans ?_⟩
    · rw [pathMass_congr_factor (fun x z => hGclamp x z)]
    · rw [pathMass_congr_factor (fun x z => hGclamp x z)]
      congr 1
      symm
      exact pathMass_congr_active hw.d_pos hw.v_pos.le hl hK' (measurableSet_Icc.union hK)
        (by simpa only [K', J', K, hmid, show 2 * a = t₀ by dsimp [a]; ring] using
          stationarity_active_eq (J := J) a) (-a) u L G q
  -- Both extended masses are bounded in mean by one by independence of the earlier start.
  have hposJ := mass_positive_finite_product hξ (η := η) hw.d_pos hw.v_pos.le hdl
    μ κext hJ' (-a) u hGm hGp hG₁
  have hposK := mass_positive_finite_product hξ (η := η) hw.d_pos hw.v_pos.le hdl
    μ κext hK' (-a) u hGm hGp hG₁
  let ambient : MeasurableSpace (Height × Ω) := inferInstance
  let A := MeasurableSpace.comap (Prod.fst : Height × Ω → Height) inferInstance
  let E := noiseSigma ζ ((Icc (-a) (3 * a))ᶜ ×ˢ univ)
  let S := noiseSigma ζ (Icc (-a) (3 * a) ×ˢ univ)
  let _ : MeasurableSpace (Height × Ω) := ambient
  have hA : A ≤ ambient := measurable_fst.comap_le
  have hE : E ≤ ambient := Regional.noiseSigma_le hζ.toIsWhiteNoise
  have hS : S ≤ ambient := Regional.noiseSigma_le hζ.toIsWhiteNoise
  have hInd : Indep (A ⊔ E) S Q :=
    indep_join_left hA hE hS (KPZ.indep_noiseSigma_compl hζ.toIsWhiteNoise _)
      (indep_of_indep_of_le_right (StationaryProof.product_indep hξ μ univ)
        (sup_le (Regional.noiseSigma_mono (subset_univ _)) (Regional.noiseSigma_mono (subset_univ _))))
  have hLmeas : Measurable[A ⊔ E] (fun q => L q) := by
    have hm : Measurable[A ⊔ E] (Prod.fst : Height × Ω → Height) :=
      measurable_iff_comap_le.2 le_sup_left
    simp only [L, Kernel.comap_apply]
    exact κext.measurable.comp hm
  let W (q : Height × Ω) := (pathMass η d v ζ J' (-a) u L G q,
    pathMass η d v ζ K' (-a) u L G q)
  let F (z : ℝ≥0∞ × ℝ≥0∞) := (z.1 / z.2) ^ (2 : ℝ) + (z.1 / z.2) ^ (-p)
  have hmoment : ∫⁻ q, F (W q) ∂Q ≤ ENNReal.ofReal C := by
    have hh := hratio d v hw l hl₈ hdl _ Q ζ hζ J' (-a) u (by linarith) hJ' hbound L
      inferInstance (-a) (3 * a) le_rfl (by linarith) h3a (by dsimp [a]; linarith)
      ⟨A ⊔ E, sup_le hA hE⟩ hLmeas le_sup_right hInd G hGext hposJ hposK univ MeasurableSet.univ
    simpa only [Measure.restrict_univ, measure_univ, mul_one] using hh
  let T (q : Height × Ω) := (pathMass η d v ζ J 0 u N G q, pathMass η d v ζ K 0 u N G q)
  let Z (ω : Ω) := (pathMass η d v ξ J 0 u ν₀ G ω, pathMass η d v ξ K 0 u ν₀ G ω)
  have hT : Measurable T :=
    (Measurability.measurable_pathMass η hw.d_pos hw.v_pos.le hl hζ.measurable_uncurry hJ _ _ _ hGm).prodMk
      (Measurability.measurable_pathMass η hw.d_pos hw.v_pos.le hl hζ.measurable_uncurry hK _ _ _ hGm)
  have hZ : Measurable Z :=
    (Measurability.measurable_pathMass η hw.d_pos hw.v_pos.le hl hξ.measurable_uncurry hJ _ _ _ hGm).prodMk
      (Measurability.measurable_pathMass η hw.d_pos hw.v_pos.le hl hξ.measurable_uncurry hK _ _ _ hGm)
  -- The centered starts have the same law jointly with the future noise.
  have hmap : P.map Z = Q.map T := by
    rw [← hsnd.map_eq, Measure.map_map hZ measurable_snd]
    refine (Measure.map_congr ?_).trans
      (future_mass_pair_law hζ hw.d_pos hw.v_pos.le hdl hu hJ hK hGm κ hV hU
        (hVlaw.trans hUlaw.symm) hVi hUi)
    filter_upwards [hMeq] with q hq
    have he (A : Set ℝ) : pathMass η d v ζ A 0 u M G q = pathMass η d v ξ A 0 u ν₀ G q.2 := by
      calc
        _ = pathMass η d v ζ A 0 u (ν₀.comap Prod.snd measurable_snd) G q :=
          pathMass_congr_kernel hq
        _ = _ := rfl
    exact Prod.ext (he J).symm (he K).symm
  have hFP : ∀ᵐ q ∂Q, (T q).1 ≠ 0 ∧ (T q).1 ≠ ⊤ ∧ (T q).2 ≠ 0 ∧ (T q).2 ≠ ⊤ := by
    filter_upwards [hcases, hposJ, hposK] with q he hj hk
    have hn : factor q ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    have hnt : factor q ≠ ⊤ := ENNReal.ofReal_ne_top
    dsimp only [T]
    rw [he.1, he.2]
    exact ⟨mul_ne_zero hn hj.1, ENNReal.mul_ne_top hnt hj.2,
      mul_ne_zero hn hk.1, ENNReal.mul_ne_top hnt hk.2⟩
  have hOK : MeasurableSet {z : ℝ≥0∞ × ℝ≥0∞ | z.1 ≠ 0 ∧ z.1 ≠ ⊤ ∧ z.2 ≠ 0 ∧ z.2 ≠ ⊤} :=
    ((measurableSet_eq_fun measurable_fst measurable_const).compl).inter
      (((measurableSet_eq_fun measurable_fst measurable_const).compl).inter
        (((measurableSet_eq_fun measurable_snd measurable_const).compl).inter
          ((measurableSet_eq_fun measurable_snd measurable_const).compl)))
  refine ⟨(ae_map_iff hZ.aemeasurable hOK).1 (by
    rw [hmap]
    exact (ae_map_iff hT.aemeasurable hOK).2 hFP), ?_⟩
  change (∫⁻ ω, F (Z ω) ∂P) ≤ _
  rw [← lintegral_map (measurable_mass_moment p) hZ, hmap,
    lintegral_map (measurable_mass_moment p) hT]
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hmoment
  filter_upwards [hcases] with q hq
  have hn : factor q ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have he : (T q).1 / (T q).2 = (W q).1 / (W q).2 := by
    dsimp only [T, W]
    rw [hq.1, hq.2, ENNReal.mul_div_mul_left _ _ hn ENNReal.ofReal_ne_top]
  simp only [F, he]

end KPZ.SmallTorus

namespace KPZ.Weak

/-- The removal at a stationary start on every torus of side `l ≥ 1`. -/
public theorem stationaryRemoval : StationaryRemoval.Stmt := KPZ.SmallTorus.removal_partStationary

end KPZ.Weak
