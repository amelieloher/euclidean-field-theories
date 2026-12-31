module

public import KPZ.Statements.Foundations.ConditionalSplit
import KPZ.Proofs.Closed.FoundationsFlowMass
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.Basic.Reconstruction
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Split
import KPZ.Proofs.Foundations.Split.Gluing
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Sec08.Rough.Null
import KPZ.Proofs.Common.Bridge

/-!
# The free terminal segment

At the last active time a split bridge turns a test of the terminal segment into
a test of its starting point. The flow mass identity then gives its mixing law
as in Step 1 of the proof of Proposition 10.5.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations
open Measurability

private theorem last_bridge_test {s t u : ℝ} (hst : s < t) (htu : t < u)
    (x y : Plane) {W G : Path → ℝ≥0∞}
    (hW : Measurable W) (hG : Measurable G)
    (hleft : ∀ X, W (Path.clamp s t X) = W X) :
    (∫⁻ X, W X * G (Path.clamp t u X) ∂bridge s u x y) =
      ∫⁻ X, W X * (∫⁻ Y, G Y ∂bridge t u (X t) y) ∂bridge s u x y := by
  let f (z : Plane) := ∫⁻ Y, G Y ∂bridge t u z y
  have hf : Measurable f := by
    have h := hG.lintegral_kernel (κ := bridgeKernel t u)
    simp only [bridgeKernel_apply] at h
    exact h.comp (measurable_id.prodMk measurable_const)
  have he (z : Plane) : (∫⁻ X, f (X t) ∂bridge t u z y) = f z := by
    let := Measurability.isProbabilityMeasure_bridge t u z y
    rw [lintegral_congr_ae ((KPZ.bridge_ae_left t u z y).mono fun X hX => congrArg f hX)]
    simp
  have h₁ := bridgeSplit s t u hst htu x y W G hW hG
  have h₂ := bridgeSplit s t u hst htu x y W (fun X => f (X t)) hW
    (hf.comp (ContinuousMap.measurable_eval t))
  have hright (X : Path) : Path.clamp t u X t = X t := by
    change X (max t (min u t)) = X t
    rw [min_eq_right htu.le, max_self]
  simp_rw [hleft] at h₁
  simp_rw [hleft, hright, he] at h₂
  exact h₁.trans h₂.symm

private theorem lintegral_bridge_mix {Ω : Type} [MeasurableSpace Ω]
    (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν]
    (s u : ℝ) (ω : Ω) (μ : Measure Plane) [IsProbabilityMeasure μ] (y : Plane)
    (hν : ν ω = μ.prod (Measure.dirac y)) {G : Path → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ X, G X ∂(bridgeKernel s u ∘ₖ ν) ω) =
      ∫⁻ x, ∫⁻ X, G X ∂bridge s u x y ∂μ := by
  rw [Kernel.lintegral_comp _ _ _ hG, hν,
    lintegral_prod _ (hG.lintegral_kernel (κ := bridgeKernel s u)).aemeasurable]
  apply lintegral_congr
  intro x
  have hm : Measurable (fun z => ∫⁻ X, G X ∂(bridgeKernel s u) (x, z)) :=
    (hG.lintegral_kernel (κ := bridgeKernel s u)).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_dirac' _ hm]
  rw [bridgeKernel_apply]

private theorem freeEnd_sections {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (η : Mollifier) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    {d v s t b : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hst : s ≤ t) (hb : 0 < b) (y : Plane) {H : Ω → Height}
    (hper : ∀ᵐ ω ∂P, IsPeriodic l (H ω))
    (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν]
    (hνeq : ∀ᵐ ω ∂P, ν ω = (maximiser (t + b - s) (H ω) y).prod (Measure.dirac y))
    (κ : Kernel Ω Path)
    (hκ : ∀ᵐ ω ∂P, ∀ G : Path → ℝ≥0∞, Measurable G →
      (∫⁻ X, G X ∂κ ω) = ∫⁻ z, ∫⁻ X, G X ∂bridge t (t + b) z y
        ∂maximiser b (flow η d v ξ s t (H ω) ω) y)
    (haper : ∀ᵐ ω ∂P, IsPeriodic l (flow η d v ξ s t (H ω) ω)) :
    ∀ᵐ ω ∂P, ∀ G : Path → ℝ≥0∞, Measurable G →
      (∫⁻ X, G (Path.clamp t (t + b) X) * (mass η d v ξ (Icc s t) s (t + b) ν ω)⁻¹ *
        ENNReal.ofReal (weight η d v ξ (Icc s t) X ω) ∂(bridgeKernel s (t + b) ∘ₖ ν) ω) =
      ∫⁻ X, G X ∂κ ω := by
  let u := t + b
  let F (ω : Ω) := flow η d v ξ s t (H ω) ω
  have htu : t < u := lt_add_of_pos_right _ hb
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  obtain ⟨K, hK, hKeq⟩ := maximiserMeasurable.2.2.2 b hb l hl hlt y
  let := hK
  let L := bridgeKernel s u ∘ₖ ν
  let W (q : Ω × Path) := ENNReal.ofReal (weight η d v ξ (Icc s t) q.2 q.1)
  let M := mass η d v ξ (Icc s t) s u ν
  have hI : Icc s t ∩ Icc s u = Icc s t :=
    inter_eq_left.mpr (Icc_subset_Icc le_rfl htu.le)
  have hW : Measurable W := by
    have hm := measurable_weight η hd hv hl hξ.measurable_uncurry (I := Icc s t)
      measurableSet_Icc (Metric.isBounded_Icc s t)
    change Measurable (ENNReal.ofReal ∘
      (fun p : Path × Ω => weight η d v ξ (Icc s t) p.1 p.2) ∘ Prod.swap)
    exact ENNReal.measurable_ofReal.comp (hm.comp (measurable_swap (α := Ω) (β := Path)))
  have hMeq (ω : Ω) : M ω = ∫⁻ X, W (ω, X) ∂L ω := by
    have hs : Measurable (fun X => W (ω, X)) := hW.comp measurable_prodMk_left
    change M ω = ∫⁻ X, W (ω, X) ∂(bridgeKernel s u ∘ₖ ν) ω
    rw [Kernel.lintegral_comp _ _ _ hs]
    simp only [M, mass, hI, W, bridgeKernel_apply]
  change ∀ᵐ ω ∂P, ∀ G : Path → ℝ≥0∞, Measurable G →
    (∫⁻ X, G (Path.clamp t u X) * (M ω)⁻¹ * W (ω, X) ∂L ω) = ∫⁻ X, G X ∂κ ω
  rcases hst.eq_or_lt with he | hltst
  · have hflow (ω : Ω) : F ω = H ω := by
      apply ContinuousMap.ext
      intro z
      have h := FlowProof.flow_diagonal (η := η) (d := d) (v := v) ξ t (H ω) ω
      simpa only [F, he] using congrArg (fun g : Height => g z) h
    have hdur : u - s = b := by dsimp [u]; rw [he, add_sub_cancel_left]
    have hnull : volume (Icc s t) = 0 := by rw [he, Icc_self, measure_singleton]
    filter_upwards [hκ, hνeq, haper] with ω hκω hνω hp G hG
    have hw (X : Path) : W (ω, X) = ENNReal.ofReal (Real.exp (ξ 0 ω)) := by
      simp [W, weight, Rough.pathProfile_eq_zero hnull X, hnull]
    have hpos : ENNReal.ofReal (Real.exp (ξ 0 ω)) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    rw [hMeq, lintegral_congr hw]
    simp only [lintegral_const, measure_univ, mul_one, hw, mul_assoc,
      ENNReal.inv_mul_cancel hpos ENNReal.ofReal_ne_top]
    let : IsProbabilityMeasure (maximiser b (F ω) y) := by
      rw [← hKeq _ hp]
      infer_instance
    rw [lintegral_bridge_mix ν s u ω (maximiser b (F ω) y) y, hκω G hG]
    · apply lintegral_congr
      intro x
      rw [he]
      apply lintegral_congr_ae
      have hm : Measurable (bridgePath t u x y) := (Measurability.measurable_bridgePath t u).comp
        (measurable_prodMk_left (x := (x, y)))
      rw [bridge]
      exact (ae_map_iff hm.aemeasurable (measurableSet_eq_fun
        (hG.comp (KPZ.measurable_clamp t u)) hG)).2
        (Eventually.of_forall fun p => congrArg G (KPZ.clamp_bridgePath htu x y p))
    · rw [hνω, hdur, hflow]
    · exact hG.comp (KPZ.measurable_clamp t u)
  · have hdur : t - s + b = u - s := by dsimp [u]; ring
    filter_upwards [hκ, hνeq, hper, haper,
      flowMass η d v l hd hv hdl hlt Ω P ξ hξ s t b hltst hb y] with
      ω hκω hνω hp hpF hfm G hG
    obtain ⟨K₀, hK₀, hK₀eq⟩ := maximiserMeasurable.2.2.2 (u - s)
      (sub_pos.mpr (hltst.trans htu)) l hl hlt y
    let := hK₀
    let : IsProbabilityMeasure (maximiser (u - s) (H ω) y) := by
      rw [← hK₀eq _ hp]; infer_instance
    let : IsProbabilityMeasure (maximiser b (F ω) y) := by
      rw [← hKeq _ hpF]; infer_instance
    let f (z : Plane) := ∫⁻ Y, G Y ∂bridge t u z y
    have hf : Measurable f := by
      have h := hG.lintegral_kernel (κ := bridgeKernel t u)
      simp only [bridgeKernel_apply] at h
      exact h.comp (measurable_id.prodMk measurable_const)
    have hw : Measurable (fun X => W (ω, X)) := hW.comp measurable_prodMk_left
    let N := ENNReal.ofReal (Real.exp (smoothedHeight b (F ω) y -
      smoothedHeight (u - s) (H ω) y))
    have hmass := hfm (H ω) hp (fun _ => 1) measurable_const
    simp only [hdur, lintegral_const, measure_univ, mul_one, one_mul] at hmass
    have hMN : M ω = N := by
      rw [hMeq, lintegral_bridge_mix ν s u ω _ y hνω hw]
      exact hmass.symm
    have htest := hfm (H ω) hp f hf
    rw [hdur] at htest
    have hleft (X : Path) : W (ω, Path.clamp s t X) = W (ω, X) :=
      congrArg ENNReal.ofReal (Additivity.weight_clamp η (d := d) (v := v)
        (ξ := ξ) (A := Icc s t) Subset.rfl X ω)
    have hN0 : N ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    have hNtop : N ≠ ⊤ := ENNReal.ofReal_ne_top
    have htestMeas : Measurable (fun X => W (ω, X) * G (Path.clamp t u X)) :=
      hw.mul (hG.comp (KPZ.measurable_clamp t u))
    calc
      _ = N⁻¹ * ∫⁻ X, W (ω, X) * G (Path.clamp t u X) ∂L ω := by
        rw [hMN, ← lintegral_const_mul _ htestMeas]
        exact lintegral_congr fun X => by ac_rfl
      _ = N⁻¹ * (N * ∫⁻ z, f z ∂maximiser b (F ω) y) := by
        change N⁻¹ * (∫⁻ X, W (ω, X) * G (Path.clamp t u X) ∂(bridgeKernel s u ∘ₖ ν) ω) = _
        rw [lintegral_bridge_mix ν s u ω _ y hνω htestMeas]
        congr 1
        refine Eq.trans (lintegral_congr fun x => ?_) htest.symm
        rw [last_bridge_test hltst htu x y hw hG hleft]
        exact lintegral_congr fun X => mul_comm _ _
      _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hN0 hNtop, one_mul, hκω G hG]

private theorem map_freeEnd {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (η : Mollifier) {d v s t u : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : Measurable (Function.uncurry ξ)) (htu : t < u)
    (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν] (κ : Kernel Ω Path) [IsMarkovKernel κ]
    (hsec : ∀ᵐ ω ∂P, ∀ G : Path → ℝ≥0∞, Measurable G →
      (∫⁻ X, G (Path.clamp t u X) * (mass η d v ξ (Icc s t) s u ν ω)⁻¹ *
        ENNReal.ofReal (weight η d v ξ (Icc s t) X ω) ∂(bridgeKernel s u ∘ₖ ν) ω) =
      ∫⁻ X, G X ∂κ ω) :
    (sampledLaw η d v P ξ (Icc s t) s u ν).map
      (fun q : Ω × Path => (q.1, Path.clamp t u q.2)) = P ⊗ₘ κ := by
  let W (q : Ω × Path) := ENNReal.ofReal (weight η d v ξ (Icc s t) q.2 q.1)
  let M := mass η d v ξ (Icc s t) s u ν
  have hI : Icc s t ∩ Icc s u = Icc s t :=
    inter_eq_left.mpr (Icc_subset_Icc le_rfl htu.le)
  have hW : Measurable W := by
    have hm := measurable_weight η hd hv hl hξ (I := Icc s t)
      measurableSet_Icc (Metric.isBounded_Icc s t)
    change Measurable (ENNReal.ofReal ∘
      (fun p : Path × Ω => weight η d v ξ (Icc s t) p.1 p.2) ∘ Prod.swap)
    exact ENNReal.measurable_ofReal.comp (hm.comp (measurable_swap (α := Ω) (β := Path)))
  have hM : Measurable M := by
    have he : M = pathMass η d v ξ (Icc s t) s u ν (fun _ => 1) := by
      funext ω
      simp only [M, mass, pathMass, one_mul]
    rw [he]
    exact Measurability.measurable_pathMass η hd hv hl hξ measurableSet_Icc s u ν measurable_const
  let φ : Ω × Path → Ω × Path := Prod.map id (Path.clamp t u)
  have hφ : Measurable φ := measurable_id.prodMap (KPZ.measurable_clamp t u)
  change (sampledLaw η d v P ξ (Icc s t) s u ν).map φ = P ⊗ₘ κ
  ext A hA
  let g : Ω × Path → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator hA
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA]
  change (∫⁻ q, g q ∂(sampledLaw η d v P ξ (Icc s t) s u ν).map φ) = ∫⁻ q, g q ∂P ⊗ₘ κ
  rw [lintegral_map hg hφ, sampledLaw, hI]
  let D (q : Ω × Path) := (M q.1)⁻¹ * W q
  have hD : Measurable D := (hM.comp measurable_fst).inv.mul hW
  change (∫⁻ q, g (φ q) ∂(P ⊗ₘ (bridgeKernel s u ∘ₖ ν)).withDensity D) = ∫⁻ q, g q ∂P ⊗ₘ κ
  have hgφ : Measurable (fun q => g (φ q)) := hg.comp hφ
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hgφ, Measure.lintegral_compProd hg]
  have hi : Measurable (fun q => D q * g (φ q)) := hD.mul (hg.comp hφ)
  simp only [Pi.mul_apply]
  rw [Measure.lintegral_compProd hi]
  apply lintegral_congr_ae
  filter_upwards [hsec] with ω hω
  refine Eq.trans (lintegral_congr fun X => ?_) (hω (fun X => g (ω, X))
    (hg.comp measurable_prodMk_left))
  change (M ω)⁻¹ * W (ω, X) * g (ω, Path.clamp t u X) =
    g (ω, Path.clamp t u X) * (M ω)⁻¹ * W (ω, X)
  ac_rfl

public theorem sampledLawFreeEnd : SampledLawFreeEnd.Stmt := by
  intro η l hlt Ω _ P _ ξ hξ d v hd hv hdl s t b hst hb y H hH hper ν hν hνeq
  let := hν
  let u := t + b
  have htu : t < u := lt_add_of_pos_right _ hb
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  let F (ω : Ω) := flow η d v ξ s t (H ω) ω
  have hbasic := flowBasic η d v l hd hv hdl hlt Ω P ξ hξ s t hst
  have hF : Measurable F := by
    change Measurable ((fun p : Height × Ω => flow η d v ξ s t p.1 p.2) ∘ (fun ω => (H ω, ω)))
    exact hbasic.1.comp (hH.prodMk measurable_id)
  obtain ⟨K, hK, hKeq⟩ := maximiserMeasurable.2.2.2 b hb l hl hlt y
  let := hK
  let B : Kernel Plane Path := (bridgeKernel t u).comap (fun z : Plane => (z, y))
    (measurable_id.prodMk measurable_const)
  let κ : Kernel Ω Path := B ∘ₖ K.comap F hF
  let : IsMarkovKernel κ := inferInstance
  have haper : ∀ᵐ ω ∂P, IsPeriodic l (F ω) := by
    filter_upwards [hper, hbasic.2.2.1] with ω hω hflow
    exact (hflow (H ω) hω).1
  have hκ : ∀ᵐ ω ∂P, ∀ G : Path → ℝ≥0∞, Measurable G →
      (∫⁻ X, G X ∂κ ω) = ∫⁻ z, ∫⁻ X, G X ∂bridge t u z y ∂maximiser b (F ω) y := by
    filter_upwards [haper] with ω hp G hG
    change (∫⁻ X, G X ∂(B ∘ₖ K.comap F hF) ω) = _
    rw [Kernel.lintegral_comp _ _ _ hG, Kernel.comap_apply, hKeq _ hp]
    simp only [B, Kernel.comap_apply, bridgeKernel_apply]
  refine ⟨κ, inferInstance, ?_, ?_⟩
  · filter_upwards [hκ] with ω hω A hA
    have ht := hω (A.indicator (1 : Path → ℝ≥0∞)) (measurable_const.indicator hA)
    simp only [lintegral_indicator_one hA] at ht
    exact ht
  · have hsec := freeEnd_sections η hlt hξ hd hv hdl hst hb y hper ν hνeq κ hκ haper
    exact map_freeEnd η hd hv hl hξ.measurable_uncurry htu ν κ hsec

end KPZ.Foundations
