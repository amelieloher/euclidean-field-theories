module

public import KPZ.Statements.Foundations.StationaryRemoval
import KPZ.Proofs.Foundations.Locality.Bridge
import KPZ.Proofs.Foundations.Probability.IndepJoin
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Measurability.Mean
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import Mathlib.MeasureTheory.Integral.Prod
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-!
# Laws and finiteness of stationary-start masses

The start and the future noise have a product law. The local versions of
the weights let us use that product law for random end points. When the start
is independent of the entire noise, the annealed mass is at most one.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations.StationaryRemovalProof

public theorem indep_join_left {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B C : MeasurableSpace Ω}
    (hA : A ≤ mΩ) (hB : B ≤ mΩ) (hC : C ≤ mΩ)
    (hBC : Indep B C P) (hABC : Indep A (B ⊔ C) P) : Indep (A ⊔ B) C P := by
  let _ : MeasurableSpace Ω := mΩ
  have hall := indepJoin Ω P B C A hB hC hA hBC hABC
  have hh := indep_iSup_of_disjoint
    (show ∀ i : Fin 3, (![B, C, A] : Fin 3 → MeasurableSpace Ω) i ≤ mΩ by
      intro i
      fin_cases i
      exacts [hB, hC, hA])
    hall (S := {0, 2}) (T := {1}) (by simp)
  have he : Indep (B ⊔ A) C P := by
    simpa only [iSup_insert, iSup_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one] using hh
  rwa [sup_comm] at he

public theorem indep_pullback {Ω Ω' : Type} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {f : Ω' → Ω} (hf : MeasurePreserving f Q P)
    {A B : MeasurableSpace Ω} (h : Indep A B P) (hA : A ≤ mΩ)
    (hB : B ≤ mΩ) : Indep (A.comap f) (B.comap f) Q := by
  let _ : MeasurableSpace Ω := mΩ
  rw [Indep_iff] at h ⊢
  rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
  have hpre {U : Set Ω} (hU : MeasurableSet[mΩ] U) : Q (f ⁻¹' U) = P U :=
    hf.measure_preimage hU.nullMeasurableSet
  rw [← preimage_inter, hpre ((hA _ hs).inter (hB _ ht)), hpre (hA _ hs), hpre (hB _ ht)]
  exact h s t hs ht

public theorem noiseSigma_pullback {l : ℝ≥0∞} {Ω Ω' : Type}
    (ξ : NoiseSpace l → Ω → ℝ) (f : Ω' → Ω) (S : Set (ℝ × Plane)) :
    noiseSigma (fun g ω => ξ g (f ω)) S = (noiseSigma ξ S).comap f := by
  simp only [noiseSigma, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Function.comp_def]

public theorem maximiser_center {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {u : ℝ} (hu : 0 < u) {h : Height} (hh : IsPeriodic l h) (y : Plane) :
    maximiser u (center l h) y = maximiser u h y := by
  obtain ⟨C, hC⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h) hh
  have hp := HeightHeat.average_pos hu h.continuous.measurable
    (fun z => (le_abs_self (h z)).trans (hC z)) y
  have hcenter (z : Plane) : center l h z = h z + (-cellMean l h) := sub_eq_add_neg _ _
  have he : smoothedHeight u (center l h) y = smoothedHeight u h y + (-cellMean l h) := by
    simp only [smoothedHeight, hcenter, Real.exp_add, ← mul_assoc, integral_mul_const,
      Real.log_mul hp.ne' (Real.exp_ne_zero _), Real.log_exp]
  unfold maximiser
  congr 1
  funext z
  rw [hcenter, he, add_sub_add_right_eq_sub]

public theorem pathMass_congr_kernel {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
    {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace l → Ω → ℝ} {J : Set ℝ} {s t : ℝ}
    {ν κ : Kernel Ω (Plane × Plane)} {G : Path → ℝ≥0∞} {ω : Ω} (h : ν ω = κ ω) :
    pathMass η d v ξ J s t ν G ω = pathMass η d v ξ J s t κ G ω := by
  unfold pathMass
  rw [h]

private theorem future_mass_version {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {d v u : ℝ} {l : ℝ≥0∞}
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hu : 0 < u)
    {J : Set ℝ} (hJ : MeasurableSet J) {G : Path → ℝ≥0∞} (hG : Measurable G)
    (κ : Kernel Height (Plane × Plane)) [IsMarkovKernel κ] :
    ∃ F : Height × Ω → ℝ≥0∞,
      Measurable[(inferInstance : MeasurableSpace Height).prod (noiseSigma ξ (Ici 0 ×ˢ univ))] F ∧
      ∀ H : Ω → Height, ∀ hH : Measurable H,
        (fun ω => F (H ω, ω)) =ᵐ[P] pathMass η d v ξ J 0 u (κ.comap H hH) G := by
  obtain ⟨W, hW, _, he⟩ := bridgeWeightLocality η d v l hd hv hdl Ω P ξ hξ J hJ 0 u hu
    (fun _ => univ) (fun _ => isClosed_univ)
  have hWM : Measurable[(inferInstance : MeasurableSpace Path).prod (noiseSigma ξ (Ici 0 ×ˢ univ))] W :=
    hW.mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (Regional.noiseSigma_mono
      fun p hp => ⟨hp.1.2.1, mem_univ _⟩))) le_rfl
  let τ := bridgeKernel 0 u ∘ₖ κ
  let F (q : Height × Ω) := ∫⁻ X, G X * W (X, q.2) ∂τ q.1
  have hF : Measurable[(inferInstance : MeasurableSpace Height).prod (noiseSigma ξ (Ici 0 ×ˢ univ))] F := by
    let : MeasurableSpace Ω := noiseSigma ξ (Ici 0 ×ˢ univ)
    let θ : Kernel (Height × Ω) Path := τ.comap Prod.fst measurable_fst
    have hm : Measurable (fun (p : (Height × Ω) × Path) => G p.2 * W (p.2, p.1.2)) :=
      (hG.comp measurable_snd).mul (hWM.comp (measurable_snd.prodMk measurable_fst.snd))
    simpa only [F, θ, Kernel.comap_apply] using hm.lintegral_kernel_prod_right' (κ := θ)
  refine ⟨F, hF, fun H hH => ?_⟩
  filter_upwards [he (κ.comap H hH) inferInstance] with ω hω
  have hw : Measurable (fun X => G X * W (X, ω)) := by
    let : MeasurableSpace Ω := noiseSigma ξ (Ici 0 ×ˢ univ)
    exact hG.mul (hWM.comp measurable_prodMk_right)
  unfold F τ pathMass
  rw [Kernel.lintegral_comp _ _ _ hw]
  simp only [Kernel.comap_apply, Measurability.bridgeKernel_apply] at hω ⊢
  apply lintegral_congr_ae
  filter_upwards [hω] with z hz
  apply lintegral_congr_ae
  filter_upwards [hz] with X hX
  exact congrArg (G X * ·) (by simpa only [mem_univ, implies_true, ofPred_true, indicator_univ] using hX)

public theorem future_mass_pair_law {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {d v u : ℝ} {l : ℝ≥0∞}
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hu : 0 < u)
    {J K : Set ℝ} (hJ : MeasurableSet J) (hK : MeasurableSet K)
    {G : Path → ℝ≥0∞} (hG : Measurable G)
    (κ : Kernel Height (Plane × Plane)) [IsMarkovKernel κ]
    {H H' : Ω → Height} (hH : Measurable H) (hH' : Measurable H')
    (hHH' : P.map H = P.map H')
    (hi : Indep (MeasurableSpace.comap H inferInstance) (noiseSigma ξ (Ici 0 ×ˢ univ)) P)
    (hi' : Indep (MeasurableSpace.comap H' inferInstance) (noiseSigma ξ (Ici 0 ×ˢ univ)) P) :
    P.map (fun ω => (pathMass η d v ξ J 0 u (κ.comap H hH) G ω,
      pathMass η d v ξ K 0 u (κ.comap H hH) G ω)) =
    P.map (fun ω => (pathMass η d v ξ J 0 u (κ.comap H' hH') G ω,
      pathMass η d v ξ K 0 u (κ.comap H' hH') G ω)) := by
  obtain ⟨F, hF, he⟩ := future_mass_version (η := η) hξ hd hv hdl hu hJ hG κ
  obtain ⟨L, hL, he'⟩ := future_mass_version (η := η) hξ hd hv hdl hu hK hG κ
  let Y : Ω → Ω := id
  have hY : Measurable[mΩ, noiseSigma ξ (Ici 0 ×ˢ univ)] Y :=
    measurable_id'' (Regional.noiseSigma_le hξ.toIsWhiteNoise)
  let Ψ (q : Height × Ω) := (F q, L q)
  have hΨ : Measurable[(inferInstance : MeasurableSpace Height).prod
      (noiseSigma ξ (Ici 0 ×ˢ univ))] Ψ := hF.prodMk hL
  let Q := @Measure.map Ω Ω mΩ (noiseSigma ξ (Ici 0 ×ˢ univ)) Y P
  have hmap (U : Ω → Height) (hU : Measurable U)
      (h : Indep (MeasurableSpace.comap U inferInstance) (noiseSigma ξ (Ici 0 ×ˢ univ)) P) :
      P.map (fun ω => (pathMass η d v ξ J 0 u (κ.comap U hU) G ω,
        pathMass η d v ξ K 0 u (κ.comap U hU) G ω)) =
        @Measure.map (Height × Ω) (ℝ≥0∞ × ℝ≥0∞)
          ((inferInstance : MeasurableSpace Height).prod (noiseSigma ξ (Ici 0 ×ˢ univ)))
          inferInstance Ψ (@Measure.prod Height Ω inferInstance (noiseSigma ξ (Ici 0 ×ˢ univ)) (P.map U) Q) := by
    have hh : @IndepFun Ω Height Ω mΩ inferInstance (noiseSigma ξ (Ici 0 ×ˢ univ)) U Y P := by
      rwa [@IndepFun_iff_Indep Ω Height Ω mΩ inferInstance (noiseSigma ξ (Ici 0 ×ˢ univ)) U Y P,
        MeasurableSpace.comap_id]
    have hy := @Measurable.aemeasurable Ω Ω mΩ (noiseSigma ξ (Ici 0 ×ˢ univ)) Y P hY
    have hp := hh.map_prod_eq_prod_map_map hU.aemeasurable hy
    change _ = @Measure.prod Height Ω inferInstance (noiseSigma ξ (Ici 0 ×ˢ univ)) (P.map U) Q at hp
    rw [← hp, Measure.map_map hΨ (hU.prodMk hY)]
    exact Measure.map_congr ((he U hU).symm.prodMk ((he' U hU).symm))
  rw [hmap H hH hi, hmap H' hH' hi', hHH']

public theorem mass_positive_finite_product {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (μ : Measure Height) [IsProbabilityMeasure μ]
    (κ : Kernel Height (Plane × Plane)) [IsMarkovKernel κ]
    {J : Set ℝ} (hJ : MeasurableSet J) (s t : ℝ) {G : Path → ℝ≥0∞} (hG : Measurable G)
    (hGp : ∀ X, 0 < G X) (hG₁ : ∀ X, G X ≤ 1) :
    ∀ᵐ q ∂(μ.prod P),
      pathMass η d v (fun g p => ξ g p.2) J s t (κ.comap Prod.fst measurable_fst) G q ≠ 0 ∧
      pathMass η d v (fun g p => ξ g p.2) J s t (κ.comap Prod.fst measurable_fst) G q ≠ ⊤ := by
  let F (p : Height × Ω) := pathMass η d v (fun g q => ξ g q.2) J s t
    (κ.comap Prod.fst measurable_fst) G p
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hζ := StationaryProof.product_noise hξ μ
  have hF : Measurable F := Measurability.measurable_pathMass η hd hv hl hζ.measurable_uncurry hJ s t _ hG
  have hfin : ∫⁻ p, F p ∂(μ.prod P) ≠ ⊤ := by
    rw [lintegral_prod _ hF.aemeasurable]
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    calc
      _ ≤ ∫⁻ _ : Height, (1 : ℝ≥0∞) ∂μ := by
        apply lintegral_mono
        intro h
        have hsection (ω : Ω) : F (h, ω) = pathMass η d v ξ J s t (Kernel.const Ω (κ h)) G ω := by
          simp only [F, pathMass, Kernel.comap_apply, Kernel.const_apply, weight]
        simp_rw [hsection]
        rw [Measurability.lintegral_pathMass_const η hd hv hdl hξ.toIsWhiteNoise hJ s t (κ h) hG]
        calc
          _ ≤ ∫⁻ z, ∫⁻ _, (1 : ℝ≥0∞) ∂bridge s t z.1 z.2 ∂κ h := by
            exact lintegral_mono fun _ => lintegral_mono hG₁
          _ = 1 := by
            simp only [lintegral_const, MeasureTheory.measure_univ, mul_one]
      _ = 1 := by simp
  filter_upwards [ae_lt_top hF hfin] with q hq
  refine ⟨?_, hq.ne⟩
  have hp : ∀ X, 0 < G X * ENNReal.ofReal
      (weight η d v (fun g (p : Height × Ω) => ξ g p.2) (J ∩ Icc s t) X q) :=
    fun X => ENNReal.mul_pos (hGp X).ne' (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hm := Measurability.measurable_factor η hd hv hl hζ.measurable_uncurry hJ s t hG
  have hm' (ω : Height × Ω) : Measurable (fun X => G X * ENNReal.ofReal
      (weight η d v (fun g (p : Height × Ω) => ξ g p.2) (J ∩ Icc s t) X ω)) :=
    hm.comp measurable_prodMk_right
  rw [Measurability.pathMass_eq_lintegral_comp η _ J s t _ hm' q, ne_eq,
    lintegral_eq_zero_iff (hm' q)]
  intro hz
  have hfalse := hz.mono fun X hX => (hp X).ne' hX
  exact (Filter.Eventually.exists hfalse).elim fun _ hx => hx

end KPZ.Foundations.StationaryRemovalProof
