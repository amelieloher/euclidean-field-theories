module

public import KPZ.Defs.ValueAlong
import KPZ.Proofs.Foundations.ConditionalSplit.Bridge
import KPZ.Proofs.Foundations.Locality.Bridge
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable

/-! # The retained-noise version of the split density

The initial flow uses its noise on the prefix, and the middle bridge integral
uses the regional weight on its active interval, as in Step 2 of the proof of Proposition 10.5.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations.ConditionalSplitProof

open Measurability

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {η : Mollifier} {l : ℝ≥0∞} {d v : ℝ} {ξ : NoiseSpace l → Ω → ℝ}

private theorem ae_middle_of_pointwise {F G : (Plane × Plane) × Ω → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G)
    (h : ∀ p : Plane × Plane, ∀ᵐ ω ∂P, F (p, ω) = G (p, ω)) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂(volume : Measure Plane), ∀ᵐ x ∂(volume : Measure Plane),
      F ((x, z), ω) = G ((x, z), ω) := by
  let σ (p : (Plane × Plane) × Ω) := (p.1.swap, p.2)
  have hσ : Measurable σ := (measurable_swap.comp measurable_fst).prodMk measurable_snd
  have hE : MeasurableSet {p : (Plane × Plane) × Ω | F (p.1.swap, p.2) = G (p.1.swap, p.2)} :=
    measurableSet_eq_fun (hF.comp hσ) (hG.comp hσ)
  have hq := (Measure.ae_ae_comm (μ := (volume : Measure Plane).prod volume)
    (ν := P) hE).mp (Eventually.of_forall fun p => h p.swap)
  exact hq.mono fun ω hω => Measure.ae_ae_of_ae_prod hω

private theorem regional_weight (hξ : IsRegularWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    {a r : ℝ} (har : a < r) {I : Set ℝ} (hI : MeasurableSet I) (hsub : I ⊆ Icc a r)
    {J : Set ℝ} (hIJ : I ⊆ J) (m : MeasurableSpace Ω)
    (hm : noiseSigma ξ (J ×ˢ univ) ≤ m) :
    ∃ G : Path × Ω → ℝ≥0∞,
      Measurable[(inferInstance : MeasurableSpace Path).prod m] G ∧
      Measurable[(inferInstance : MeasurableSpace Path).prod mΩ] G ∧
      ∀ X : Path, ∀ᵐ ω ∂P, G (X, ω) = ENNReal.ofReal (weight η d v ξ I X ω) := by
  let : MeasurableSpace Ω := mΩ
  obtain ⟨G, hG, he, _⟩ := bridgeWeightLocality η d v l hd hv hdl Ω P ξ hξ I hI a r har
    (fun _ => univ) (fun _ => isClosed_univ)
  have hcut : I ∩ Icc a r = I := inter_eq_left.mpr hsub
  have hRG : {p : ℝ × Plane | p.1 ∈ I ∩ Icc a r ∧
      ∃ b ∈ (univ : Set Plane), torusNorm l (p.2 - b) ≤ d / 8} ⊆ I ×ˢ univ :=
    fun p hp => ⟨hp.1.1, mem_univ _⟩
  have hgm : Measurable[(inferInstance : MeasurableSpace Path).prod m] G :=
    hG.mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono
      ((Regional.noiseSigma_mono hRG).trans
        ((Regional.noiseSigma_mono (Set.prod_mono hIJ Subset.rfl)).trans hm)))) le_rfl
  have hga : Measurable G :=
    hG.mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono
      (Regional.noiseSigma_le hξ.toIsWhiteNoise))) le_rfl
  have he' (X : Path) : ∀ᵐ ω ∂P, G (X, ω) = ENNReal.ofReal (weight η d v ξ I X ω) := by
    have h := he X
    simp only [hcut, mem_univ, implies_true, ofPred_true, indicator_univ] at h
    exact h
  exact ⟨G, hgm, hga, he'⟩

private theorem lintegral_eq_transition (hξ : IsRegularWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    {a r : ℝ} {I : Set ℝ} (hI : MeasurableSet I) (hsub : I ⊆ Icc a r)
    {G : Path × Ω → ℝ≥0∞} (hG : Measurable G)
    (he : ∀ X : Path, ∀ᵐ ω ∂P, G (X, ω) = ENNReal.ofReal (weight η d v ξ I X ω))
    (p : Plane × Plane) : ∀ᵐ ω ∂P,
      ENNReal.ofReal (heatKernel (r - a) (p.2 - p.1)) *
        (∫⁻ X, G (X, ω) ∂bridge a r p.1 p.2) =
        transitionKernel η d v ξ I a r p.1 p.2 ω := by
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hw : Measurable (fun q : Path × Ω => ENNReal.ofReal (weight η d v ξ I q.1 q.2)) :=
    (measurable_weight η hd hv hl hξ.measurable_uncurry hI
      ((Metric.isBounded_Icc a r).subset hsub)).ennreal_ofReal
  have h := (Measure.ae_ae_comm (μ := bridge a r p.1 p.2) (ν := P)
    (p := fun X ω => G (X, ω) = ENNReal.ofReal (weight η d v ξ I X ω))
    (measurableSet_eq_fun hG hw)).mp (Eventually.of_forall he)
  filter_upwards [h] with ω hω
  rw [transitionKernel, inter_eq_left.mpr hsub, lintegral_congr_ae hω]

private theorem regional_transition (hξ : IsRegularWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    {a r : ℝ} (har : a < r) {I : Set ℝ} (hI : MeasurableSet I) (hsub : I ⊆ Icc a r)
    {J : Set ℝ} (hIJ : I ⊆ J) (m : MeasurableSpace Ω)
    (hm : noiseSigma ξ (J ×ˢ univ) ≤ m) :
    ∃ K : (Plane × Plane) × Ω → ℝ≥0∞,
      Measurable[(inferInstance : MeasurableSpace (Plane × Plane)).prod m] K ∧
      ∀ᵐ ω ∂P, ∀ᵐ z ∂(volume : Measure Plane), ∀ᵐ x ∂(volume : Measure Plane),
        K ((x, z), ω) = transitionKernel η d v ξ I a r x z ω := by
  let : MeasurableSpace Ω := mΩ
  obtain ⟨G, hgm, hga, he⟩ := regional_weight (η := η) hξ hd hv hdl har hI hsub hIJ m hm
  let K (q : (Plane × Plane) × Ω) :=
    ENNReal.ofReal (heatKernel (r - a) (q.1.2 - q.1.1)) *
      ∫⁻ X, G (X, q.2) ∂bridge a r q.1.1 q.1.2
  have hKm : ∀ m' : MeasurableSpace Ω,
      Measurable[(inferInstance : MeasurableSpace Path).prod m'] G →
      Measurable[(inferInstance : MeasurableSpace (Plane × Plane)).prod m'] K := by
    intro m' hg
    let : MeasurableSpace Ω := m'
    refine (ENNReal.measurable_ofReal.comp (by unfold heatKernel; fun_prop)).mul ?_
    exact measurable_lintegral_bridge a r (hg.comp (measurable_snd.prodMk measurable_fst.snd))
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  let R (q : (Plane × Plane) × Ω) := transitionKernel η d v ξ I a r q.1.1 q.1.2 q.2
  have hRaw : Measurable R := measurable_transition (η := η) hd hv hl hξ.measurable_uncurry a r hI
  have hpt (p : Plane × Plane) : ∀ᵐ ω ∂P, K (p, ω) = R (p, ω) :=
    lintegral_eq_transition hξ hd hv hdl hI hsub hga he p
  exact ⟨K, hKm m hgm, ae_middle_of_pointwise (F := K) (G := R) (hKm mΩ hga) hRaw hpt⟩

private theorem regional_flow (hξ : IsRegularWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {s t : ℝ} (hst : s ≤ t) (m : MeasurableSpace Ω)
    (hm : noiseSigma ξ (Icc s t ×ˢ univ) ≤ m)
    (H : Ω → Height) (hH : Measurable[m] H) (hper : ∀ᵐ ω ∂P, IsPeriodic l (H ω)) :
    ∃ F : Ω → Height, Measurable[m] F ∧
      ∀ᵐ ω ∂P, F ω = flow η d v ξ s t (H ω) ω := by
  let : MeasurableSpace Ω := mΩ
  obtain ⟨Ψ, hΨ, heΨ⟩ := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ s t hst).2.1
  let F (ω : Ω) := Ψ ((t, H ω), ω)
  have hFm : Measurable[m] F :=
    (hΨ.mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono hm)) le_rfl).comp
      ((measurable_const.prodMk hH).prodMk measurable_id)
  refine ⟨F, hFm, ?_⟩
  filter_upwards [hper, heΨ t ⟨hst, le_rfl⟩] with ω hp he
  exact (he (H ω) hp).symm

public theorem measurable_split_density {F : Ω → Height} {K : (Plane × Plane) × Ω → ℝ≥0∞}
    (hF : Measurable F) (hK : Measurable K) :
    Measurable (fun q : (Ω × Plane) × Plane =>
      ENNReal.ofReal (Real.exp (smoothedHeight 1 (F q.1.1) q.2)) * K ((q.2, q.1.2), q.1.1)) := by
  let A (q : (Ω × Plane) × Plane) : (ℝ × Height) × Plane := ((1, F q.1.1), q.2)
  let B (q : (Ω × Plane) × Plane) := ((q.2, q.1.2), q.1.1)
  have hA : Measurable A :=
    (measurable_const.prodMk (hF.comp measurable_fst.fst)).prodMk measurable_snd
  have hB : Measurable B := (measurable_snd.prodMk measurable_fst.snd).prodMk measurable_fst.fst
  let φ (p : (ℝ × Height) × Plane) := ENNReal.ofReal (Real.exp (smoothedHeight p.1.1 p.1.2 p.2))
  have hφ : Measurable φ := maximiserMeasurable.1.exp.ennreal_ofReal
  change Measurable ((φ ∘ A) * (K ∘ B))
  exact (hφ.comp hA).mul (hK.comp hB)

omit [IsProbabilityMeasure P] in
private theorem ae_fiber_of_nested {ρ ρ' : (Ω × Plane) × Plane → ℝ≥0∞}
    (hρ : Measurable ρ) (hρ' : Measurable ρ')
    (h : ∀ᵐ ω ∂P, ∀ᵐ z ∂(volume : Measure Plane), ∀ᵐ x ∂(volume : Measure Plane),
      ρ ((ω, z), x) = ρ' ((ω, z), x)) :
    ∀ᵐ q ∂P.prod (volume : Measure Plane), ∀ᵐ x ∂(volume : Measure Plane), ρ (q, x) = ρ' (q, x) := by
  have hE := measurableSet_eq_fun hρ hρ'
  have hQ : MeasurableSet {q : Ω × Plane | ∀ᵐ x ∂(volume : Measure Plane), ρ (q, x) = ρ' (q, x)} := by
    simp_rw [ae_iff]
    exact (measurable_measure_prodMk_left (ν := (volume : Measure Plane)) hE.compl)
      (measurableSet_singleton 0)
  exact (Measure.ae_prod_iff_ae_ae hQ).2 h

public theorem regional_split_density (hξ : IsRegularWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {s a r : ℝ} (hs : s < a - 1) (ha : a + 2 ≤ r)
    {J : Set ℝ} (h₁ : Icc s (a - 1) ⊆ J) (h₂ : Icc (a + 1) (r - 1) ⊆ J)
    (H : Ω → Height) (hH : Measurable H) (hper : ∀ᵐ ω ∂P, IsPeriodic l (H ω)) :
    let m := MeasurableSpace.comap H inferInstance ⊔ noiseSigma ξ (J ×ˢ univ)
    ∃ ρret : (Ω × Plane) → Plane → ℝ≥0∞,
      Measurable[((m.prod inferInstance).prod inferInstance)] (Function.uncurry ρret) ∧
      ∀ᵐ q ∂(@Measure.prod Ω Plane mΩ inferInstance P volume), ∀ᵐ x ∂(volume : Measure Plane),
        ρret q x = ENNReal.ofReal
          (Real.exp (smoothedHeight 1 (flow η d v ξ s (a - 1) (H q.1) q.1) x)) *
          transitionKernel η d v ξ (Icc (a + 1) (r - 1)) a r x q.2 q.1 := by
  intro m
  let : MeasurableSpace Ω := mΩ
  have hm : noiseSigma ξ (J ×ˢ univ) ≤ m := le_sup_right
  have hm₁ : noiseSigma ξ (Icc s (a - 1) ×ˢ univ) ≤ m :=
    (Regional.noiseSigma_mono (Set.prod_mono h₁ Subset.rfl)).trans hm
  have hHm : Measurable[m] H := measurable_iff_comap_le.2 le_sup_left
  obtain ⟨K, hK, heK⟩ := regional_transition (η := η) hξ hd hv hdl (show a < r by linarith)
    measurableSet_Icc (Icc_subset_Icc (by linarith) (by linarith)) h₂ m hm
  obtain ⟨F, hFm, heF⟩ := regional_flow (η := η) hξ hd hv hdl hlt hs.le m hm₁ H hHm hper
  let ρret (q : Ω × Plane) (x : Plane) :=
    ENNReal.ofReal (Real.exp (smoothedHeight 1 (F q.1) x)) * K ((x, q.2), q.1)
  have hρret : Measurable[((m.prod inferInstance).prod inferInstance)]
      (Function.uncurry ρret) := by
    let : MeasurableSpace Ω := m
    exact measurable_split_density hFm hK
  have hma : m ≤ mΩ := sup_le (measurable_iff_comap_le.mp hH)
    (Regional.noiseSigma_le hξ.toIsWhiteNoise)
  have hρa : Measurable (Function.uncurry ρret) :=
    hρret.mono (sup_le_sup (MeasurableSpace.comap_mono
      (sup_le_sup (MeasurableSpace.comap_mono hma) le_rfl)) le_rfl) le_rfl
  let U (p : Height × Ω) := flow η d v ξ s (a - 1) p.1 p.2
  let e (ω : Ω) := (H ω, ω)
  let F₀ := U ∘ e
  let K₀ (q : (Plane × Plane) × Ω) := transitionKernel η d v ξ (Icc (a + 1) (r - 1)) a r
    q.1.1 q.1.2 q.2
  let ρ₀ (q : (Ω × Plane) × Plane) :=
    ENNReal.ofReal (Real.exp (smoothedHeight 1 (F₀ q.1.1) q.2)) * K₀ ((q.2, q.1.2), q.1.1)
  have hflow : Measurable U := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ s (a - 1) hs.le).1
  have he : Measurable e := hH.prodMk measurable_id
  have hF : Measurable F₀ := hflow.comp he
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hmid : Measurable K₀ := measurable_transition (η := η) hd hv hl hξ.measurable_uncurry a r
    (I := Icc (a + 1) (r - 1)) measurableSet_Icc
  have hraw : Measurable ρ₀ := measurable_split_density (F := F₀) (K := K₀) hF hmid
  refine ⟨ρret, hρret, ae_fiber_of_nested (ρ := Function.uncurry ρret) (ρ' := ρ₀) hρa hraw ?_⟩
  filter_upwards [heK, heF] with ω hω hFω
  filter_upwards [hω] with z hz
  filter_upwards [hz] with x hx
  change ENNReal.ofReal (Real.exp (smoothedHeight 1 (F ω) x)) * K ((x, z), ω) =
    ENNReal.ofReal (Real.exp (smoothedHeight 1 (F₀ ω) x)) * K₀ ((x, z), ω)
  have hFω' : F ω = F₀ ω := hFω
  have hx' : K ((x, z), ω) = K₀ ((x, z), ω) := hx
  rw [hFω', hx']

end KPZ.Foundations.ConditionalSplitProof
