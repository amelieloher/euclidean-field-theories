module

public import KPZ.Proofs.Sec09a.LocalTest.MatchPartition
public import KPZ.Proofs.Sec09a.LocalTest.RetainedKernel
public import KPZ.Statements.Sec08.Removal
import KPZ.Proofs.Foundations.Measurability.Bridge

/-!
# The matching event under the retained sampled law

The sampled event is the retained kernel's mass of the union of matching pairs
after disintegration. A single removal gives the square-probability comparison
used in Step 5 of the proof of Lemma 9.10.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.LocalTest

/-- The matching event viewed on the joint environment and path space. -/
@[expose] public def matchEvent {Ω : Type*} (K : Ω → Finset TestIndex) (t : ℝ) :
    Set (Ω × Path) :=
  {p | cutEnds (t + 1 / 4) (t + 3 / 4) p.2 ∈ matchingEnds (K p.1)}

public theorem measurableSet_matchEvent {Ω : Type*} {H : MeasurableSpace Ω}
    {K : Ω → Finset TestIndex} (hK : ∀ F, MeasurableSet[H] {ω | K ω = F}) (t : ℝ) :
    MeasurableSet[H.prod inferInstance] (matchEvent K t) := by
  let : MeasurableSpace Ω := H
  have he : matchEvent K t = ⋃ F : Finset TestIndex,
      {ω | K ω = F} ×ˢ (cutEnds (t + 1 / 4) (t + 3 / 4) ⁻¹' matchingEnds F) := by
    ext p
    constructor
    · exact fun hp => mem_iUnion.2 ⟨K p.1, rfl, hp⟩
    · intro hp
      obtain ⟨F, hF, hx⟩ := mem_iUnion.1 hp
      change K p.1 = F at hF
      change cutEnds (t + 1 / 4) (t + 3 / 4) p.2 ∈ matchingEnds (K p.1)
      rw [hF]
      exact hx
  rw [he]
  exact MeasurableSet.iUnion fun F => (hK F).prod
    (measurable_cutEnds _ _ (measurableSet_matchingEnds F))

public theorem matchEvent_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    {K L : Ω → Finset TestIndex} (hKL : K =ᵐ[P] L) (t : ℝ) (ν : Kernel Ω Path)
    [IsMarkovKernel ν] : matchEvent K t =ᵐ[P ⊗ₘ ν] matchEvent L t := by
  let f : Ω × Path → Ω := Prod.fst
  have hf : MeasurePreserving f (P ⊗ₘ ν) P := ⟨measurable_fst, Measure.fst_compProd P ν⟩
  filter_upwards [hf.quasiMeasurePreserving.ae_eq_comp hKL] with p hp
  change K p.1 = L p.1 at hp
  change (_ ∈ matchingEnds (K p.1)) = (_ ∈ matchingEnds (L p.1))
  rw [hp]

/-- An endpoint event measured by the retained law. -/
public theorem retained_match_probability {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : MeasurableSpace Ω} (hH : H ≤ mΩ)
    (κ : Kernel[H] Ω (Plane × Plane)) [IsMarkovKernel κ]
    (ν : @Kernel Ω Path mΩ _) [IsMarkovKernel ν] (t : ℝ)
    (hν : ∀ᵐ ω ∂P, (ν ω).map (cutEnds (t + 1 / 4) (t + 3 / 4)) = κ ω)
    (K : Ω → Finset TestIndex) (hK : ∀ F, MeasurableSet[H] {ω | K ω = F}) :
    (P ⊗ₘ ν) (matchEvent K t) = ∫⁻ ω, κ ω (matchingEnds (K ω)) ∂P := by
  let : MeasurableSpace Ω := mΩ
  have hM : MeasurableSet (matchEvent K t) := measurableSet_matchEvent (fun F => hH _ (hK F)) t
  rw [Measure.compProd_apply hM]
  apply lintegral_congr_ae
  filter_upwards [hν] with ω hω
  rw [← hω, Measure.map_apply (measurable_cutEnds _ _) (measurableSet_matchingEnds _)]
  rfl

public theorem measurable_matchWeight {Ω : Type*} {H : MeasurableSpace Ω}
    (κ : Kernel[H] Ω (Plane × Plane)) (K : Ω → Finset TestIndex)
    (hK : ∀ F, MeasurableSet[H] {ω | K ω = F}) :
    Measurable[H] (fun ω => κ ω (matchingEnds (K ω))) := by
  let : MeasurableSpace Ω := H
  intro s hs
  have he : (fun ω => κ ω (matchingEnds (K ω))) ⁻¹' s =
      ⋃ F : Finset TestIndex, {ω | K ω = F} ∩ (fun ω => κ ω (matchingEnds F)) ⁻¹' s := by
    ext ω
    constructor
    · exact fun h => mem_iUnion.2 ⟨K ω, rfl, h⟩
    · intro h
      obtain ⟨F, hF, hω⟩ := mem_iUnion.1 h
      change K ω = F at hF
      change κ ω (matchingEnds (K ω)) ∈ s
      rw [hF]
      exact hω
  rw [he]
  exact MeasurableSet.iUnion fun F =>
    (hK F).inter (κ.measurable_coe (measurableSet_matchingEnds F) hs)

private theorem middleHalf_unit (t : ℝ) : middleHalf t (t + 1) = Icc (t + 1 / 4) (t + 3 / 4) := by
  unfold middleHalf
  congr 1 <;> ring

private theorem iUnion_fin_one (R : Fin 1 → Set ℝ) : (⋃ i, R i) = R 0 := by
  ext x
  rw [mem_iUnion]
  exact ⟨fun ⟨i, hi⟩ => Subsingleton.elim i (0 : Fin 1) ▸ hi, fun hx => ⟨0, hx⟩⟩

private theorem one_removal_mass_data {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ} (η : Mollifier) (d v : ℝ)
    (I : Set ℝ) (s b t : ℝ) (ν : Kernel Ω (Plane × Plane))
    (hZ : ∀ᵐ ω ∂P, mass η d v ξ I s b ν ω ≠ 0 ∧ mass η d v ξ I s b ν ω ≠ ⊤)
    (hN : ∀ᵐ ω ∂P, mass η d v ξ (I \ Icc (t + 1 / 4) (t + 3 / 4)) s b ν ω ≠ 0 ∧
      mass η d v ξ (I \ Icc (t + 1 / 4) (t + 3 / 4)) s b ν ω ≠ ⊤) :
    ∀ m : ℕ, m ≤ 1 → ∀ᵐ ω ∂P,
      mass η d v ξ (I \ ⋃ (i : Fin 1) (_ : i.val < m), middleHalf t (t + 1)) s b ν ω ≠ 0 ∧
      mass η d v ξ (I \ ⋃ (i : Fin 1) (_ : i.val < m), middleHalf t (t + 1)) s b ν ω ≠ ⊤ := by
  intro m hm
  have h : m = 0 ∨ m = 1 := by omega
  rcases h with rfl | rfl
  · simpa only [Nat.not_lt_zero, iUnion_false, iUnion_empty, sdiff_empty] using hZ
  · have he : (⋃ (i : Fin 1) (_ : i.val < 1), middleHalf t (t + 1)) =
        Icc (t + 1 / 4) (t + 3 / 4) := by
      simp only [Fin.is_lt, iUnion_true, iUnion_fin_one, middleHalf_unit]
    rw [he]
    exact hN

/-- The original matching probability squared is bounded by the retained one
times a uniform constant, using one application of the event comparison. -/
public theorem match_probability_comparison (hEvents : Removal.partEvents.Stmt)
    (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) :
    ∃ B : ℝ, 0 < B ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞} {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ : NoiseSpace l → Ω → ℝ}, IsRegularWhiteNoise l ξ P → ∀ {d v : ℝ},
      Window Cw d v → 8 ≤ l → ENNReal.ofReal d ≤ l →
      ∀ (t : ℝ) (I : Set ℝ) (s b : ℝ) (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν],
      s < b → s ≤ t → t + 1 ≤ b → MeasurableSet I → Bornology.IsBounded I →
      Indep (endpointSigma ν ⊔ noiseSigma ξ (timeSlab t (t + 1))ᶜ)
        (noiseSigma ξ (timeSlab t (t + 1))) P →
      (∀ᵐ ω ∂P, mass η d v ξ I s b ν ω ≠ 0 ∧ mass η d v ξ I s b ν ω ≠ ⊤) →
      (∀ᵐ ω ∂P, mass η d v ξ (I \ Icc (t + 1 / 4) (t + 3 / 4)) s b ν ω ≠ 0 ∧
        mass η d v ξ (I \ Icc (t + 1 / 4) (t + 3 / 4)) s b ν ω ≠ ⊤) →
      ∀ A A' : Set (Ω × Path), MeasurableSet[(endpointSigma ν ⊔
        noiseSigma ξ (timeSlab (t + 1 / 4) (t + 3 / 4))ᶜ).prod inferInstance] A' →
      A =ᵐ[P ⊗ₘ (bridgeKernel s b ∘ₖ ν)] A' →
      sampledLaw η d v P ξ (I \ Icc (t + 1 / 4) (t + 3 / 4)) s b ν A' < ⊤ →
      (sampledLaw η d v P ξ I s b ν).real A ^ 2 ≤
        B * (sampledLaw η d v P ξ (I \ Icc (t + 1 / 4) (t + 3 / 4)) s b ν).real A' := by
  obtain ⟨C, hC, hE⟩ := hEvents η Cw hCw 1
  refine ⟨C ^ 2, by positivity, ?_⟩
  intro Ω mΩ l P _ ξ hξ d v hw hl hdl t I s b ν _ hsb hst htb hI hIb hind hZ hN A A' hA hAA hfin
  let J := I \ Icc (t + 1 / 4) (t + 3 / 4)
  have he : (⋃ _ : Fin 1, middleHalf t (t + 1)) = Icc (t + 1 / 4) (t + 3 / 4) := by
    rw [iUnion_fin_one, middleHalf_unit]
  have hA₁ : MeasurableSet[(MeasurableSpace.comap (fun ω => ν ω) inferInstance ⊔
      noiseSigma ξ ((⋃ _ : Fin 1, middleHalf t (t + 1))ᶜ ×ˢ univ)).prod inferInstance] A' := by
    rw [he, ← timeSlab_compl]
    exact hA
  have himp : ∀ _ : Fin 1, Indep (MeasurableSpace.comap (fun ω => ν ω) inferInstance ⊔
      noiseSigma ξ ((Icc t (t + 1))ᶜ ×ˢ univ)) (noiseSigma ξ (Icc t (t + 1) ×ˢ univ)) P := by
    intro _
    change Indep (endpointSigma ν ⊔ noiseSigma ξ ((Icc t (t + 1))ᶜ ×ˢ univ))
      (noiseSigma ξ (timeSlab t (t + 1))) P
    rwa [← timeSlab_compl]
  have h := (hE d v hw l hl hdl Ω P ξ hξ I s b hsb hI hIb ν inferInstance
    (fun _ => t) (fun _ => t + 1) (fun _ => ⟨hst, by linarith, htb, by linarith⟩) himp
    (one_removal_mass_data η d v I s b t ν hZ hN) A A' hA₁ hAA).2
  rw [he, pow_one] at h
  have hEq : sampledLaw η d v P ξ J s b ν A = sampledLaw η d v P ξ J s b ν A' :=
    measure_congr ((withDensity_absolutelyContinuous _ _).ae_eq hAA)
  rw [hEq] at h
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne).ne) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le, ← ENNReal.toReal_rpow] at hr
  have hp := pow_le_pow_left₀ ENNReal.toReal_nonneg hr 2
  have hpow (x : ℝ) (hx : 0 ≤ x) : (x ^ (2⁻¹ : ℝ)) ^ (2 : ℕ) = x := by
    simpa only [Nat.cast_ofNat] using Real.rpow_inv_natCast_pow hx (by decide : (2 : ℕ) ≠ 0)
  rw [mul_pow, hpow _ ENNReal.toReal_nonneg] at hp
  exact hp

end KPZ.LocalTest
