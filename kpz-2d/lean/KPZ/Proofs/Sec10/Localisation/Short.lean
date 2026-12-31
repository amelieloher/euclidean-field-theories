module

public import KPZ.Proofs.Sec10.Localisation.StationaryFree
import KPZ.Proofs.Sec10.Localisation.Versions
import KPZ.Proofs.Sec08.StationaryRemoval
import KPZ.Proofs.Sec08.StationaryChange
import KPZ.Proofs.Sec08.RemovalEvents.Step
import KPZ.Proofs.Sec08.StationaryRemoval.Geometry
import KPZ.Proofs.Foundations.Measurability.PathMass
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.Flow.Stationary.Tools

/-! Localisation for active intervals of length at most two,
Step 1 of the proof of Proposition 10.5. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.LocalisationProof

open Foundations

/-- The active set affects the sampled law only through its time-measure class. -/
public theorem sampled_active_congr {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {l : ℝ≥0∞}
    {ξ : NoiseSpace l → Ω → ℝ} {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {I J : Set ℝ} (hI : MeasurableSet I) (hJ : MeasurableSet J) (he : I =ᵐ[volume] J)
    (s t : ℝ) (ν : Kernel Ω (Plane × Plane)) :
    sampledLaw η d v P ξ I s t ν = sampledLaw η d v P ξ J s t ν := by
  have hm (ω : Ω) : mass η d v ξ I s t ν ω = mass η d v ξ J s t ν ω := by
    simp only [mass_eq_pathMass]
    exact StationaryRemovalProof.pathMass_congr_active hd hv hl hI hJ he s t ν 1 ω
  have hIbd : volume (I ∩ Icc s t) < ⊤ :=
    ((Metric.isBounded_Icc s t).subset inter_subset_right).measure_lt_top
  have hJbd : volume (J ∩ Icc s t) < ⊤ :=
    ((Metric.isBounded_Icc s t).subset inter_subset_right).measure_lt_top
  unfold sampledLaw
  congr 1
  funext z
  rw [hm, Additivity.weight_eq_of_ae η hd hv hl (hI.inter measurableSet_Icc)
    (hJ.inter measurableSet_Icc) hIbd hJbd (he.inter EventuallyEq.rfl)]

/-- One removal at the stationary start compares the original and the free path. -/
public theorem short_removal (η : Mollifier) (Cw : ℝ) (hw₁ : 1 ≤ Cw) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {l : ℝ≥0∞}, 8 ≤ l → l < ⊤ →
      ∀ {ξ : NoiseSpace l → Ω → ℝ}, IsRegularWhiteNoise l ξ P →
      ∀ {d v : ℝ}, TwoSidedWindow Cw d v →
      ∀ {μ : Measure Height}, IsStationaryLaw η d v l μ →
      ∀ {H : Ω → Height}, Measurable H → P.map H = μ →
      Indep (MeasurableSpace.comap H inferInstance) (noiseSigma ξ (Ici 0 ×ˢ univ)) P →
      ∀ {t b : ℝ}, 0 < t → t ≤ 2 → 1 ≤ b → ∀ y : Plane,
      ∀ (ν : Kernel Ω (Plane × Plane)), IsMarkovKernel ν →
      (∀ᵐ ω ∂P, ν ω = (maximiser (t + b) (H ω) y).prod (Measure.dirac y)) →
      ∀ E : Set Path, MeasurableSet E →
        sampledLaw η d v P ξ (Icc 0 t) 0 (t + b) ν (Prod.snd ⁻¹' E) ≤
          ENNReal.ofReal B * sampledLaw η d v P ξ (Icc 0 0) 0 (t + b) ν (Prod.snd ⁻¹' E) ^
            ((2 : ℝ)⁻¹) := by
  obtain ⟨C, _, hrem⟩ := removal_partStationary η Cw hw₁ 1 one_pos
  let B := max 1 C
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨B, hB, ?_⟩
  intro Ω _ P _ l hl₈ hlt ξ hξ d v hw μ hμ H hH hmap hind t b ht ht₂ hb y ν hν hνeq E hE
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_ofReal (hw.d_le_one.trans
    (by norm_num : (1 : ℝ) ≤ 8))).trans (by simpa using hl₈)
  have hl := (ENNReal.ofReal_pos.2 hw.d_pos).trans_le hdl
  have hsupp := Foundations.StationaryProof.start_support hl hlt hμ hH hmap
  have hper := hsupp.mono fun _ h => h.1
  have hcen : P.map (fun ω => center l (H ω)) = μ := by
    rw [← hmap]
    refine Measure.map_congr (hsupp.mono fun ω hω => ?_)
    simp [center, hω.2]
  let I := Icc (0 : ℝ) t
  let J := I \ Icc 0 t
  have hJ : MeasurableSet J := measurableSet_Icc.diff measurableSet_Icc
  have hI : MeasurableSet I := measurableSet_Icc
  let M := pathMass η d v ξ I 0 (t + b) ν 1
  let N := pathMass η d v ξ J 0 (t + b) ν 1
  let L := pathSampledLaw η d v P ξ I 0 (t + b) ν 1
  let L' := pathSampledLaw η d v P ξ J 0 (t + b) ν 1
  let A : Set (Ω × Path) := Prod.snd ⁻¹' E
  obtain ⟨hfin, hmom⟩ := hrem d v hw.toWindow l hl₈ hdl hlt Ω P ξ hξ μ hμ H hH hper
    hcen hind t b t ht le_rfl ht₂ hb y I hI Subset.rfl ν hν hνeq 1 (Or.inl rfl)
  change (∀ᵐ ω ∂P, M ω ≠ 0 ∧ M ω ≠ ⊤ ∧ N ω ≠ 0 ∧ N ω ≠ ⊤) at hfin
  change (∫⁻ ω, (M ω / N ω) ^ (2 : ℝ) + (M ω / N ω) ^ (-(1 : ℝ)) ∂P) ≤ ENNReal.ofReal C at hmom
  have hm := Measurability.measurable_pathMass η hw.d_pos hw.v_pos.le hl
    hξ.measurable_uncurry hI 0 (t + b) ν (G := 1) measurable_one
  have hn := Measurability.measurable_pathMass η hw.d_pos hw.v_pos.le hl
    hξ.measurable_uncurry hJ 0 (t + b) ν (G := 1) measurable_one
  have hpos : ∀ᵐ ω ∂P, M ω / N ω ≠ 0 ∧ M ω / N ω ≠ ⊤ := by
    filter_upwards [hfin] with ω ⟨hm₀, hmt, hn₀, hnt⟩
    exact ⟨ENNReal.div_ne_zero.mpr ⟨hm₀, hnt⟩, ENNReal.div_ne_top hmt hn₀⟩
  have hmarg : L.map Prod.fst = P := (pathMassMeasurability η d v l hw.d_pos hw.v_pos.le hdl
    Ω P ξ hξ 0 (t + b) (by linarith) I hI ν hν 1 measurable_one).2
    (hfin.mono fun _ h => ⟨h.1, h.2.1⟩) |>.2.1
  have hchange : L' A = ∫⁻ q in A, M q.1 / N q.1 ∂L :=
    removal_partStationaryChange η d v l hw.d_pos hw.v_pos.le hdl hlt Ω P ξ hξ μ hμ H hH hper
      hcen hind t b t ht le_rfl ht₂ hb y I hI Subset.rfl ν hν hνeq 1 measurable_one hfin
      A A (measurable_snd hE) EventuallyEq.rfl
  have hsq := (RemovalEvents.step_bounds P L L' (hm.div hn)
    (measurable_snd hE) hmarg hpos hchange hmom).2
  have hB' : 1 ≤ ENNReal.ofReal B := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hB
  have hresult := RemovalEvents.le_mul_rpow_half_of_sq_le hB'
    (hsq.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_right 1 C)) zero_le))
  have hJnull : J =ᵐ[volume] (Icc 0 0 : Set ℝ) := by
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with r hr
    simp only [J, I, sdiff_self, Icc_self, mem_empty_iff_false, mem_singleton_iff]
    exact propext (iff_false_intro hr).symm
  have he := sampled_active_congr (P := P) (η := η) (ξ := ξ) hw.d_pos hw.v_pos.le hl
    hJ measurableSet_Icc hJnull 0 (t + b) ν
  simpa only [L, L', A, ← sampledLaw_eq_pathSampledLaw, he] using hresult

end KPZ.LocalisationProof
