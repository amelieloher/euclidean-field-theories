module

import KPZ.Proofs.Sec09a.LocalTest.ConditionalMass
public import KPZ.Statements.Sec08.Association
import KPZ.Proofs.Foundations.Independence.Restrict
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Maps.CameronMartin
import KPZ.Proofs.Foundations.NoiseLaws.NoiseLaw
import KPZ.Proofs.Foundations.Noise.WhiteNoiseL2
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Monotonicity in the middle slab with exterior data fixed

In Step 3 of the proof of Lemma 9.11, split the test coordinates for the whole mass
into their middle and exterior parts. Positivity and finiteness of the
mass pass to almost every frozen exterior, and Cameron–Martin preserves
these properties under each fixed shift of the middle noise.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

namespace KPZ

private theorem shift_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P)
    (e : ℕ → NoiseSpace ⊤) (f : NoiseSpace ⊤) {E : Set (ℕ → ℝ)} (hE : MeasurableSet E)
    (h : ∀ᵐ ω ∂P, (fun k => ξ (e k) ω) ∈ E) :
    ∀ᵐ ω ∂P, (fun k => ξ (e k) ω + ⟪f, e k⟫_ℝ) ∈ E := by
  let Q := Maps.cmMeasure ξ P f
  have hQ : IsWhiteNoise ⊤ (shiftNoise ξ f) Q := Maps.isWhiteNoise_shift hξ f
  have : IsProbabilityMeasure Q := hQ.isGaussianProcess.isProbabilityMeasure
  let F (w : Ω) (h : NoiseSpace ⊤) := ξ h w
  let G (w : Ω) (h : NoiseSpace ⊤) := shiftNoise ξ f h w
  have hlaw : Q.map G = P.map F := Foundations.noiseLaw ⊤ Ω Q _ hQ Ω P ξ hξ
  have hF : Measurable F := Measurable.of_eval (Foundations.Noise.measurable_eval hξ)
  have hG : Measurable G := Measurable.of_eval (Foundations.Noise.measurable_eval hQ)
  let A : Set (NoiseSpace ⊤ → ℝ) := (fun z k => z (e k)) ⁻¹' E
  have hA : MeasurableSet A := (Measurable.of_eval fun k => measurable_pi_apply (e k)) hE
  have hP' : ∀ᵐ z ∂P.map F, z ∈ A := (ae_map_iff hF.aemeasurable hA).2 h
  rw [← hlaw] at hP'
  have hQ' : ∀ᵐ w ∂Q, G w ∈ A := (ae_map_iff hG.aemeasurable hA).1 hP'
  have hm : Measurable fun ω => ENNReal.ofReal (Real.exp (-ξ f ω - ‖f‖ ^ 2 / 2)) :=
    ENNReal.measurable_ofReal.comp (((Foundations.Noise.measurable_eval hξ f).neg.sub_const _).exp)
  change ∀ᵐ w ∂P.withDensity _, G w ∈ A at hQ'
  filter_upwards [(ae_withDensity_iff hm).1 hQ'] with w hw
  exact hw ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')

private theorem restrict_inner {S : Set (ℝ × Plane)} (hS : MeasurableSet S)
    (f g : NoiseSpace ⊤) :
    ⟪f, Foundations.NoiseGen.restrictNoise S hS g⟫_ℝ =
      ⟪Foundations.NoiseGen.restrictNoise S hS f, g⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Foundations.NoiseGen.restrictNoise_coeFn S hS f,
    Foundations.NoiseGen.restrictNoise_coeFn S hS g] with p hf hg
  rw [hf, hg]
  by_cases hp : p ∈ S <;> simp [hp]

/-- Restrict a coordinate representation to the conditioning region, keeping
the complementary coordinates as exterior data. -/
public theorem forecastTwo_cond_representation {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsWhiteNoise ⊤ ξ P) {S : Set (ℝ × Plane)} (hS : MeasurableSet S)
    (𝓗 : {m : MeasurableSpace Ω // m ≤ mΩ}) (h𝓗 : noiseSigma ξ Sᶜ ≤ 𝓗.1)
    (hind : Indep 𝓗.1 (noiseSigma ξ S) P)
    (e : ℕ → NoiseSpace ⊤) (Φ : (ℕ → ℝ) → ℝ≥0∞) (hΦ : Measurable Φ)
    (hmono : ∀ z (f : NoiseSpace ⊤), 0 ≤ᵐ[spaceTimeMeasure ⊤] f →
      Φ z ≤ Φ (fun k => z k + ⟪f, e k⟫_ℝ))
    {D : Set ℝ≥0∞} (hD : MeasurableSet D)
    (hmem : ∀ᵐ ω ∂P, Φ (fun k => ξ (e k) ω) ∈ D)
    (ψ : Ω × ℝ≥0∞ → ℝ) (hψ : Measurable[𝓗.1.prod inferInstance] ψ)
    (hψm : ∀ ω, MonotoneOn (fun z => ψ (ω, z)) D) :
    IsCondNondecreasingInNoise ξ S 𝓗 P (fun ω => ψ (ω, Φ fun k => ξ (e k) ω)) := by
  open Foundations.NoiseGen in
  let u := fun k => restrictNoise S hS (e k)
  open Foundations.NoiseGen in
  let v := fun k => restrictNoise Sᶜ hS.compl (e k)
  have hu (k : ℕ) : ∀ᵐ p ∂spaceTimeMeasure ⊤, p ∉ S → u k p = 0 :=
    Foundations.NoiseGen.restrictNoise_vanishes hS Subset.rfl (e k)
  have hv (k : ℕ) : ∀ᵐ p ∂spaceTimeMeasure ⊤, p ∉ Sᶜ → v k p = 0 :=
    Foundations.NoiseGen.restrictNoise_vanishes hS.compl Subset.rfl (e k)
  have hev (k : ℕ) : e k = u k + v k := by
    have H := Foundations.NoiseGen.restrictNoise_union hS hS.compl disjoint_compl_right (e k)
    rw [← H]
    apply Lp.ext
    filter_upwards [Foundations.NoiseGen.restrictNoise_coeFn (S ∪ Sᶜ) (hS.union hS.compl) (e k)]
      with p hp
    rw [hp, union_compl_self, indicator_univ]
  have heξ (k : ℕ) : ξ (e k) =ᵐ[P] fun ω => ξ (u k) ω + ξ (v k) ω := by
    let L := Foundations.Noise.whiteNoiseToL2 hξ
    have H : L (e k) = L (u k) + L (v k) := by
      rw [hev, map_add]
    filter_upwards [Foundations.Noise.whiteNoiseToL2_ae_eval hξ (e k),
      Foundations.Noise.whiteNoiseToL2_ae_eval hξ (u k),
      Foundations.Noise.whiteNoiseToL2_ae_eval hξ (v k), Lp.coeFn_add (L (u k)) (L (v k))]
      with ω hea hua hva hadd
    rw [← hea, ← hua, ← hva, H, hadd]
    rfl
  let Y (ω : Ω) (k : ℕ) := ξ (u k) ω
  let J (p : Ω × (ℕ → ℝ)) := Φ (fun k => p.2 k + ξ (v k) p.1)
  have hY₀ : Measurable[noiseSigma ξ S] Y := by
    let : MeasurableSpace Ω := noiseSigma ξ S
    refine Measurable.of_eval fun k => Measurable.of_comap_le ?_
    exact le_iSup_of_le (u k) (le_iSup_of_le (hu k) le_rfl)
  have hY : Measurable Y := Measurable.of_eval fun k =>
    Foundations.Noise.measurable_eval hξ (u k)
  have hYc : MeasurableSpace.comap Y inferInstance ≤ noiseSigma ξ S := hY₀.comap_le
  have hJ : Measurable[𝓗.1.prod inferInstance] J := by
    let : MeasurableSpace Ω := 𝓗.1
    have hV (k : ℕ) : Measurable (ξ (v k)) := by
      apply Measurable.of_comap_le
      have hh : MeasurableSpace.comap (ξ (v k)) inferInstance ≤ noiseSigma ξ Sᶜ :=
        le_iSup_of_le (v k) (le_iSup_of_le (hv k) le_rfl)
      exact hh.trans h𝓗
    exact hΦ.comp (Measurable.of_eval fun k => ((measurable_pi_apply k).comp measurable_snd).add
      ((hV k).comp measurable_fst))
  have hEq : (fun ω => Φ fun k => ξ (e k) ω) =ᵐ[P] fun ω => J (ω, Y ω) := by
    filter_upwards [ae_all_iff.mpr heξ] with ω hw
    simp only [J, Y, hw]
  have hm' : ∀ᵐ ω ∂P, J (ω, Y ω) ∈ D := by
    filter_upwards [hmem, hEq] with ω hm he
    rwa [← he]
  have hindY : Indep 𝓗.1 (MeasurableSpace.comap Y inferInstance) P :=
    (Indep_iff _ _ _).mpr fun A B hA hB => (Indep_iff _ _ _).mp hind A B hA (hYc _ hB)
  have hfreeze := KPZ.LocalTest.freeze_ae 𝓗.2 hY hindY (hJ hD) hm'
  refine ⟨u, fun p => ψ (p.1, J p), hu, hψ.comp (measurable_fst.prodMk hJ), ?_, ?_⟩
  · exact hEq.mono fun ω hw => congrArg (fun z => ψ (ω, z)) hw
  filter_upwards [hfreeze] with ω hω
  intro f hf
  let f' := Foundations.NoiseGen.restrictNoise S hS f
  have hf' : 0 ≤ᵐ[spaceTimeMeasure ⊤] f' := by
    filter_upwards [hf, Foundations.NoiseGen.restrictNoise_coeFn S hS f] with p hp he
    change 0 ≤ f' p
    rw [he]
    by_cases h : p ∈ S
    · rw [indicator_of_mem h]
      exact hp
    · simp [indicator_of_notMem h]
  have hshift (k : ℕ) : ⟪f, u k⟫_ℝ = ⟪f', e k⟫_ℝ := restrict_inner hS f (e k)
  have hs : ∀ᵐ ω' ∂P, J (ω, fun k => ξ (u k) ω' + ⟪f, u k⟫_ℝ) ∈ D := by
    let m' : MeasurableSpace Ω := 𝓗.1
    have hsec : Measurable fun z => J (ω, z) := by
      let : MeasurableSpace Ω := m'
      exact hJ.comp measurable_prodMk_left
    have hcheck : ∀ᵐ ω' ∂P, (fun k => ξ (u k) ω') ∈ (fun z => J (ω, z)) ⁻¹' D := hω
    exact @shift_ae Ω mΩ P _ ξ hξ u f _ (hsec hD) hcheck
  filter_upwards [hω, hs] with ω' h₁ h₂
  apply hψm ω h₁ h₂
  have hb := hmono (fun k => ξ (u k) ω' + ξ (v k) ω) f' hf'
  simpa only [J, Y, hshift, add_right_comm] using hb

end KPZ
