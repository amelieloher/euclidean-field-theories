module

public import KPZ.Statements.Sec08.Association
import KPZ.Proofs.Foundations.Monotone.Representation
import KPZ.Proofs.Foundations.Maps.CameronMartin
import KPZ.Proofs.Foundations.NoiseLaws.NoiseLaw
import KPZ.Proofs.Foundations.Noise.WhiteNoiseL2
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Monotonicity of a mixture with exterior data

The coordinates of a path mass on the middle slab already have support in that
slab. A finite mass remains finite under each fixed Cameron–Martin shift after
freezing, which permits the conversion to a real mass in Step 5 of the proof of Lemma 9.10.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

namespace KPZ.LocalTest

public theorem freeze_ae {Ω A : Type} {mΩ : MeasurableSpace Ω} [mA : MeasurableSpace A]
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {Y : Ω → A} (hY : Measurable[mΩ] Y) (hind : Indep m (mA.comap Y) P)
    {E : Set (Ω × A)} (hE : MeasurableSet[m.prod mA] E)
    (h : ∀ᵐ ω ∂P, (ω, Y ω) ∈ E) :
    ∀ᵐ ω ∂P, ∀ᵐ ω' ∂P, (ω, Y ω') ∈ E := by
  let : MeasurableSpace Ω := mΩ
  have hid : Measurable[mΩ, m] (id : Ω → Ω) := fun _ hU => hm _ hU
  have hI : @IndepFun Ω Ω A mΩ m mA id Y P := by
    change Indep (m.comap id) (mA.comap Y) P
    rwa [MeasurableSpace.comap_id]
  have hida : @AEMeasurable Ω Ω m mΩ id P := ⟨_, hid, ae_eq_refl _⟩
  have hYa : @AEMeasurable Ω A mA mΩ Y P := ⟨_, hY, ae_eq_refl _⟩
  have hpair : @AEMeasurable Ω (Ω × A) (m.prod mA) mΩ (fun ω => (ω, Y ω)) P := by
    exact @AEMeasurable.prodMk Ω Ω A mΩ m mA P id Y hida hYa
  have hmap := hI.map_prod_eq_prod_map_map hida hYa
  have hae := (@ae_map_iff Ω (Ω × A) mΩ (m.prod mA) P _ hpair _ hE).2 h
  change ∀ᵐ z ∂(@Measure.map Ω (Ω × A) mΩ (m.prod mA) (fun ω => (id ω, Y ω)) P), z ∈ E at hae
  rw [hmap] at hae
  let ν : Measure A := P.map Y
  let : MeasurableSpace Ω := m
  have ha := Measure.ae_ae_of_ae_prod hae
  have hs (ω : Ω) : MeasurableSet {z | (ω, z) ∈ E} := measurable_prodMk_left hE
  have hs' : MeasurableSet {ω | ∀ᵐ z ∂ν, (ω, z) ∈ E} :=
    (measurable_measure_prodMk_left (ν := ν) hE.compl) (measurableSet_singleton 0)
  exact ((@ae_map_iff Ω Ω mΩ m P id hida _ hs').1 ha).mono fun ω hω =>
    (ae_map_iff hY.aemeasurable (hs ω)).1 hω

private theorem shift_ae {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    (e : ℕ → NoiseSpace l) (f : NoiseSpace l) {E : Set (ℕ → ℝ)} (hE : MeasurableSet E)
    (h : ∀ᵐ ω ∂P, (fun k => ξ (e k) ω) ∈ E) :
    ∀ᵐ ω ∂P, (fun k => ξ (e k) ω + ⟪f, e k⟫_ℝ) ∈ E := by
  let Q := Maps.cmMeasure ξ P f
  have hQ : IsWhiteNoise l (shiftNoise ξ f) Q := Maps.isWhiteNoise_shift hξ f
  have : IsProbabilityMeasure Q := hQ.isGaussianProcess.isProbabilityMeasure
  let F (w : Ω) (h : NoiseSpace l) := ξ h w
  let G (w : Ω) (h : NoiseSpace l) := shiftNoise ξ f h w
  have hlaw : Q.map G = P.map F := Foundations.noiseLaw l Ω Q _ hQ Ω P ξ hξ
  have hF : Measurable F := Measurable.of_eval (Foundations.Noise.measurable_eval hξ)
  have hG : Measurable G := Measurable.of_eval (Foundations.Noise.measurable_eval hQ)
  let A : Set (NoiseSpace l → ℝ) := (fun z k => z (e k)) ⁻¹' E
  have hA : MeasurableSet A := (Measurable.of_eval fun k => measurable_pi_apply (e k)) hE
  have hP' : ∀ᵐ z ∂P.map F, z ∈ A := (ae_map_iff hF.aemeasurable hA).2 h
  rw [← hlaw] at hP'
  have hQ' : ∀ᵐ w ∂Q, G w ∈ A := (ae_map_iff hG.aemeasurable hA).1 hP'
  have hm : Measurable fun ω => ENNReal.ofReal (Real.exp (-ξ f ω - ‖f‖ ^ 2 / 2)) :=
    ENNReal.measurable_ofReal.comp (((Foundations.Noise.measurable_eval hξ f).neg.sub_const _).exp)
  change ∀ᵐ w ∂P.withDensity _, G w ∈ A at hQ'
  filter_upwards [(ae_withDensity_iff hm).1 hQ'] with w hw
  exact hw ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')

/-- A monotone conversion on the almost surely attained values preserves conditional
monotonicity of the regional mass representation. -/
public theorem regional_condMono {Ω : Type} [mΩ : MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) {S : Set (ℝ × Plane)}
    {H : {m : MeasurableSpace Ω // m ≤ mΩ}} (hind : Indep H.1 (noiseSigma ξ S) P)
    (e : ℕ → NoiseSpace l) (he : ∀ k, ∀ᵐ p ∂spaceTimeMeasure l, p ∉ S → e k p = 0)
    (Φ : Ω × (ℕ → ℝ) → ℝ≥0∞) (hΦ : Measurable[H.1.prod inferInstance] Φ)
    (hΦm : ∀ ω c (f : NoiseSpace l), 0 ≤ᵐ[spaceTimeMeasure l] f →
      Φ (ω, c) ≤ Φ (ω, fun k => c k + ⟪f, e k⟫_ℝ))
    {D : Set ℝ≥0∞} (hD : MeasurableSet D)
    (hmem : ∀ᵐ ω ∂P, Φ (ω, fun k => ξ (e k) ω) ∈ D)
    (g : ℝ≥0∞ → ℝ) (hg : Measurable g) (hgm : MonotoneOn g D)
    {F : Ω → ℝ} (hF : F =ᵐ[P] fun ω => g (Φ (ω, fun k => ξ (e k) ω))) :
    IsCondNondecreasingInNoise ξ S H P F := by
  let Y (ω : Ω) (k : ℕ) := ξ (e k) ω
  have hY₀ : Measurable[noiseSigma ξ S] Y := by
    let : MeasurableSpace Ω := noiseSigma ξ S
    refine Measurable.of_eval fun k => Measurable.of_comap_le ?_
    exact le_iSup_of_le (e k) (le_iSup_of_le (he k) le_rfl)
  have hY : Measurable Y := Measurable.of_eval fun k => Foundations.Noise.measurable_eval hξ (e k)
  have hindY : Indep H.1 (MeasurableSpace.comap Y inferInstance) P :=
    indep_of_indep_of_le_right hind hY₀.comap_le
  have hfr := freeze_ae H.2 hY hindY (hΦ hD) hmem
  refine ⟨e, g ∘ Φ, he, hg.comp hΦ, hF, ?_⟩
  filter_upwards [hfr] with ω hω
  intro f hf
  have hsec : Measurable (fun z => Φ (ω, z)) := hΦ.comp measurable_prodMk_left
  have hs : ∀ᵐ ω' ∂P, Φ (ω, fun k => ξ (e k) ω' + ⟪f, e k⟫_ℝ) ∈ D :=
    shift_ae hξ e f (hsec hD) hω
  filter_upwards [hω, hs] with ω' h₁ h₂
  exact hgm h₁ h₂ (hΦm ω (Y ω') f hf)

/-- Apply the regional representation to a kernel on the exterior sigma-algebra. -/
public theorem mixture_condMono {Ω : Type} [mΩ : MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) {S : Set (ℝ × Plane)}
    {H : {m : MeasurableSpace Ω // m ≤ mΩ}} (hind : Indep H.1 (noiseSigma ξ S) P)
    (η : Mollifier) {d v a b : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hab : a < b)
    (hS : Icc a b ×ˢ (univ : Set Plane) ⊆ S)
    (κ : Kernel[H.1] Ω (Plane × Plane)) [IsSFiniteKernel κ]
    (G : Ω × Path → ℝ≥0∞) (hG : Measurable[H.1.prod inferInstance] G)
    {D : Set ℝ≥0∞} (hD : MeasurableSet D) (g : ℝ≥0∞ → ℝ)
    (hg : Measurable g) (hgm : MonotoneOn g D)
    (M : Ω → ℝ≥0∞)
    (hM : ∀ᵐ ω ∂P,
      M ω = ∫⁻ y, ∫⁻ X, G (ω, X) * ENNReal.ofReal (weight η d v ξ (Icc a b) X ω)
        ∂bridge a b y.1 y.2 ∂κ ω)
    (hmem : ∀ᵐ ω ∂P, M ω ∈ D) {F : Ω → ℝ} (hF : F =ᵐ[P] fun ω => g (M ω)) :
    IsCondNondecreasingInNoise ξ S H P F := by
  obtain ⟨e, φ, he, hφ, hφm, hae⟩ := @pathMassRepresentation η d v l hd hv hdl
    (Icc a b) a b hab measurableSet_Icc (Metric.isBounded_Icc a b) Ω H.1 κ _ G hG
  have hId : @Measurable Ω Ω mΩ H.1 id := measurable_id.mono H.2 le_rfl
  have hdiag := hae Ω P ξ hξ id hId
  simp only [id_eq, inter_self] at hdiag
  have he' (k : ℕ) : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ S → e k p = 0 := by
    filter_upwards [he k] with p hp hnp
    apply hp
    rw [inter_self]
    exact fun h => hnp (hS h)
  have hEq : M =ᵐ[P] fun ω => φ (ω, fun k => ξ (e k) ω) := by
    filter_upwards [hM, hdiag] with ω h₁ h₂
    exact h₁.trans h₂
  exact regional_condMono hξ.toIsWhiteNoise hind e he' φ hφ hφm hD
    (hmem.congr (hEq.mono fun ω hω => by rw [hω])) g hg hgm (hF.trans (hEq.fun_comp g))

end KPZ.LocalTest
