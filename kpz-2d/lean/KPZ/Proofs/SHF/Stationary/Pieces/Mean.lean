module

public import KPZ.Proofs.SHF.Stationary.Pieces.Kernels
public import KPZ.Proofs.SHF.Stationary.Pieces.Form
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Flow.Pullback.Blocks
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable

/-!
# Lemma 4.5(i): the mean of `Γ` given the past

For a stationary solution driven by a regular white noise, and an event `A` of the past
`𝓗_{s₀}` (up to null sets),
`E[1_A Γ] = E[1_A ∫ (p_{t_Γ} * g) dν_{s₀}]` (`paper-shf/sections/04-stationary.tex:121`): the
kernels of the pieces depend on the noise after `s₀`, independent of `𝓗_{s₀}`, and have the
means `p_{t-s}`.

* `heights_aemeas`: a measurable function of `(H_s, H_0)` is almost surely a function of the
  noise before `s`;
* `past_set`: an event of `noise(≤ s₀) ⊔ σ(H_0)` agrees almost surely with an event of the noise
  before `s₀`;
* `mean_core`: the identity for a general integrand against `ν_{s₀} ⊗ ζ`, where `ζ` has a
  random density with means `κ`, a function of the noise after `s₀`;
* `mean_pieces`: the identity for the expressions `Γ` (`piecesENN`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace KPZ.SHF.PiecesProof

open Foundations

variable (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} {H : ℝ → Ω → Height}

/-- A measurable function of `(H_s, H_0)` is almost surely a function of the noise before `s`. -/
theorem heights_aemeas (hξ : IsRegularWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hl : 0 < l) (hlt : l < ⊤)
    (hH : IsStationarySolution η d v ξ P H) {s : ℝ} (hs : 0 ≤ s) {E : Type*} [MeasurableSpace E]
    {G : Height × Height → E} (hG : Measurable G) :
    ∃ Gm : Ω → E, Measurable[noiseSigma ξ (Iic s ×ˢ univ)] Gm ∧
      (fun ω => G (H s ω, H 0 ω)) =ᵐ[P] Gm := by
  obtain ⟨Φ, hΦ, he⟩ := height_past η hξ hd hv hdl hl hlt hH hs
  obtain ⟨Φ₀, hΦ₀, he₀⟩ := height_past η hξ hd hv hdl hl hlt hH le_rfl
  have hmono : noiseSigma ξ (Iic 0 ×ˢ (univ : Set Plane)) ≤ noiseSigma ξ (Iic s ×ˢ univ) :=
    Regional.noiseSigma_mono (prod_mono (Iic_subset_Iic.2 hs) subset_rfl)
  refine ⟨fun ω => G (Φ ω, Φ₀ ω), hG.comp (hΦ.prodMk (hΦ₀.mono hmono le_rfl)), ?_⟩
  filter_upwards [he, he₀] with ω h1 h2
  rw [h1, h2]

/-- An event of `noise(≤ s₀) ⊔ σ(H_0)` agrees almost surely with an event of the noise before
`s₀`. -/
theorem past_set (hξ : IsRegularWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hl : 0 < l) (hlt : l < ⊤)
    (hH : IsStationarySolution η d v ξ P H) {s : ℝ} (hs : 0 ≤ s) {A : Set Ω}
    (hA : MeasurableSet[noiseSigma ξ (Iic s ×ˢ univ) ⊔
      MeasurableSpace.comap (H 0) inferInstance] A) :
    ∃ A' : Set Ω, MeasurableSet[noiseSigma ξ (Iic s ×ˢ univ)] A' ∧ A =ᵐ[P] A' := by
  obtain ⟨Φ₀, hΦ₀, he₀⟩ := height_past η hξ hd hv hdl hl hlt hH le_rfl
  have hmono : noiseSigma ξ (Iic 0 ×ˢ (univ : Set Plane)) ≤ noiseSigma ξ (Iic s ×ˢ univ) :=
    Regional.noiseSigma_mono (prod_mono (Iic_subset_Iic.2 hs) subset_rfl)
  exact ae_eq_set_of_sup (hΦ₀.mono hmono le_rfl) he₀ hA

/-- The density of `ν_s`. -/
@[expose] def dens (H : ℝ → Ω → Height) (s : ℝ) (x : Plane) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (H s ω x - smoothedHeight (1 ^ 2) (H 0 ω) 0))

omit [MeasurableSpace Ω] in
theorem heightMeasure_eq (s : ℝ) (ω : Ω) :
    heightMeasure H 1 s ω = volume.withDensity fun x => dens H s x ω := rfl

/-- **The mean identity**, for a general integrand. -/
theorem mean_core (hξ : IsRegularWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hl : 0 < l) (hlt : l < ⊤)
    (hH : IsStationarySolution η d v ξ P H) {s₀ : ℝ} (hs₀ : 0 ≤ s₀) {A : Set Ω}
    (hA : MeasurableSet A)
    (hA' : ∃ A' : Set Ω, MeasurableSet[noiseSigma ξ (Iic s₀ ×ˢ univ)] A' ∧ A =ᵐ[P] A')
    {V : Type*} [MeasurableSpace V] (μV : Measure V) [SFinite μV] {K : V → Ω → ℝ≥0∞}
    (hK : Measurable (fun p : V × Ω => K p.1 p.2))
    (hK₁ : ∀ w, AEMeas (noiseSigma ξ (Ici s₀ ×ˢ univ)) P (K w)) {κ : V → ℝ≥0∞}
    (hκ : ∀ w, ∫⁻ ω, K w ω ∂P = κ w) {Fn : Plane × V → ℝ≥0∞} (hF : Measurable Fn) :
    ∫⁻ ω in A, ∫⁻ u, Fn u ∂((heightMeasure H 1 s₀ ω).prod (μV.withDensity fun w => K w ω)) ∂P =
      ∫⁻ ω in A, ∫⁻ x, (∫⁻ w, κ w * Fn (x, w) ∂μV) ∂(heightMeasure H 1 s₀ ω) ∂P := by
  have hρ : Measurable (fun p : Plane × Ω => dens H s₀ p.1 p.2) := measurable_density η hH s₀
  have hρω (ω : Ω) : Measurable (fun x => dens H s₀ x ω) :=
    hρ.comp (measurable_id.prodMk measurable_const)
  have hKω (ω : Ω) : Measurable (fun w => K w ω) := hK.comp (measurable_id.prodMk measurable_const)
  have hκm : Measurable κ := by
    have h := hK.lintegral_prod_right' (ν := P)
    simp only [hκ] at h
    exact h
  have hI : Measurable (A.indicator (1 : Ω → ℝ≥0∞)) := measurable_const.indicator hA
  set G : Plane → Ω → ℝ≥0∞ := fun x ω => A.indicator 1 ω * dens H s₀ x ω with hGdef
  have hG : Measurable (fun p : Plane × Ω => G p.1 p.2) := (hI.comp measurable_snd).mul hρ
  have hG₀ (x : Plane) : AEMeas (noiseSigma ξ (Iic s₀ ×ˢ univ)) P (G x) :=
    (AEMeas.indicator hA').mul (density_aemeas η hξ hd hv hdl hl hlt hH hs₀ x)
  have h₀ : noiseSigma ξ (Iic s₀ ×ˢ (univ : Set Plane)) ≤ ‹MeasurableSpace Ω› :=
    Regional.noiseSigma_le hξ.toIsWhiteNoise
  have h₁ : noiseSigma ξ (Ici s₀ ×ˢ (univ : Set Plane)) ≤ ‹MeasurableSpace Ω› :=
    Regional.noiseSigma_le hξ.toIsWhiteNoise
  have hmean := lintegral_mean (μX := (volume : Measure Plane)) (μV := μV) h₀ h₁
    (Pullback.time_indep hξ.toIsWhiteNoise s₀) hG hG₀ hK hK₁ hκ hF
  -- the left side
  have hL : ∫⁻ ω in A, ∫⁻ u, Fn u ∂((heightMeasure H 1 s₀ ω).prod
      (μV.withDensity fun w => K w ω)) ∂P =
      ∫⁻ ω, ∫⁻ u, G u.1 ω * K u.2 ω * Fn u ∂((volume : Measure Plane).prod μV) ∂P := by
    rw [← lintegral_indicator hA]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω, heightMeasure_eq,
        lintegral_prod_withDensity _ _ (hρω ω) (hKω ω) hF]
      simp only [indicator_of_mem hω, Pi.one_apply, one_mul, G]
    · rw [indicator_of_notMem hω]
      simp only [indicator_of_notMem hω, zero_mul, lintegral_zero, G]
  -- the right side
  set ψ : Plane → ℝ≥0∞ := fun x => ∫⁻ w, κ w * Fn (x, w) ∂μV with hψ
  have hψm : Measurable ψ :=
    ((hκm.comp measurable_snd).mul hF).lintegral_prod_right'
  have hR : ∫⁻ ω in A, ∫⁻ x, ψ x ∂(heightMeasure H 1 s₀ ω) ∂P =
      ∫⁻ u, (∫⁻ ω, G u.1 ω ∂P) * κ u.2 * Fn u ∂((volume : Measure Plane).prod μV) := by
    have hGP : Measurable (fun x => ∫⁻ ω, G x ω ∂P) := hG.lintegral_prod_right'
    have hm3 : Measurable (fun u : Plane × V => (∫⁻ ω, G u.1 ω ∂P) * κ u.2 * Fn u) :=
      ((hGP.comp measurable_fst).mul (hκm.comp measurable_snd)).mul hF
    rw [lintegral_prod _ hm3.aemeasurable]
    have h2 : ∀ x, ∫⁻ w, (∫⁻ ω, G (x, w).1 ω ∂P) * κ (x, w).2 * Fn (x, w) ∂μV =
        (∫⁻ ω, G x ω ∂P) * ψ x := by
      intro x
      have hk : Measurable (fun w : V => κ w * Fn (x, w)) :=
        hκm.mul (hF.comp (measurable_const.prodMk measurable_id))
      simp only [hψ]
      rw [← lintegral_const_mul _ hk]
      refine lintegral_congr fun w => ?_
      ring
    simp_rw [h2]
    rw [← lintegral_indicator hA]
    have h3 : ∀ ω, A.indicator (fun ω => ∫⁻ x, ψ x ∂(heightMeasure H 1 s₀ ω)) ω =
        ∫⁻ x, G x ω * ψ x := by
      intro ω
      by_cases hω : ω ∈ A
      · rw [indicator_of_mem hω, heightMeasure_eq,
          lintegral_withDensity_eq_lintegral_mul _ (hρω ω) hψm]
        simp only [indicator_of_mem hω, Pi.one_apply, one_mul, G, Pi.mul_apply]
      · rw [indicator_of_notMem hω]
        simp only [indicator_of_notMem hω, zero_mul, lintegral_zero, G]
    simp_rw [h3]
    rw [lintegral_lintegral_swap ((hG.comp measurable_swap).mul
      (hψm.comp measurable_snd)).aemeasurable]
    refine lintegral_congr fun x => ?_
    exact lintegral_mul_const _ (hG.comp (measurable_const.prodMk measurable_id))
  rw [hL, hmean, hR]

omit [MeasurableSpace Ω] in
theorem comp_fst_helper {X Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Ω] {f : X × Ω → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun u : (X × Y) × Ω => f (u.1.1, u.2)) :=
  hf.comp (measurable_fst.fst.prodMk measurable_snd)

omit [MeasurableSpace Ω] in
theorem comp_snd_helper {X Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Ω] {f : Y × Ω → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun u : (X × Y) × Ω => f (u.1.2, u.2)) :=
  hf.comp (measurable_fst.snd.prodMk measurable_snd)

omit [MeasurableSpace Ω] in
theorem section_helper {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {f : X × Ω → ℝ≥0∞} (hf : Measurable f) (ω : Ω) : Measurable (fun x => f (x, ω)) :=
  hf.comp (measurable_id.prodMk measurable_const)

/-- The kernel of a piece, as a function of the pair of points. -/
@[expose] def pieceK (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ) (s t : ℝ)
    (z : Plane × Plane) (ω : Ω) : ℝ≥0∞ :=
  transitionKernel η d v ξ (Icc s t) s t z.1 z.2 ω

omit [MeasurableSpace Ω] in
theorem kernelFlow_eq (s t : ℝ) (ω : Ω) :
    kernelFlow η d v ξ s t ω = volume.withDensity fun z => pieceK η d v ξ s t z ω := rfl

instance sFinite_kernelFlow (s t : ℝ) (ω : Ω) : SFinite (kernelFlow η d v ξ s t ω) := by
  rw [kernelFlow_eq]
  infer_instance

instance sFinite_heightMeasure (s : ℝ) (ω : Ω) : SFinite (heightMeasure H 1 s ω) := by
  rw [heightMeasure_eq]
  infer_instance

theorem pieceK_aemeas (hξ : IsRegularWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) {s t r : ℝ} (hst : s < t) (hrs : r ≤ s) (z : Plane × Plane) :
    AEMeas (noiseSigma ξ (Ici r ×ˢ univ)) P (pieceK η d v ξ s t z) :=
  (kernel_aemeas η hξ hd hv hdl hst z).mono
    (Regional.noiseSigma_mono (prod_mono (fun _ hx => le_trans hrs hx.1) subset_rfl))

/-- The product kernel of two pieces. -/
@[expose] def pairK (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ) (p q : ℝ × ℝ × ℝ)
    (w : (Plane × Plane) × (Plane × Plane)) (ω : Ω) : ℝ≥0∞ :=
  pieceK η d v ξ p.2.1 p.2.2 w.1 ω * pieceK η d v ξ q.2.1 q.2.2 w.2 ω

/-- The mean identity for one or two pieces: for an event `A` of the past,
`E[1_A Γ] = E[1_A ∫ (p_{t_Γ} * g) dν_{s₀}]`. -/
theorem mean_pieces (hξ : IsRegularWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hl : 0 < l) (hlt : l < ⊤)
    (hH : IsStationarySolution η d v ξ P H) {s₀ : ℝ≥0} {A : Set Ω} (hA : MeasurableSet A)
    (hA' : ∃ A' : Set Ω, MeasurableSet[noiseSigma ξ (Iic (s₀ : ℝ) ×ˢ univ)] A' ∧ A =ᵐ[P] A')
    {pcs : List (ℝ × ℝ × ℝ)} (hp : IsPieceList s₀ pcs) {g : Plane → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ ω in A, piecesIntegral (heightMeasure H 1 s₀ ω)
        (pcs.map fun p => (p.1, kernelFlow η d v ξ p.2.1 p.2.2 ω)) g ∂P =
      ∫⁻ ω in A, ∫⁻ x, (∫⁻ y, ENNReal.ofReal (heatKernel (piecesTime pcs) (y - x)) * g y)
        ∂(heightMeasure H 1 s₀ ω) ∂P := by
  have hwn := hξ.toIsWhiteNoise
  obtain ⟨hlen, hpos, hpw⟩ := hp
  rcases hlen with h1 | h2
  · obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 h1
    obtain ⟨hς, hs, hst⟩ := hpos p (by simp)
    have hT : piecesTime [p] = p.1 + (p.2.2 - p.2.1) := by simp [piecesTime]
    simp only [piecesIntegral, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    have hrep (ω : Ω) : ∫⁻ y, g y ∂heatJoin (heightMeasure H 1 (↑s₀) ω) p.1
        (kernelFlow η d v ξ p.2.1 p.2.2 ω) = ∫⁻ u, F1 p.1 g u ∂((heightMeasure H 1 s₀ ω).prod
          ((volume : Measure (Plane × Plane)).withDensity fun w => pieceK η d v ξ p.2.1 p.2.2 w ω)) :=
      lintegral_one _ _ _ hg
    simp_rw [hrep]
    rw [mean_core η hξ hd hv hdl hl hlt hH s₀.coe_nonneg hA hA' (volume : Measure (Plane × Plane))
      (K := pieceK η d v ξ p.2.1 p.2.2) (measurable_kernel η hwn hd hv hdl hst) (pieceK_aemeas η hξ hd hv hdl hst hs)
      (lintegral_kernel η hwn hd hv hdl hst) (measurable_F1 p.1 hg)]
    simp_rw [lintegral_mean_one hς (sub_pos.2 hst) hg, hT]
  · obtain ⟨p, q, rfl⟩ := List.length_eq_two.1 h2
    obtain ⟨hς₁, hs₁, hst₁⟩ := hpos p (by simp)
    obtain ⟨hς₂, hs₂, hst₂⟩ := hpos q (by simp)
    have hpq : p.2.2 ≤ q.2.1 := by simpa using hpw
    have hT : piecesTime [p, q] = p.1 + (p.2.2 - p.2.1) + q.1 + (q.2.2 - q.2.1) := by
      simp [piecesTime]
      ring
    simp only [piecesIntegral, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    have hK1 : Measurable (fun u : (Plane × Plane) × Ω => pieceK η d v ξ p.2.1 p.2.2 u.1 u.2) :=
      measurable_kernel η hwn hd hv hdl hst₁
    have hK2 : Measurable (fun u : (Plane × Plane) × Ω => pieceK η d v ξ q.2.1 q.2.2 u.1 u.2) :=
      measurable_kernel η hwn hd hv hdl hst₂
    have hK1' : Measurable (fun u : ((Plane × Plane) × (Plane × Plane)) × Ω =>
        pieceK η d v ξ p.2.1 p.2.2 u.1.1 u.2) := comp_fst_helper hK1
    have hK2' : Measurable (fun u : ((Plane × Plane) × (Plane × Plane)) × Ω =>
        pieceK η d v ξ q.2.1 q.2.2 u.1.2 u.2) := comp_snd_helper hK2
    have hK : Measurable (fun u : ((Plane × Plane) × (Plane × Plane)) × Ω =>
        pairK η d v ξ p q u.1 u.2) := hK1'.mul hK2'
    have hrep (ω : Ω) : ∫⁻ y, g y ∂heatJoin (heatJoin (heightMeasure H 1 (↑s₀) ω) p.1
        (kernelFlow η d v ξ p.2.1 p.2.2 ω)) q.1 (kernelFlow η d v ξ q.2.1 q.2.2 ω) =
        ∫⁻ u, F2 p.1 q.1 g u ∂((heightMeasure H 1 s₀ ω).prod
          (((volume : Measure (Plane × Plane)).prod volume).withDensity fun w => pairK η d v ξ p q w ω)) := by
      have hm1 : Measurable (fun z => pieceK η d v ξ p.2.1 p.2.2 z ω) := section_helper hK1 ω
      have hm2 : Measurable (fun z => pieceK η d v ξ q.2.1 q.2.2 z ω) := section_helper hK2 ω
      rw [lintegral_two _ _ _ _ _ hg, kernelFlow_eq, kernelFlow_eq, prod_withDensity hm1 hm2]
      rfl
    simp_rw [hrep]
    have hK₁ (w : (Plane × Plane) × (Plane × Plane)) :
        AEMeas (noiseSigma ξ (Ici (s₀ : ℝ) ×ˢ univ)) P (pairK η d v ξ p q w) :=
      (pieceK_aemeas η hξ hd hv hdl hst₁ hs₁ w.1).mul
        (pieceK_aemeas η hξ hd hv hdl hst₂ (hs₁.trans (hst₁.le.trans hpq)) w.2)
    have hκ (w : (Plane × Plane) × (Plane × Plane)) : ∫⁻ ω, pairK η d v ξ p q w ω ∂P =
        ENNReal.ofReal (heatKernel (p.2.2 - p.2.1) (w.1.2 - w.1.1)) *
          ENNReal.ofReal (heatKernel (q.2.2 - q.2.1) (w.2.2 - w.2.1)) := by
      have h := lintegral_mul_indep (f := pieceK η d v ξ p.2.1 p.2.2 w.1)
        (g := pieceK η d v ξ q.2.1 q.2.2 w.2) (Regional.noiseSigma_le hwn)
        (Regional.noiseSigma_le hwn) (Pullback.time_indep hwn p.2.2)
        ((kernel_aemeas η hξ hd hv hdl hst₁ w.1).mono
          (Regional.noiseSigma_mono (prod_mono (fun _ hx => hx.2) subset_rfl)))
        (pieceK_aemeas η hξ hd hv hdl hst₂ hpq w.2)
      exact h.trans (congrArg₂ _ (lintegral_kernel η hwn hd hv hdl hst₁ w.1)
        (lintegral_kernel η hwn hd hv hdl hst₂ w.2))
    have : SigmaFinite (volume : Measure (Plane × Plane)) := inferInstance
    have : SFinite ((volume : Measure (Plane × Plane)).prod (volume : Measure (Plane × Plane))) :=
      inferInstance
    rw [mean_core η hξ hd hv hdl hl hlt hH s₀.coe_nonneg hA hA'
      ((volume : Measure (Plane × Plane)).prod volume) (K := pairK η d v ξ p q) hK hK₁ hκ
      (measurable_F2 p.1 q.1 hg)]
    have hm := lintegral_mean_two hς₁ (sub_pos.2 hst₁) hς₂ (sub_pos.2 hst₂) hg
    rw [Measure.volume_eq_prod] at hm
    simp_rw [hm, hT]

/-- The mean identity against one kernel, for a general integrand. -/
theorem mean_one_fn (hξ : IsRegularWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hl : 0 < l) (hlt : l < ⊤)
    (hH : IsStationarySolution η d v ξ P H) {s₀ : ℝ≥0} {A : Set Ω} (hA : MeasurableSet A)
    (hA' : ∃ A' : Set Ω, MeasurableSet[noiseSigma ξ (Iic (s₀ : ℝ) ×ˢ univ)] A' ∧ A =ᵐ[P] A')
    {s t : ℝ} (hs : (s₀ : ℝ) ≤ s) (hst : s < t) {Fn : Plane × (Plane × Plane) → ℝ≥0∞}
    (hF : Measurable Fn) :
    ∫⁻ ω in A, ∫⁻ u, Fn u ∂((heightMeasure H 1 s₀ ω).prod (kernelFlow η d v ξ s t ω)) ∂P =
      ∫⁻ ω in A, ∫⁻ x, (∫⁻ w, ENNReal.ofReal (heatKernel (t - s) (w.2 - w.1)) * Fn (x, w))
        ∂(heightMeasure H 1 s₀ ω) ∂P := by
  have hwn := hξ.toIsWhiteNoise
  exact mean_core η hξ hd hv hdl hl hlt hH s₀.coe_nonneg hA hA' (volume : Measure (Plane × Plane))
    (K := pieceK η d v ξ s t) (measurable_kernel η hwn hd hv hdl hst)
    (pieceK_aemeas η hξ hd hv hdl hst hs) (lintegral_kernel η hwn hd hv hdl hst) hF

/-- The mean identity against two kernels, for a general integrand. -/
theorem mean_two_fn (hξ : IsRegularWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hl : 0 < l) (hlt : l < ⊤)
    (hH : IsStationarySolution η d v ξ P H) {s₀ : ℝ≥0} {A : Set Ω} (hA : MeasurableSet A)
    (hA' : ∃ A' : Set Ω, MeasurableSet[noiseSigma ξ (Iic (s₀ : ℝ) ×ˢ univ)] A' ∧ A =ᵐ[P] A')
    {p q : ℝ × ℝ × ℝ} (hs₁ : (s₀ : ℝ) ≤ p.2.1) (hst₁ : p.2.1 < p.2.2) (hpq : p.2.2 ≤ q.2.1)
    (hst₂ : q.2.1 < q.2.2) {Fn : Plane × ((Plane × Plane) × (Plane × Plane)) → ℝ≥0∞}
    (hF : Measurable Fn) :
    ∫⁻ ω in A, ∫⁻ u, Fn u ∂((heightMeasure H 1 s₀ ω).prod
        ((kernelFlow η d v ξ p.2.1 p.2.2 ω).prod (kernelFlow η d v ξ q.2.1 q.2.2 ω))) ∂P =
      ∫⁻ ω in A, ∫⁻ x, (∫⁻ w, ENNReal.ofReal (heatKernel (p.2.2 - p.2.1) (w.1.2 - w.1.1)) *
          ENNReal.ofReal (heatKernel (q.2.2 - q.2.1) (w.2.2 - w.2.1)) * Fn (x, w)
          ∂((volume : Measure (Plane × Plane)).prod volume))
        ∂(heightMeasure H 1 s₀ ω) ∂P := by
  have hwn := hξ.toIsWhiteNoise
  have hK1 : Measurable (fun u : (Plane × Plane) × Ω => pieceK η d v ξ p.2.1 p.2.2 u.1 u.2) :=
    measurable_kernel η hwn hd hv hdl hst₁
  have hK2 : Measurable (fun u : (Plane × Plane) × Ω => pieceK η d v ξ q.2.1 q.2.2 u.1 u.2) :=
    measurable_kernel η hwn hd hv hdl hst₂
  have hK1' : Measurable (fun u : ((Plane × Plane) × (Plane × Plane)) × Ω =>
      pieceK η d v ξ p.2.1 p.2.2 u.1.1 u.2) := comp_fst_helper hK1
  have hK2' : Measurable (fun u : ((Plane × Plane) × (Plane × Plane)) × Ω =>
      pieceK η d v ξ q.2.1 q.2.2 u.1.2 u.2) := comp_snd_helper hK2
  have hK : Measurable (fun u : ((Plane × Plane) × (Plane × Plane)) × Ω =>
      pairK η d v ξ p q u.1 u.2) := hK1'.mul hK2'
  have hrep (ω : Ω) : (kernelFlow η d v ξ p.2.1 p.2.2 ω).prod (kernelFlow η d v ξ q.2.1 q.2.2 ω) =
      ((volume : Measure (Plane × Plane)).prod volume).withDensity
        fun w => pairK η d v ξ p q w ω := by
    have hm1 : Measurable (fun z => pieceK η d v ξ p.2.1 p.2.2 z ω) := section_helper hK1 ω
    have hm2 : Measurable (fun z => pieceK η d v ξ q.2.1 q.2.2 z ω) := section_helper hK2 ω
    rw [kernelFlow_eq, kernelFlow_eq, prod_withDensity hm1 hm2]
    rfl
  simp_rw [hrep]
  have hK₁ (w : (Plane × Plane) × (Plane × Plane)) :
      AEMeas (noiseSigma ξ (Ici (s₀ : ℝ) ×ˢ univ)) P (pairK η d v ξ p q w) :=
    (pieceK_aemeas η hξ hd hv hdl hst₁ hs₁ w.1).mul
      (pieceK_aemeas η hξ hd hv hdl hst₂ (hs₁.trans (hst₁.le.trans hpq)) w.2)
  have hκ (w : (Plane × Plane) × (Plane × Plane)) : ∫⁻ ω, pairK η d v ξ p q w ω ∂P =
      ENNReal.ofReal (heatKernel (p.2.2 - p.2.1) (w.1.2 - w.1.1)) *
        ENNReal.ofReal (heatKernel (q.2.2 - q.2.1) (w.2.2 - w.2.1)) := by
    have h := lintegral_mul_indep (f := pieceK η d v ξ p.2.1 p.2.2 w.1)
      (g := pieceK η d v ξ q.2.1 q.2.2 w.2) (Regional.noiseSigma_le hwn)
      (Regional.noiseSigma_le hwn) (Pullback.time_indep hwn p.2.2)
      ((kernel_aemeas η hξ hd hv hdl hst₁ w.1).mono
        (Regional.noiseSigma_mono (prod_mono (fun _ hx => hx.2) subset_rfl)))
      (pieceK_aemeas η hξ hd hv hdl hst₂ hpq w.2)
    exact h.trans (congrArg₂ _ (lintegral_kernel η hwn hd hv hdl hst₁ w.1)
      (lintegral_kernel η hwn hd hv hdl hst₂ w.2))
  have : SigmaFinite (volume : Measure (Plane × Plane)) := inferInstance
  have : SFinite ((volume : Measure (Plane × Plane)).prod (volume : Measure (Plane × Plane))) :=
    inferInstance
  exact mean_core η hξ hd hv hdl hl hlt hH s₀.coe_nonneg hA hA'
    ((volume : Measure (Plane × Plane)).prod volume) (K := pairK η d v ξ p q) hK hK₁ hκ hF

end KPZ.SHF.PiecesProof
