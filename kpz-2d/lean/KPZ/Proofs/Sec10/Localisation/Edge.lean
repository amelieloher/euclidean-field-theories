module

public import KPZ.Proofs.Sec10.Localisation.ProductRemoval
public import KPZ.Defs.Sec09b.OneInterval
public import KPZ.Proofs.Sec10.Localisation.ConditionalTail
import KPZ.Proofs.Sec10.Localisation.BoxCentre
import KPZ.Proofs.Sec10.Localisation.Short
import KPZ.Proofs.Sec08.StationaryRemoval.Laws
import KPZ.Proofs.Closed.FoundationsStationaryInvariance
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Sec10.Stationary.BoxInput
import KPZ.Proofs.Sec10.Stationary.Profiles
import KPZ.Proofs.Closed.StationaryHeightBounds
import KPZ.Proofs.Sec10.Boxes
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! A uniform displacement estimate on a single interval, as in
Step 2 of the proof of Proposition 10.5. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.LocalisationProof

open Foundations

private theorem edge_removal_geometry {a a' t : ℝ} (ha : 0 ≤ a)
    (hgap : a + 2 ≤ a') (hat : a' ≤ t) :
    (Icc (-2) t \ ⋃ i : Fin 2, middleHalf (![a - 2, a' - 3 / 2] i) (![a + 2, a' + 1 / 2] i)) =ᵐ[volume]
      (Icc (-2) (a - 1) ∪ Icc (a + 1) (a' - 1) ∪ Icc a' t) := by
  have hUnion (f : Fin 2 → Set ℝ) : (⋃ i, f i) = f 0 ∪ f 1 := by
    ext x
    simp only [mem_iUnion, mem_union]
    exact ⟨fun ⟨i, hi⟩ => by fin_cases i <;> first | exact Or.inl hi | exact Or.inr hi,
      fun h => h.elim (fun h => ⟨0, h⟩) (fun h => ⟨1, h⟩)⟩
  rw [hUnion]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [show middleHalf (a - 2) (a + 2) = Icc (a - 1) (a + 1) by
        unfold middleHalf
        congr 1 <;> ring,
      show middleHalf (a' - 3 / 2) (a' + 1 / 2) = Icc (a' - 1) a' by
        unfold middleHalf
        congr 1 <;> ring]
  filter_upwards [(volume : Measure ℝ).ae_ne (a - 1), (volume : Measure ℝ).ae_ne (a + 1),
    (volume : Measure ℝ).ae_ne (a' - 1), (volume : Measure ℝ).ae_ne a'] with x h₁ h₂ h₃ h₄
  apply propext
  simp only [Set.mem_sdiff, mem_union, mem_Icc, not_or, not_and_or, not_le]
  constructor
  · rintro ⟨⟨hs, ht⟩, h₁, h₂⟩
    rcases h₁ with h | h
    · exact Or.inl (Or.inl ⟨hs, h.le⟩)
    rcases h₂ with h' | h'
    · exact Or.inl (Or.inr ⟨h.le, h'.le⟩)
    · exact Or.inr ⟨h'.le, ht⟩
  · rintro ((⟨hs, h⟩ | ⟨h, h'⟩) | ⟨h, ht⟩)
    · have hlt : x < a - 1 := lt_of_le_of_ne h h₁
      exact ⟨⟨hs, by linarith⟩, Or.inl hlt, Or.inl (by linarith)⟩
    · exact ⟨⟨by linarith, by linarith⟩,
        Or.inr (lt_of_le_of_ne h h₂.symm), Or.inl (lt_of_le_of_ne h' h₃)⟩
    · exact ⟨⟨by linarith, ht⟩, Or.inr (by linarith), Or.inr (lt_of_le_of_ne h h₄.symm)⟩

private theorem shifted_box_point {Ω : Type} [MeasurableSpace Ω] {η : Mollifier} {l : ℝ≥0∞}
    {d v a h r γ : ℝ} {ξ : NoiseSpace l → Ω → ℝ} (hr : 0 < r)
    (z : Plane) (ω : Ω) {X : ℝ≥0∞}
    (hX : (⨆ u : Plane, ⨆ w : Plane, ENNReal.ofReal
      (|twoEndedHeight η d v ξ a (a + h) (r • u + z) (r • w + z) ω - γ * h| /
        (1 + ‖u‖ + ‖w‖) ^ (9 / 10 : ℝ))) ≤ X) (hfin : X ≠ ⊤) (x y : Plane) :
    |twoEndedHeight η d v ξ a (a + h) x y ω - γ * h| ≤ X.toReal *
      (1 + (‖x - z‖ + ‖y - z‖) / r) ^ (9 / 10 : ℝ) := by
  let u := r⁻¹ • (x - z)
  let w := r⁻¹ • (y - z)
  have hu : r • u + z = x := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_add_cancel]
  have hw : r • w + z = y := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_add_cancel]
  have hn (p : Plane) : ‖r⁻¹ • (p - z)‖ = ‖p - z‖ / r := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), div_eq_inv_mul]
  have hpt := ENNReal.toReal_mono hfin
    ((le_iSup_of_le u (le_iSup (fun w : Plane => ENNReal.ofReal
      (|twoEndedHeight η d v ξ a (a + h) (r • u + z) (r • w + z) ω - γ * h| /
        (1 + ‖u‖ + ‖w‖) ^ (9 / 10 : ℝ))) w)).trans hX)
  have hp : 0 < (1 + ‖u‖ + ‖w‖) ^ (9 / 10 : ℝ) := by positivity
  rw [ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) hp.le)] at hpt
  have he := (div_le_iff₀ hp).1 hpt
  simpa only [hu, hw, u, w, hn, add_div, add_assoc] using he

private theorem perturbation_moment {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Θ : Ω → ℝ} {p C₁ C₂ : ℝ} (hp : 1 ≤ p)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hX : MemLp X (ENNReal.ofReal p) P) (hΘ : MemLp Θ (ENNReal.ofReal p) P)
    (hnX : lpNorm X (ENNReal.ofReal p) P ≤ C₁) (hnΘ : lpNorm Θ (ENNReal.ofReal p) P ≤ C₂)
    (hX₀ : ∀ ω, 0 ≤ X ω) (hΘ₀ : ∀ ω, 0 ≤ Θ ω) :
    let Z := fun ω => 1 + 3 * X ω + 3 * Θ ω
    AEMeasurable Z P ∧
      (∫⁻ ω, ENNReal.ofReal ((4096 * Z ω) ^ p) ∂P) ≤
        ENNReal.ofReal ((4096 * (1 + 3 * C₁ + 3 * C₂)) ^ p) := by
  intro Z
  let Y := (4096 : ℝ) • Z
  let C := 4096 * (1 + 3 * C₁ + 3 * C₂)
  have h₀ : 0 < p := zero_lt_one.trans_le hp
  have hp' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have hZ : MemLp Z (ENNReal.ofReal p) P :=
    ((memLp_const (1 : ℝ)).add (hX.const_smul (3 : ℝ))).add (hΘ.const_smul (3 : ℝ))
  have hY : MemLp Y (ENNReal.ofReal p) P := hZ.const_smul (4096 : ℝ)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hnorm : lpNorm Y (ENNReal.ofReal p) P ≤ C := by
    change lpNorm ((4096 : ℝ) • (((fun _ : Ω => (1 : ℝ)) + (3 : ℝ) • X) + (3 : ℝ) • Θ))
      (ENNReal.ofReal p) P ≤ C
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4096)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hm₁ : MemLp (fun _ : Ω => (1 : ℝ)) (ENNReal.ofReal p) P := memLp_const _
    refine (lpNorm_add_le (hm₁.add (hX.const_smul (3 : ℝ))) hp').trans ?_
    have hsum := lpNorm_add_le hm₁ (g := (3 : ℝ) • X) hp'
    rw [lpNorm_const (ENNReal.ofReal_pos.2 h₀).ne' (IsProbabilityMeasure.ne_zero P), lpNorm_const_smul, coe_nnnorm, norm_one, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      at hsum
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, Real.one_rpow, one_mul] at hsum
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    linarith only [hsum, hnX, hnΘ]
  have h := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hnorm) h₀.le
  rw [ofReal_lpNorm hY, eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 h₀).ne'
    ENNReal.ofReal_ne_top hY.aestronglyMeasurable, ENNReal.toReal_ofReal h₀.le, ← ENNReal.rpow_mul,
    one_div, inv_mul_cancel₀ h₀.ne', ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg hC h₀.le] at h
  have he (ω : Ω) : ‖Y ω‖ₑ ^ p = ENNReal.ofReal ((4096 * Z ω) ^ p) := by
    simp only [Y, Pi.smul_apply, smul_eq_mul, Real.enorm_eq_ofReal_abs]
    have hnn : 0 ≤ 4096 * Z ω := by
      have := hX₀ ω
      have := hΘ₀ ω
      dsimp only [Z]
      positivity
    rw [abs_of_nonneg hnn, ENNReal.ofReal_rpow_of_nonneg hnn h₀.le]
  exact ⟨hZ.aemeasurable, by simpa only [he, C] using h⟩

private theorem flow_spatial_profile {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {μ : Measure Height} [IsProbabilityMeasure μ] (hμ : IsStationaryLaw η d v l μ)
    {s t : ℝ} (hst : s < t) (z : Plane) {r p A C : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hA : 0 < A) (hC : 0 ≤ C)
    (hf : MemLp (fun q : Height × Ω => KPZ.StationaryProof.heightSup id
      (KPZ.StationaryProof.heightWeight r z) z q.1) (ENNReal.ofReal p) (μ.prod P))
    (hF : eLpNorm (fun q : Height × Ω => KPZ.StationaryProof.heightSup id
      (KPZ.StationaryProof.heightWeight r z) z q.1) (ENNReal.ofReal p) (μ.prod P) ≤ ENNReal.ofReal (A * C)) :
    let ζ : NoiseSpace l → Height × Ω → ℝ := fun f q => ξ f q.2
    let V : Height × Ω → Height := fun q => flow η d v ζ s t q.1 q
    ∃ X : Height × Ω → ℝ, (∀ ω, 0 ≤ X ω) ∧ MemLp X (ENNReal.ofReal p) (μ.prod P) ∧
      lpNorm X (ENNReal.ofReal p) (μ.prod P) ≤ C ∧
      ∀ᵐ ω ∂(μ.prod P), ∀ x : Plane, |smoothedHeight 1 (V ω) x - smoothedHeight 1 (V ω) z| ≤
        A * X ω * (1 + ‖x - z‖ / r) ^ (9 / 10 : ℝ) := by
  intro ζ V
  let Q := μ.prod P
  let U := center l ∘ V
  let F := KPZ.StationaryProof.heightSup id (KPZ.StationaryProof.heightWeight r z) z
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hζ := Foundations.StationaryProof.product_noise hξ μ
  have hV : Measurable V := Foundations.StationaryProof.measurable_random_flow hd hv hdl
    hζ hst.le measurable_fst
  have hU : Measurable U := (Foundations.StationaryProof.measurable_center hl hlt).comp hV
  have hfst : MeasurePreserving (Prod.fst : Height × Ω → Height) Q μ := measurePreserving_fst
  have hUlaw : Q.map U = μ := (stationaryInvariance η d v l hd hv hdl hlt μ hμ).1
    _ Q ζ hζ s Prod.fst measurable_fst hfst.map_eq (Foundations.StationaryProof.product_indep hξ μ _)
    t hst
  have hμper := hμ.2.1.mono fun _ h => h.1
  have hFm : AEMeasurable F μ := by
    simpa only [Function.comp_id] using KPZ.StationaryProof.aemeasurable_heightSup
      measurable_id hl hlt hμper continuous_id (KPZ.StationaryProof.continuous_heightWeight r z)
      (fun x => zero_lt_one.trans_le (KPZ.StationaryProof.heightWeight_one_le hr z x)) z
  have hn : eLpNorm (F ∘ U) (ENNReal.ofReal p) Q =
      eLpNorm (F ∘ (Prod.fst : Height × Ω → Height)) (ENNReal.ofReal p) Q := by
    rw [eLpNorm_comp_measurePreserving hFm.aestronglyMeasurable ⟨hU, hUlaw⟩,
      eLpNorm_comp_measurePreserving hFm.aestronglyMeasurable hfst]
  obtain ⟨hm, hnorm, hfin⟩ := KPZ.StationaryProof.box_to_normalized hA hp hC
    (hn.trans_lt hf.eLpNorm_lt_top) (hn.trans_le hF)
  refine ⟨fun ω => (F (U ω)).toReal / A, fun _ => div_nonneg ENNReal.toReal_nonneg hA.le,
    hm, hnorm, ?_⟩
  have hper : ∀ᵐ q ∂Q, IsPeriodic l (V q) := by
    filter_upwards [hfst.quasiMeasurePreserving.ae hμper,
      (flowBasic η d v l hd hv hdl hlt _ Q ζ hζ s t hst.le).2.2.1] with q hq hω
    exact (hω _ hq).1
  filter_upwards [hper, hfin] with ω hpω hω
  obtain ⟨B, hB⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := V ω) hpω
  have hcent (x : Plane) : smoothedHeight 1 (U ω) x =
      smoothedHeight 1 (V ω) x - cellMean l (V ω) := KPZ.StationaryProof.stationary_smooth_center
    (l := l) (fun x => (le_abs_self _).trans (hB x)) one_pos x
  intro x
  have hf' := KPZ.StationaryProof.heightSup_point
    (x := id) (w := KPZ.StationaryProof.heightWeight r z)
    (fun x => zero_lt_one.trans_le (KPZ.StationaryProof.heightWeight_one_le hr z x))
    z (U ω) hω x
  simp only [id_eq, hcent, sub_sub_sub_cancel_right] at hf'
  rw [mul_div_cancel₀ _ hA.ne']
  exact hf'

/-- The probability in (10.12) for the stationary path started at time
minus two. -/
public theorem stationary_edge_tail (η : Mollifier) (Cw : ℝ) (hw₁ : 1 ≤ Cw) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ q : ℝ, 1 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (l : ℝ≥0∞), 8 ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
      (ξl : NoiseSpace l → Ωl → ℝ), IsRegularWhiteNoise l ξl Pl →
    ∀ (d v : ℝ), TwoSidedWindow Cw d v →
    ∀ (μ : Measure Height) [IsProbabilityMeasure μ], IsStationaryLaw η d v l μ →
    ∀ (a a' t b : ℝ), 0 ≤ a → a + 2 ≤ a' → a' ≤ t → 1 ≤ b →
    K * growthRadius η d v P ξ (a' - a) ≤ l.toReal →
    ∀ (y z : Plane) (κ : Kernel Height (Plane × Plane)) [IsMarkovKernel κ],
      (∀ h : Height, IsPeriodic l h → κ h = (maximiser (t + b + 2) h y).prod (Measure.dirac y)) →
      ∀ D : ℝ, 0 < D →
        let Q := μ.prod Pl
        let ζ : NoiseSpace l → Height × Ωl → ℝ := fun f w => ξl f w.2
        let ν := κ.comap (Prod.fst : Height × Ωl → Height) measurable_fst
        let r := growthRadius η d v P ξ (a' - a)
        sampledLaw η d v Q ζ (Icc (-2) t) (-2) (t + b) ν
          {w | D * r < ‖w.2 a - w.2 a'‖ ∧ ‖w.2 a' - z‖ ≤ r} ≤ ENNReal.ofReal (C * D ^ (-q)) := by
  obtain ⟨K₁, hK₁, hheight⟩ := stationaryHeightBounds η Cw hw₁
  obtain ⟨K₂, hK₂, hbox⟩ := periodicBoxBounds η Cw hw₁
  obtain ⟨C₀, hC₀, hrem⟩ := product_removal η Cw hw₁ 2
  refine ⟨max K₁ K₂, hK₁.trans (le_max_left _ _), ?_⟩
  intro q hq
  let p := 4 * q
  have hp : 1 ≤ p := by dsimp only [p]; linarith
  have hp₀ := zero_lt_one.trans_le hp
  obtain ⟨C₁, hC₁, hheight⟩ := hheight p hp
  obtain ⟨C₂, hC₂, hbox⟩ := hbox (9 / 10) p (by norm_num) hp
  let B := (4096 * (1 + 3 * C₁ + 3 * C₂)) ^ p
  let B₀ := 2 * (32 * p) ^ p + B
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hB₀ : 0 < B₀ := by dsimp only [B₀]; positivity
  refine ⟨C₀ * B₀ ^ (1 / 4 : ℝ), by positivity, ?_⟩
  intro l hl₈ hlt Ω _ P _ ξ hξ Ωl _ Pl _ ξl hξl d v hw μ _ hμ a a' t b ha hgap hat hb
    hside y z κ hκ hκeq D hD Q ζ ν r
  let h := a' - a
  let A := twoEndedGrowthSize η d v P ξ h
  let γ := velocity η d v P ξ
  have hh : 2 ≤ h := by dsimp only [h]; linarith
  have hhh : a + h = a' := by dsimp only [h]; ring
  have hA : 1 ≤ A := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hA₀ := zero_lt_one.trans_le hA
  have hr : 0 < r := Real.sqrt_pos.2 (mul_pos (by linarith) hA₀)
  have hrA : h * A ≤ r ^ 2 := (Real.sq_sqrt (mul_nonneg (show 0 ≤ h by linarith) hA₀.le)).ge
  have hs₁ := (mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) hr.le).trans hside
  have hs₂ := (mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) hr.le).trans hside
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_ofReal (hw.d_le_one.trans
    (by norm_num : (1 : ℝ) ≤ 8))).trans (by simpa using hl₈)
  have hζ : IsRegularWhiteNoise l ζ Q := Foundations.StationaryProof.product_noise hξl μ
  have hfst : MeasurePreserving (Prod.fst : Height × Ωl → Height) Q μ := measurePreserving_fst
  have hper := hfst.quasiMeasurePreserving.ae (hμ.2.1.mono fun _ h => h.1)
  have hνeq : ∀ᵐ w ∂Q, ν w = (maximiser (t + b - (-2)) (w : Height × Ωl).1 y).prod (Measure.dirac y) :=
    hper.mono fun w hw => by simpa only [ν, Kernel.comap_apply, sub_neg_eq_add] using hκeq w.1 hw
  obtain ⟨hX, hXn⟩ := (hheight l hl₈ hlt Ω P ξ hξ _ Q ζ hζ d v hw μ hμ Prod.fst
    measurable_fst hfst.map_eq (Foundations.StationaryProof.product_indep hξl μ _) z).1 h hh hs₁
  obtain ⟨X, hXp, hXm, hXnorm, hXpoint⟩ := flow_spatial_profile (A := A) (C := C₁) hξl hw.d_pos hw.v_pos.le hdl hlt hμ
    (show (-2 : ℝ) < a - 1 by linarith) z hr hp₀ hA₀ hC₁.le hX
    (by simpa only [KPZ.StationaryProof.heightSup, KPZ.StationaryProof.heightWeight, id_eq, mul_comm C₁] using hXn)
  let F (z : Plane) (ω : Height × Ωl) := ⨆ x : Plane, ⨆ y : Plane, ENNReal.ofReal
    (|twoEndedHeight η d v ζ a (a + h) (r • x + z) (r • y + z) ω - γ * h| /
      (1 + ‖x‖ + ‖y‖) ^ (9 / 10 : ℝ))
  have hFn : eLpNorm (F 0) (ENNReal.ofReal p) Q ≤ ENNReal.ofReal (A * C₂) := by
    have := (hbox l hl₈ hlt Ω P ξ hξ _ Q ζ hζ d v hw a h hh hs₂).2
    simpa only [F, add_zero, mul_comm C₂] using this
  have hEq : eLpNorm (F z) (ENNReal.ofReal p) Q = eLpNorm (F 0) (ENNReal.ofReal p) Q :=
    (translated_box_norm (η := η) (s := a) (r := r) (b := γ * h) hζ.toIsWhiteNoise
      hw.d_pos hw.v_pos.le hdl hh (by norm_num : (0 : ℝ) < 9 / 10) hp₀ z).2
  have hFn' := hEq.trans_le hFn
  let Θ (ω : Height × Ωl) := (F z ω).toReal / A
  obtain ⟨hΘ, hΘnorm, hFfin⟩ := KPZ.StationaryProof.box_to_normalized hA₀ hp₀ hC₂.le
    (hFn'.trans_lt ENNReal.ofReal_lt_top) hFn'
  have hΘp (ω : Height × Ωl) : 0 ≤ Θ ω := div_nonneg ENNReal.toReal_nonneg hA₀.le
  let Z (ω : Height × Ωl) := 1 + 3 * X ω + 3 * Θ ω
  have hZp (ω : Height × Ωl) : 0 ≤ Z ω := by
    have := hXp ω
    have := hΘp ω
    dsimp only [Z]
    positivity
  obtain ⟨hZm, hZmom⟩ := perturbation_moment hp hC₁.le hC₂.le hXm hΘ hXnorm hΘnorm hXp hΘp
  let V (ω : Height × Ωl) := flow η d v ζ (-2) (a - 1) ω.1 ω
  have hpert : ∀ᵐ ω ∂Q, 1 ≤ Z ω ∧ ∃ c : ℝ, ∀ x y' : Plane, ‖y' - z‖ ≤ r →
      |smoothedHeight 1 (V ω) x + twoEndedHeight η d v ζ a a' x y' ω - c| ≤
        A * Z ω * (1 + ‖y' - x‖ / r) ^ (9 / 10 : ℝ) := by
    filter_upwards [hXpoint, hFfin] with ω hXω hFω
    refine ⟨by dsimp only [Z]; linarith [hXp ω, hΘp ω],
      smoothedHeight 1 (V ω) z + γ * h, fun x y' hy' => ?_⟩
    rw [show ∀ x y a b : ℝ, x + y - (a + b) = (x - a) + (y - b) from fun _ _ _ _ => by ring]
    have hb' := shifted_box_point hr z ω (X := F z ω) le_rfl hFω x y'
    rw [hhh] at hb'
    have hΘeq : A * Θ ω = (F z ω).toReal := mul_div_cancel₀ _ hA₀.ne'
    exact combine_perturbations hA₀.le (hXp ω) (hΘp ω) hr hy' (hXω x) (hΘeq ▸ hb')
  let J := Icc (-2) (a - 1) ∪ Icc (a + 1) (a' - 1) ∪ Icc a' t
  have hJ : MeasurableSet J := (measurableSet_Icc.union measurableSet_Icc).union measurableSet_Icc
  have hmass : ∀ᵐ ω ∂Q, mass η d v ζ J (-2) (t + b) ν ω ≠ 0 ∧
      mass η d v ζ J (-2) (t + b) ν ω ≠ ⊤ := by
    simpa only [mass_eq_pathMass] using
      StationaryRemovalProof.mass_positive_finite_product hξl hw.d_pos hw.v_pos.le hdl μ κ
        hJ (-2) (t + b) (G := 1) measurable_one (fun _ => zero_lt_one) (fun _ => le_rfl)
  have hcond := conditional_removed_edge hlt hζ hw.d_pos hw.v_pos.le hdl
    (show (-2 : ℝ) < a - 1 by linarith) hgap hat (show 0 < b by linarith)
    hr hA hrA hp₀ hD y z measurable_fst hper ν hνeq hZm hZp hB hZmom hpert hmass
  let E : Set Path := {X | D * r < ‖X a - X a'‖ ∧ ‖X a' - z‖ ≤ r}
  have hE : MeasurableSet E := (measurableSet_lt measurable_const
    (((ContinuousMap.measurable_eval a).sub (ContinuousMap.measurable_eval a')).norm)).inter
      (measurableSet_le ((ContinuousMap.measurable_eval a').sub_const z).norm measurable_const)
  let aL : Fin 2 → ℝ := ![a - 2, a' - 3 / 2]
  let aR : Fin 2 → ℝ := ![a + 2, a' + 1 / 2]
  have hgeom (i : Fin 2) : -2 ≤ aL i ∧ aL i < aR i ∧ aR i ≤ t + b ∧ aR i - aL i ≤ 4 := by
    fin_cases i
    · change -2 ≤ a - 2 ∧ a - 2 < a + 2 ∧ a + 2 ≤ t + b ∧ (a + 2) - (a - 2) ≤ 4
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · change -2 ≤ a' - 3 / 2 ∧ a' - 3 / 2 < a' + 1 / 2 ∧ a' + 1 / 2 ≤ t + b ∧
        (a' + 1 / 2) - (a' - 3 / 2) ≤ 4
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hle := hrem hξl hw hl₈ hdl μ κ (I := Icc (-2) t) (s := -2) (u := t + b)
    (by linarith) measurableSet_Icc (Metric.isBounded_Icc _ _) aL aR hgeom E hE
  have he := sampled_active_congr (η := η) (P := Q) (ξ := ζ)
    hw.d_pos hw.v_pos.le ((ENNReal.ofReal_pos.2 hw.d_pos).trans_le hdl)
    (measurableSet_Icc.diff (MeasurableSet.iUnion fun _ => measurableSet_Icc)) hJ
    (edge_removal_geometry ha hgap hat) (-2) (t + b) ν
  change sampledLaw η d v Q ζ (Icc (-2) t) (-2) (t + b) ν (Prod.snd ⁻¹' E) ≤
    ENNReal.ofReal C₀ * sampledLaw η d v Q ζ
      (Icc (-2) t \ ⋃ i, middleHalf (aL i) (aR i)) (-2) (t + b) ν (Prod.snd ⁻¹' E) ^
        ((2 : ℝ)⁻¹ ^ (2 : ℕ)) at hle
  change sampledLaw η d v Q ζ (Icc (-2) t \ ⋃ i, middleHalf (aL i) (aR i)) (-2) (t + b) ν =
    sampledLaw η d v Q ζ J (-2) (t + b) ν at he
  rw [he] at hle
  refine hle.trans ((mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hcond (by positivity)) zero_le).trans_eq ?_)
  rw [show (2 : ℝ)⁻¹ ^ (2 : ℕ) = 1 / 4 by norm_num,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 4),
    Real.mul_rpow hB₀.le (Real.rpow_nonneg hD.le _), ← Real.rpow_mul hD.le,
    show -p * (1 / 4) = -q by dsimp only [p]; ring, ← ENNReal.ofReal_mul hC₀.le]
  congr 1
  ring

end KPZ.LocalisationProof
