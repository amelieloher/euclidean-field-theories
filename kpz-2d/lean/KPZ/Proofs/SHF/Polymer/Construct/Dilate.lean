module

public import KPZ.Defs.SHF.Polymer
public import KPZ.Defs.SHF.LimitPoint
import KPZ.Proofs.SHF.Scaling

/-!
# The polymer of a dilated flow, for every smoothing time

Source: `paper-shf/sections/07-polymer.tex:126-128` (proof of Theorem E(d)): "the definition
(e.flow.gaps) shows that the same holds for the measures with gaps, with the times and the gap `ς`
divided by `R_*²`" (applied to the polymer of a θ-limit point `dilate R Z₀`).

For `R > 0` and a random flow `Z₀`:
* `gapIntegral_dilate`: `N^ς` of `dilate R Z₀` with the smoothing time `R² b`, the times `R² t'`
  and the test `ψ(R⁻¹ ·)` is `R⁻²` times `N^{ς/R²}` of `Z₀` with `b`, `t'` and `ψ`;
* `stretchPath`: `X ↦ (s ↦ R X_{s/R²})`, from `C([b, T-b], ℝ²)` to `C([R²b, R²T-R²b], ℝ²)`;
* `isPolymerOf_dilate`: the image under `stretchPath` of a polymer of `Z₀` at `(b, T)` is a
  polymer of `dilate R Z₀` at `(R² b, R² T)`.

`dilate_piece`, `gapPieces_dilate` and `gapPositions_smul` are copied from
`TheoremE/Scaling.lean` (smoothing time `1`), whose `gapIntegral_dilate` is the case
`b = 1` of the one here.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

namespace KPZ.SHF.PolymerConstruct

variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
/-- The times of a gap piece of `gapPieces`. -/
theorem dilate_piece (Z₀ : Flow Ω) {R : ℝ} (hR : 0 < R) {m : ℕ} (t' : Fin (m + 2) → ℝ)
    (ς : ℝ) (i : Fin (m + 1)) (ω : Ω) :
    dilate R Z₀ (if i = 0 then R ^ 2 * t' 0 else R ^ 2 * t' i.castSucc + ς)
        (R ^ 2 * t' i.succ) ω =
      ENNReal.ofReal (R ^ 2) •
        (Z₀ (if i = 0 then t' 0 else t' i.castSucc + ς / R ^ 2) (t' i.succ) ω).map
          (fun z : Plane × Plane => R • z) := by
  have hR2 : R ^ 2 ≠ 0 := by positivity
  unfold dilate
  congr 3
  · split_ifs <;> field_simp
  · field_simp

/-- The pieces of the flow with gaps of a dilated flow. -/
theorem gapPieces_dilate {Z₀ : Flow Ω} (hZ : IsRandomFlow Z₀) {R : ℝ} (hR : 0 < R)
    {ς : ℝ} {m : ℕ} (t' : Fin (m + 2) → ℝ)
    (hlt : ∀ i : Fin (m + 1), (if i = 0 then t' 0 else t' i.castSucc + ς / R ^ 2) < t' i.succ)
    (ω : Ω) :
    gapPieces (dilate R Z₀) ς (fun i => R ^ 2 * t' i) ω =
      ENNReal.ofReal (R ^ 2) ^ (m + 1) •
        (gapPieces Z₀ (ς / R ^ 2) t' ω).map (fun z => R • z) := by
  set μ : Fin (m + 1) → Measure (Plane × Plane) := fun i =>
    Z₀ (if i = 0 then t' 0 else t' i.castSucc + ς / R ^ 2) (t' i.succ) ω with hμ
  have hσ : ∀ i, SigmaFinite (μ i) := fun i => by
    have := hZ.locallyFinite _ _ (hlt i) ω
    infer_instance
  have hemb : MeasurableEmbedding (fun z : Plane × Plane => R • z) :=
    measurableEmbedding_const_smul₀ hR.ne'
  have hσ' : ∀ i, SigmaFinite (ENNReal.ofReal (R ^ 2) • (μ i).map (fun z => R • z)) := by
    intro i
    have := hemb.sigmaFinite_map (μ := μ i)
    have : ENNReal.ofReal (R ^ 2) • (μ i).map (fun z : Plane × Plane => R • z) =
        (Real.toNNReal (R ^ 2)) • (μ i).map (fun z : Plane × Plane => R • z) := rfl
    rw [this]
    infer_instance
  have hpieces : gapPieces (dilate R Z₀) ς (fun i => R ^ 2 * t' i) ω =
      Measure.pi fun i => ENNReal.ofReal (R ^ 2) • (μ i).map (fun z => R • z) := by
    unfold gapPieces
    congr 1
    funext i
    have := dilate_piece Z₀ hR t' ς i ω
    simp only at this ⊢
    convert this using 2
  rw [hpieces]
  refine Measure.pi_eq fun s hs => ?_
  have hpre : (fun z : Fin (m + 1) → Plane × Plane => R • z) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i => (fun z : Plane × Plane => R • z) ⁻¹' s i := by
    ext z
    simp
  have hmeas : Measurable fun z : Fin (m + 1) → Plane × Plane => R • z :=
    measurable_const_smul R
  rw [Measure.smul_apply, Measure.map_apply hmeas (MeasurableSet.univ_pi hs), hpre]
  unfold gapPieces
  rw [show (Measure.pi fun i : Fin (m + 1) =>
      Z₀ (if i = 0 then t' 0 else t' i.castSucc + ς / R ^ 2) (t' i.succ) ω) = Measure.pi μ from rfl,
    Measure.pi_pi, smul_eq_mul]
  simp_rw [Measure.smul_apply, Measure.map_apply hemb.measurable (hs _), smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

omit [MeasurableSpace Ω] in
/-- The positions of a dilated configuration. -/
theorem gapPositions_smul {m : ℕ} (R : ℝ) (z : Fin (m + 1) → Plane × Plane) :
    gapPositions (R • z) = R • gapPositions z := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [gapPositions]
  · simp [gapPositions]

/-- **`N^ς` of a dilated flow**, for the smoothing time `R² b`. -/
theorem gapIntegral_dilate {Z₀ : Flow Ω} (hZ : IsRandomFlow Z₀) {R : ℝ} (hR : 0 < R) (b : ℝ)
    {ς : ℝ} {m : ℕ} (t' : Fin (m + 2) → ℝ)
    (hlt : ∀ i : Fin (m + 1), (if i = 0 then t' 0 else t' i.castSucc + ς / R ^ 2) < t' i.succ)
    (ψ : (Fin (m + 2) → Plane) → ℝ) (ω : Ω) :
    gapIntegral (dilate R Z₀) (R ^ 2 * b) ς (fun i => R ^ 2 * t' i) (fun x => ψ (R⁻¹ • x)) ω =
      (R ^ 2)⁻¹ * gapIntegral Z₀ b (ς / R ^ 2) t' ψ ω := by
  have hR0 : R ≠ 0 := hR.ne'
  have hR2 : 0 < R ^ 2 := by positivity
  have hemb : MeasurableEmbedding (fun z : Fin (m + 1) → Plane × Plane => R • z) :=
    measurableEmbedding_const_smul₀ hR0
  unfold gapIntegral
  rw [gapPieces_dilate hZ hR t' hlt ω, integral_smul_measure, hemb.integral_map]
  have hpt : ∀ z : Fin (m + 1) → Plane × Plane,
      heatKernel (R ^ 2 * b) (gapPositions (R • z) 0) * ψ (R⁻¹ • gapPositions (R • z)) *
          heatKernel (R ^ 2 * b) (gapPositions (R • z) (Fin.last (m + 1))) *
          ∏ i : Fin m, heatKernel ς (((R • z) i.succ).1 - ((R • z) i.castSucc).2) =
        ((R ^ 2)⁻¹) ^ (m + 2) *
          (heatKernel b (gapPositions z 0) * ψ (gapPositions z) *
            heatKernel b (gapPositions z (Fin.last (m + 1))) *
            ∏ i : Fin m, heatKernel (ς / R ^ 2) ((z i.succ).1 - (z i.castSucc).2)) := by
    intro z
    rw [gapPositions_smul, smul_smul, inv_mul_cancel₀ hR0, one_smul]
    have h1 : ∀ x : Plane, heatKernel (R ^ 2 * b) (R • x) = (R ^ 2)⁻¹ * heatKernel b x :=
      fun x => heatKernel_sq_mul_smul hR0 b x
    have h2 : ∀ x : Plane, heatKernel ς (R • x) = (R ^ 2)⁻¹ * heatKernel (ς / R ^ 2) x := by
      intro x
      have := heatKernel_sq_mul_smul hR0 (ς / R ^ 2) x
      rwa [mul_div_cancel₀ _ hR2.ne'] at this
    simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, ← smul_sub, h2, h1]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  simp_rw [hpt]
  rw [integral_const_mul, smul_eq_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR2.le,
    ← mul_assoc]
  have hc : (R ^ 2) ^ (m + 1) * ((R ^ 2)⁻¹) ^ (m + 2) = (R ^ 2)⁻¹ := by
    rw [inv_pow, pow_succ (R ^ 2) (m + 1), mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hR2.ne'), one_mul]
  rw [hc]

/-- The ratio `N^ς(ψ)/N^ς(1)` of a dilated flow, for the smoothing time `R² b`. -/
theorem gapRatio_dilate {Z₀ : Flow Ω} (hZ : IsRandomFlow Z₀) {R : ℝ} (hR : 0 < R) (b : ℝ)
    {ς : ℝ} {m : ℕ} (t' : Fin (m + 2) → ℝ)
    (hlt : ∀ i : Fin (m + 1), (if i = 0 then t' 0 else t' i.castSucc + ς / R ^ 2) < t' i.succ)
    (ψ : (Fin (m + 2) → Plane) → ℝ) (ω : Ω) :
    gapIntegral (dilate R Z₀) (R ^ 2 * b) ς (fun i => R ^ 2 * t' i) (fun x => ψ (R⁻¹ • x)) ω /
        gapIntegral (dilate R Z₀) (R ^ 2 * b) ς (fun i => R ^ 2 * t' i) (fun _ => 1) ω =
      gapIntegral Z₀ b (ς / R ^ 2) t' ψ ω / gapIntegral Z₀ b (ς / R ^ 2) t' (fun _ => 1) ω := by
  have h1 := gapIntegral_dilate hZ hR b t' hlt ψ ω
  have h2 := gapIntegral_dilate hZ hR b t' hlt (fun _ => 1) ω
  rw [h1, h2, mul_div_mul_left _ _ (inv_ne_zero (by positivity))]

/-! ### Stretching the paths -/

section stretch

variable {R b T : ℝ}

/-- The projection commutes with the division by `R²`. -/
theorem projIcc_div {R b T : ℝ} (hR : 0 < R) (h : b ≤ T - b)
    (h₂ : R ^ 2 * b ≤ R ^ 2 * T - R ^ 2 * b) (s : ℝ) :
    projIcc b (T - b) h ((projIcc (R ^ 2 * b) (R ^ 2 * T - R ^ 2 * b) h₂ s : ℝ) / R ^ 2) =
      projIcc b (T - b) h (s / R ^ 2) := by
  have hR2 : 0 < R ^ 2 := by positivity
  have hs := (projIcc (R ^ 2 * b) (R ^ 2 * T - R ^ 2 * b) h₂ s).2
  have hmem : (projIcc (R ^ 2 * b) (R ^ 2 * T - R ^ 2 * b) h₂ s : ℝ) / R ^ 2 ∈ Icc b (T - b) := by
    constructor
    · rw [le_div_iff₀ hR2]
      linarith [hs.1]
    · rw [div_le_iff₀ hR2]
      linarith [hs.2]
  rw [projIcc_of_mem h hmem]
  apply Subtype.ext
  simp only [coe_projIcc]
  rw [div_eq_inv_mul, div_eq_inv_mul, mul_max_of_nonneg _ _ (inv_nonneg.2 hR2.le),
    mul_min_of_nonneg _ _ (inv_nonneg.2 hR2.le)]
  have e1 : (R ^ 2)⁻¹ * (R ^ 2 * b) = b := by field_simp
  have e2 : (R ^ 2)⁻¹ * (R ^ 2 * T - R ^ 2 * b) = T - b := by field_simp
  rw [e1, e2]

/-- The time change `s ↦ s/R²` from `[R²b, R²T-R²b]` to `[b, T-b]` (projected). -/
def stretchTime (R b T : ℝ) (h : b ≤ T - b) :
    C(Icc (R ^ 2 * b) (R ^ 2 * T - R ^ 2 * b), Icc b (T - b)) :=
  ⟨fun s => projIcc b (T - b) h ((s : ℝ) / R ^ 2),
    continuous_projIcc.comp (continuous_subtype_val.div_const _)⟩

/-- `X ↦ (s ↦ R X_{s/R²})`. -/
def stretchPath (R b T : ℝ) (h : b ≤ T - b) (X : PathOn b (T - b)) :
    PathOn (R ^ 2 * b) (R ^ 2 * T - R ^ 2 * b) :=
  R • X.comp (stretchTime R b T h)

theorem continuous_stretchPath (R b T : ℝ) (h : b ≤ T - b) :
    Continuous (stretchPath R b T h) :=
  (continuous_const_smul _).comp (ContinuousMap.continuous_precomp _)

/-- The positions of the stretched path. -/
theorem evalPath_stretchPath (hR : 0 < R) (h : b ≤ T - b)
    (h₂ : R ^ 2 * b ≤ R ^ 2 * T - R ^ 2 * b) (X : PathOn b (T - b)) (s : ℝ) :
    evalPath h₂ (stretchPath R b T h X) s = R • evalPath h X (s / R ^ 2) := by
  simp only [evalPath, stretchPath, ContinuousMap.smul_apply, ContinuousMap.comp_apply,
    stretchTime, ContinuousMap.coe_mk]
  rw [projIcc_div hR h h₂]

/-- The image of a random probability measure under `stretchPath`. -/
def stretchPolymer (R b T : ℝ) (h : b ≤ T - b) (Pol : Ω → ProbabilityMeasure (PathOn b (T - b)))
    (ω : Ω) : ProbabilityMeasure (PathOn (R ^ 2 * b) (R ^ 2 * T - R ^ 2 * b)) :=
  (Pol ω).map (stretchPath R b T h)

end stretch

/-- Eventually as `ς → 0+`, the gaps fit between the times. -/
theorem eventually_gaps {m : ℕ} {t' : Fin (m + 2) → ℝ} (ht' : StrictMono t') :
    ∀ᶠ ς in 𝓝[>] (0 : ℝ), ∀ i : Fin (m + 1),
      (if i = 0 then t' 0 else t' i.castSucc + ς) < t' i.succ := by
  refine eventually_all.2 fun i => ?_
  have hgap : t' i.castSucc < t' i.succ := ht' Fin.castSucc_lt_succ
  by_cases hi : i = 0
  · subst hi
    exact Eventually.of_forall fun _ => by simpa using hgap
  · simp only [hi, ↓reduceIte]
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.2 hgap))] with ς hς
    simp only [mem_Iio] at hς
    linarith

/-- `ς ↦ ς/R²` maps `𝓝[>] 0` to itself. -/
theorem tendsto_div_nhdsGT {R : ℝ} (hR : 0 < R) :
    Tendsto (fun ς : ℝ => ς / R ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
  have hR2 : 0 < R ^ 2 := by positivity
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have : Tendsto (fun ς : ℝ => ς / R ^ 2) (𝓝 0) (𝓝 (0 / R ^ 2)) :=
      (continuous_id.div_const _).tendsto 0
    rw [zero_div] at this
    exact this.mono_left nhdsWithin_le_nhds
  · exact eventually_nhdsWithin_of_forall fun ς hς => div_pos hς hR2

variable {P : Measure Ω}

/-- **The polymer of a dilated flow**: the image under `stretchPath` of a polymer of `Z₀` at
`(b, T)` is a polymer of `dilate R Z₀` at `(R² b, R² T)`. -/
theorem isPolymerOf_dilate {Z₀ : Flow Ω} (hZ : IsRandomFlow Z₀) {R : ℝ} (hR : 0 < R)
    {b T : ℝ} (h : b ≤ T - b) (h₂ : R ^ 2 * b ≤ R ^ 2 * T - R ^ 2 * b)
    {Pol : Ω → ProbabilityMeasure (PathOn b (T - b))} (hPol : IsPolymerOf P Z₀ b T h Pol) :
    IsPolymerOf P (dilate R Z₀) (R ^ 2 * b) (R ^ 2 * T) h₂ (stretchPolymer R b T h Pol) := by
  have hR2 : 0 < R ^ 2 := by positivity
  have hS := continuous_stretchPath R b T h
  refine ⟨?_, fun m t ht ht0 htl ψ => ?_⟩
  · unfold stretchPolymer ProbabilityMeasure.map
    exact Measurable.subtype_mk ((Measure.measurable_map _ hS.measurable).comp
      (measurable_subtype_coe.comp hPol.1))
  obtain ⟨t', rfl⟩ : ∃ t' : Fin (m + 2) → ℝ, t = fun i => R ^ 2 * t' i :=
    ⟨fun i => t i / R ^ 2, by funext i; field_simp⟩
  have ht'mono : StrictMono t' := fun i j hij => (mul_lt_mul_iff_right₀ hR2).1 (ht hij)
  have ht'0 : t' 0 = b := mul_left_cancel₀ hR2.ne' ht0
  have ht'l : t' (Fin.last (m + 1)) = T - b :=
    mul_left_cancel₀ hR2.ne' (by simp only at htl; rw [htl]; ring)
  set ψ' : (Fin (m + 2) → Plane) →ᵇ ℝ :=
    ψ.compContinuous ⟨fun x => R • x, continuous_const_smul _⟩ with hψ'
  have hcoe : (⇑ψ' : (Fin (m + 2) → Plane) → ℝ) = fun x => ψ (R • x) := rfl
  have hψψ' : (⇑ψ : (Fin (m + 2) → Plane) → ℝ) = fun x => ψ' (R⁻¹ • x) := by
    funext x
    rw [hcoe]
    simp only [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hP := hPol.2 m t' ht'mono ht'0 ht'l ψ'
  -- the limits agree
  have hlim : (fun ω => ∫ X, ψ' (fun i => evalPath h X (t' i)) ∂(Pol ω : Measure _)) =
      fun ω => ∫ X, ψ (fun i => evalPath h₂ X (R ^ 2 * t' i))
        ∂(stretchPolymer R b T h Pol ω : Measure _) := by
    funext ω
    have hcont : Continuous fun X : PathOn (R ^ 2 * b) (R ^ 2 * T - R ^ 2 * b) =>
        ψ (fun i => evalPath h₂ X (R ^ 2 * t' i)) :=
      ψ.continuous.comp (continuous_pi fun i => continuous_eval_const _)
    rw [stretchPolymer, ProbabilityMeasure.toMeasure_map,
      integral_map hS.measurable.aemeasurable hcont.aestronglyMeasurable]
    congr 1
    funext X
    rw [hcoe]
    simp only
    congr 1
    funext i
    rw [evalPath_stretchPath hR h h₂, mul_div_cancel_left₀ _ hR2.ne', Pi.smul_apply]
  rw [hlim] at hP
  intro ε hε
  refine ((hP ε hε).comp (tendsto_div_nhdsGT hR)).congr' ?_
  filter_upwards [(tendsto_div_nhdsGT hR).eventually (eventually_gaps ht'mono)] with ς hς
  simp only [Function.comp_apply]
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  have := gapRatio_dilate hZ hR b t' hς ψ' ω
  rw [← hψψ'] at this
  rw [this]

end KPZ.SHF.PolymerConstruct
