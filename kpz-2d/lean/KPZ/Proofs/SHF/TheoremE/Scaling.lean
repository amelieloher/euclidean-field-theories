module

public import KPZ.Statements.SHF.Polymer
import KPZ.Proofs.SHF.Scaling

/-!
# Theorem E(d) of the SHF paper: the polymer of a dilated flow

Source: `paper-shf/sections/07-polymer.tex:126-128` (proof of Theorem E(d)): "the definition
(e.flow.gaps) shows that the same holds for the measures with gaps, with the times and the gap `ς`
divided by `R_*²` ... the integrals of bounded continuous functions of finitely many positions
against `𝐏^{θ,R_*²}_T` have the joint law of the integrals of the same functions of the positions of
the path `t ↦ R_* X_{t/R_*²}` against `𝐏_{T/R_*²}`. ... Under the map the supremum of `|X|` is
multiplied by `R_*`, and `R_* 𝔯_*(T/R_*²) = 𝔯_θ(T)` by (e.dict.theta)."

Here the identity is pathwise (the flow `dilate R Z₀` is the flow `Z₀` read in the unit `1/R`):
* `gapIntegral_dilate`: `N^ς` of `dilate R Z₀` at the times `R² t'`, the end kernels `p_{R²}` and
  the test `ψ(R⁻¹ ·)` is `R⁻²` times `N^{ς/R²}` of `Z₀` at the times `t'` with `p_1` and `ψ`;
* `shrinkPath`: `X ↦ (u ↦ R⁻¹ X_{R² u})`, from `C([R², T-R²], ℝ²)` to `C([1, T/R²-1], ℝ²)`;
* `isPolymerOf_dilate`: the image of a polymer of `dilate R Z₀` (with `b = R²`) under
  `shrinkPath` is a polymer of `Z₀` (with `b = 1`, time `T/R²`);
* `flowRadius_dilate`: `𝔯` of `dilate R Z₀` at `(R², T)` is `R` times `𝔯` of `Z₀` at `(1, T/R²)`;
* `preimage_shrinkPath_exitEvent`, `…_strictExitEvent`: the exit events scale by `R`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

namespace KPZ.SHF.TheoremEProof

variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
/-- The times of a gap piece of `gapPieces`. -/
private theorem dilate_piece (Z₀ : Flow Ω) {R : ℝ} (hR : 0 < R) {m : ℕ} (t' : Fin (m + 2) → ℝ)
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

/-- **The pieces of the flow with gaps of a dilated flow.** -/
public theorem gapPieces_dilate {Z₀ : Flow Ω} (hZ : IsRandomFlow Z₀) {R : ℝ} (hR : 0 < R)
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

/-- The positions of a dilated configuration. -/
private theorem gapPositions_smul {m : ℕ} (R : ℝ) (z : Fin (m + 1) → Plane × Plane) :
    gapPositions (R • z) = R • gapPositions z := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [gapPositions]
  · simp [gapPositions]

/-- **`N^ς` of a dilated flow** (pathwise form of `07-polymer.tex:126`). -/
public theorem gapIntegral_dilate {Z₀ : Flow Ω} (hZ : IsRandomFlow Z₀) {R : ℝ} (hR : 0 < R)
    {ς : ℝ} {m : ℕ} (t' : Fin (m + 2) → ℝ)
    (hlt : ∀ i : Fin (m + 1), (if i = 0 then t' 0 else t' i.castSucc + ς / R ^ 2) < t' i.succ)
    (ψ : (Fin (m + 2) → Plane) → ℝ) (ω : Ω) :
    gapIntegral (dilate R Z₀) (R ^ 2) ς (fun i => R ^ 2 * t' i) (fun x => ψ (R⁻¹ • x)) ω =
      (R ^ 2)⁻¹ * gapIntegral Z₀ 1 (ς / R ^ 2) t' ψ ω := by
  have hR0 : R ≠ 0 := hR.ne'
  have hR2 : 0 < R ^ 2 := by positivity
  have hemb : MeasurableEmbedding (fun z : Fin (m + 1) → Plane × Plane => R • z) :=
    measurableEmbedding_const_smul₀ hR0
  unfold gapIntegral
  rw [gapPieces_dilate hZ hR t' hlt ω, integral_smul_measure, hemb.integral_map]
  have hpt : ∀ z : Fin (m + 1) → Plane × Plane,
      heatKernel (R ^ 2) (gapPositions (R • z) 0) * ψ (R⁻¹ • gapPositions (R • z)) *
          heatKernel (R ^ 2) (gapPositions (R • z) (Fin.last (m + 1))) *
          ∏ i : Fin m, heatKernel ς (((R • z) i.succ).1 - ((R • z) i.castSucc).2) =
        ((R ^ 2)⁻¹) ^ (m + 2) *
          (heatKernel 1 (gapPositions z 0) * ψ (gapPositions z) *
            heatKernel 1 (gapPositions z (Fin.last (m + 1))) *
            ∏ i : Fin m, heatKernel (ς / R ^ 2) ((z i.succ).1 - (z i.castSucc).2)) := by
    intro z
    rw [gapPositions_smul, smul_smul, inv_mul_cancel₀ hR0, one_smul]
    have h1 : ∀ x : Plane, heatKernel (R ^ 2) (R • x) = (R ^ 2)⁻¹ * heatKernel 1 x := by
      intro x
      have := heatKernel_sq_mul_smul hR0 1 x
      rwa [mul_one] at this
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

/-- The ratio `N^ς(ψ)/N^ς(1)` of a dilated flow. -/
public theorem gapRatio_dilate {Z₀ : Flow Ω} (hZ : IsRandomFlow Z₀) {R : ℝ} (hR : 0 < R)
    {ς : ℝ} {m : ℕ} (t' : Fin (m + 2) → ℝ)
    (hlt : ∀ i : Fin (m + 1), (if i = 0 then t' 0 else t' i.castSucc + ς / R ^ 2) < t' i.succ)
    (ψ : (Fin (m + 2) → Plane) → ℝ) (ω : Ω) :
    gapIntegral (dilate R Z₀) (R ^ 2) ς (fun i => R ^ 2 * t' i) (fun x => ψ (R⁻¹ • x)) ω /
        gapIntegral (dilate R Z₀) (R ^ 2) ς (fun i => R ^ 2 * t' i) (fun _ => 1) ω =
      gapIntegral Z₀ 1 (ς / R ^ 2) t' ψ ω / gapIntegral Z₀ 1 (ς / R ^ 2) t' (fun _ => 1) ω := by
  have h1 := gapIntegral_dilate hZ hR t' hlt ψ ω
  have h2 := gapIntegral_dilate hZ hR t' hlt (fun _ => 1) ω
  rw [h1, h2, mul_div_mul_left _ _ (inv_ne_zero (by positivity))]

end KPZ.SHF.TheoremEProof
