module

public import KPZ.Statements.Foundations.LinearField
import KPZ.Proofs.Foundations.LinearField.Convolution
import KPZ.Proofs.Foundations.HeatDuhamel
import KPZ.Proofs.Foundations.HeatDuhamel.Measurable

/-! Regularity and uniform moments of the two stationary expansion terms
in Step 2 of the proof of Lemma 7.1. -/

public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace KPZ.LinearExpansion

theorem smooth_of_all_orders {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → Plane → ℝ} (h : ∀ n : ℕ, ∀ᵐ ω ∂P, ContDiff ℝ (n : ℕ∞) (f ω)) :
    ∀ᵐ ω ∂P, ContDiff ℝ (⊤ : ℕ∞) (f ω) := by
  filter_upwards [ae_all_iff.2 h] with ω hω
  exact contDiff_infty.2 hω

theorem norm_aemeasurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → Plane → ℝ} (hm : ∀ x, Measurable (fun ω => f ω x)) {j : ℕ}
    (hs : ∀ᵐ ω ∂P, ContDiff ℝ (j : ℕ∞) (f ω)) :
    AEMeasurable (fun ω => spatialCnNorm j (f ω)) P := by
  obtain ⟨g, hg, he⟩ := Foundations.HeatDuhamel.measurable_spatialCnNorm_repr hm j
  exact hg.aemeasurable.congr (hs.mono fun ω hω => he ω hω)

theorem eLpNorm_spatial_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → Plane → ℝ} {j : ℕ} {p : ℝ} (hp : 0 < p)
    (hm : AEMeasurable (fun ω => spatialCnNorm j (f ω)) P) :
    eLpNorm (fun ω => spatialCnNorm j (f ω)) (ENNReal.ofReal p) P =
      (∫⁻ ω, (spatialCnNorm j (f ω)) ^ p ∂P) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top hm.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  simp only [enorm_eq_self]

theorem quadratic_data (η : Mollifier) {d : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hd₁ : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    (j : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P → ∀ t,
      let L := stationaryHeatHeight η d 1 ξ
      let Q := fun ω => centeredHeatDuhamel l (fun s => L s ω) (fun s => L s ω) t
      (∀ x, ∃ hf : MemLp (stationaryHeatProfile η d l 1 t x) 2 (spaceTimeMeasure l),
        (fun ω => L t ω x) =ᵐ[P] ξ (hf.toLp _)) ∧
      (∀ x, ∀ᵐ ω ∂P, IntegrableOn (fun s =>
        let g := fun y => ‖gradient (L s ω) y‖ ^ 2
        heatFlow (t-s) g x - cellMean l g) (Set.Iio t)) ∧
      (∀ᵐ ω ∂P, ContDiff ℝ (⊤ : ℕ∞) (L t ω : Plane → ℝ) ∧ ContDiff ℝ (⊤ : ℕ∞) (Q ω)) ∧
      StronglyMeasurable (fun z : Ω × Plane => Q z.1 z.2) ∧
      AEMeasurable (fun ω => spatialCnNorm j (L t ω)) P ∧
      AEMeasurable (fun ω => spatialCnNorm j (Q ω)) P ∧
      eLpNorm (fun ω => spatialCnNorm j (L t ω)) (ENNReal.ofReal p) P +
        eLpNorm (fun ω => spatialCnNorm j (Q ω)) (ENNReal.ofReal p) P ≤ ENNReal.ofReal C := by
  have hp₂ : 1 ≤ 2*p := by linarith
  obtain ⟨A, hA, hlin⟩ := Foundations.stationaryHeatConvolution η d l hd hd₁ hl hlt
    1 one_pos j p hp
  obtain ⟨B, hB, hhigh⟩ := Foundations.stationaryHeatConvolution η d l hd hd₁ hl hlt
    1 one_pos (j+1) (2*p) hp₂
  obtain ⟨_, D, _, hD, _, hduh⟩ := Foundations.centeredHeatDuhamelMemLp l hl hlt j p hp
  refine ⟨A + D*B*B, by positivity, ?_⟩
  intro Ω _ P _ ξ hξ t
  let L := stationaryHeatHeight η d 1 ξ
  obtain ⟨hLm, hL, hprofile⟩ := hlin Ω P ξ hξ
  have hreg (s : ℝ) (n : ℕ) : ∀ᵐ ω ∂P, IsPeriodic l (L s ω) ∧
      ContDiff ℝ (n : ℕ∞) (L s ω : Plane → ℝ) :=
    ((hL s).1).mono fun _ h => ⟨h.1, h.2.2.of_le (WithTop.coe_le_coe.mpr le_top)⟩
  obtain ⟨hi, hQm, _, hQn, hQb⟩ := hduh Ω P L L hLm hLm
    (fun s => (hreg s (j+1)).mono fun _ h => ⟨h.1, h.1, h.2, h.2⟩)
    B B hB.le hB.le (fun s => ((hhigh Ω P ξ hξ).2.1 s).2.2)
    (fun s => ((hhigh Ω P ξ hξ).2.1 s).2.2) t
  refine ⟨?_, ?_, ?_, hQm, (hL t).2.1, hQn, ?_⟩
  · intro x
    obtain ⟨hf, he, _⟩ := hprofile t x
    exact ⟨hf, he⟩
  · intro x
    simpa only [real_inner_self_eq_norm_sq] using hi x
  · apply Filter.Eventually.and (((hL t).1).mono fun _ h => h.2.2)
    apply smooth_of_all_orders
    intro n
    obtain ⟨Bn, hBn, hn⟩ := Foundations.stationaryHeatConvolution η d l hd hd₁ hl hlt
      1 one_pos (n+1) (2*p) hp₂
    obtain ⟨_, _, _, _, _, hdn⟩ := Foundations.centeredHeatDuhamelMemLp l hl hlt n p hp
    exact ((hdn Ω P L L hLm hLm
      (fun s => (hreg s (n+1)).mono fun _ h => ⟨h.1, h.1, h.2, h.2⟩)
      Bn Bn hBn.le hBn.le (fun s => ((hn Ω P ξ hξ).2.1 s).2.2)
      (fun s => ((hn Ω P ξ hξ).2.1 s).2.2) t).2.2.1).mono fun _ h => h.1
  · rw [ENNReal.ofReal_add hA.le (by positivity)]
    exact add_le_add (hL t).2.2 hQb

end KPZ.LinearExpansion
