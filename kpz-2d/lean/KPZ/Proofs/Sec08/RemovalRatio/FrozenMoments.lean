module

public import KPZ.Statements.Sec08.Moments
import KPZ.Proofs.Sec08.RemovalRatio.Annealed
import KPZ.Proofs.Sec08.RemovalRatio.Doubling
import KPZ.Proofs.Sec08.RemovalRatio.Reweight
import KPZ.Proofs.Sec08.RemovalRatio.Moments
import KPZ.Proofs.Foundations.Profile.Moments
import KPZ.Proofs.Foundations.Measurability.Weight
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Moments under the fresh noise

The deterministic-law estimates used after freezing in Steps 2, 3 and 4 of the proof of
Lemma 8.5.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Removal

/-- Average the fresh weights before integrating over the two paths. -/
public theorem ratio_freshPair {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) (η : Mollifier) {d v : ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) {J : Set ℝ}
    (hJ : MeasurableSet J) (hJf : volume J < ⊤)
    {W : Path × Ω → ℝ≥0∞}
    (hWfix : ∀ X, (fun ω => W (X, ω)) =ᵐ[P]
      fun ω => ENNReal.ofReal (weight η d v ξ J X ω))
    (p : Path × Path) (f : ℝ≥0∞) :
    (∫⁻ ω, (W (p.1, ω) * W (p.2, ω)) * f ∂P) =
      ENNReal.ofReal (Real.exp (∫ u in J, periodize l (pairPotential η d v) ((p.1 - p.2) u))) * f := by
  have h₁ : Measurable (fun ω => ENNReal.ofReal (weight η d v ξ J p.1 ω)) := by
    unfold weight
    exact ENNReal.measurable_ofReal.comp (((hξ.measurable_uncurry.comp
      (measurable_const.prodMk measurable_id)).sub_const _).exp)
  have h₂ : Measurable (fun ω => ENNReal.ofReal (weight η d v ξ J p.2 ω)) := by
    unfold weight
    exact ENNReal.measurable_ofReal.comp (((hξ.measurable_uncurry.comp
      (measurable_const.prodMk measurable_id)).sub_const _).exp)
  calc
    _ = ∫⁻ ω, (ENNReal.ofReal (weight η d v ξ J p.1 ω) *
        ENNReal.ofReal (weight η d v ξ J p.2 ω)) * f ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hWfix p.1, hWfix p.2] with ω h₁ h₂
      change W (p.1, ω) = _ at h₁
      change W (p.2, ω) = _ at h₂
      rw [h₁, h₂]
    _ = _ := by
      have hm : Measurable (fun ω => ENNReal.ofReal (weight η d v ξ J p.1 ω) *
        ENNReal.ofReal (weight η d v ξ J p.2 ω)) := h₁.mul h₂
      rw [lintegral_mul_const _ hm, ratio_pair_weight_mean hξ η hd hv hdl hJ hJf p.1 p.2]

/-- The first moment of the fresh weight is one at each path. -/
public theorem ratio_freshMean {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) (η : Mollifier) {d v : ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) {J : Set ℝ}
    (hJ : MeasurableSet J) (hJf : volume J < ⊤)
    {W : Path × Ω → ℝ≥0∞}
    (hWfix : ∀ X, (fun ω => W (X, ω)) =ᵐ[P]
      fun ω => ENNReal.ofReal (weight η d v ξ J X ω)) (X : Path) :
    (∫⁻ ω, W (X, ω) ∂P) = 1 := by
  have h := Foundations.moments η d v l hd hv hdl Ω P ξ hξ 1
    (fun _ => J) (fun _ => hJ) (fun _ => hJf) (fun _ => X)
  have h0 : Finset.Ioi (0 : Fin 1) = ∅ := by decide
  simp only [Fin.prod_univ_one, Fin.sum_univ_one, h0, Finset.sum_empty, Real.exp_zero] at h
  rw [lintegral_congr_ae (hWfix X),
    ← ofReal_integral_eq_lintegral_ofReal h.1
      (Eventually.of_forall fun _ => (Real.exp_pos _).le), h.2, ENNReal.ofReal_one]

/-- A deterministic law with fresh normalized noise weights has a positive
finite mass almost surely. -/
public theorem ratio_freshMass_pos_finite {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (μ : Measure Path) [IsProbabilityMeasure μ]
    {W : Path × Ω → ℝ≥0∞} (hW : Measurable W)
    (hmean : ∀ X, (∫⁻ ω, W (X, ω) ∂P) = 1)
    (hpos : ∀ X, ∀ᵐ ω ∂P, W (X, ω) ≠ 0) :
    ∀ᵐ ω ∂P, (∫⁻ X, W (X, ω) ∂μ) ≠ 0 ∧ (∫⁻ X, W (X, ω) ∂μ) ≠ ⊤ := by
  have hm : Measurable (fun ω => ∫⁻ X, W (X, ω) ∂μ) := hW.lintegral_prod_left'
  have hfin : (∫⁻ ω, ∫⁻ X, W (X, ω) ∂μ ∂P) ≠ ⊤ := by
    have hswap : Measurable (fun p : Ω × Path => W (p.2, p.1)) := hW.comp measurable_swap
    rw [lintegral_lintegral_swap hswap.aemeasurable]
    simp only [hmean, lintegral_one, measure_univ]
    exact ENNReal.one_ne_top
  have hae : ∀ᵐ ω ∂P, ∀ᵐ X ∂μ, W (X, ω) ≠ 0 := by
    have hh : ∀ᵐ X ∂μ, ∀ᵐ ω ∂P, W (X, ω) ≠ 0 := Eventually.of_forall hpos
    have hset : MeasurableSet {p : Path × Ω | W p ≠ 0} :=
      (measurableSet_eq_fun hW measurable_const).compl
    exact (Measure.ae_ae_comm (μ := μ) (ν := P) (p := fun X ω => W (X, ω) ≠ 0) hset).1 hh
  filter_upwards [hae, ae_lt_top hm hfin] with ω hω hωfin
  refine ⟨?_, hωfin.ne⟩
  intro hzero
  have hWω : Measurable (fun X => W (X, ω)) := hW.comp measurable_prodMk_right
  have hz := (lintegral_eq_zero_iff hWω).1 hzero
  obtain ⟨X, hX, h0⟩ := (hω.and hz).exists
  exact hX h0

/-- A deterministic bridge prior reweighted by a fresh version of the
weights has the same mass almost surely as the one in `lawMass`. -/
public theorem ratio_freshMass_ae_lawMass {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {l : ℝ≥0∞}
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P) (η : Mollifier)
    {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (μ : Measure Path) [IsProbabilityMeasure μ] {I : Set ℝ} {s t : ℝ}
    (hI : MeasurableSet I) {W : Path × Ω → ℝ≥0∞} (hW : Measurable W)
    (hWfix : ∀ X, (fun ω => W (X, ω)) =ᵐ[P] fun ω =>
      ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω)) :
    (fun ω => ∫⁻ X, W (X, ω) ∂μ) =ᵐ[P] lawMass η d v ξ I s t μ := by
  have hw : Measurable (fun p : Path × Ω => ENNReal.ofReal
      (weight η d v ξ (I ∩ Set.Icc s t) p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp (Foundations.Measurability.measurable_weight η hd hv hl
      hξ.measurable_uncurry (hI.inter measurableSet_Icc)
      ((Metric.isBounded_Icc s t).subset Set.inter_subset_right))
  have hh : ∀ᵐ X ∂μ, ∀ᵐ ω ∂P, W (X, ω) =
      ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω) := Eventually.of_forall hWfix
  have hset : MeasurableSet {p : Path × Ω | W p =
      ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) p.1 p.2)} := measurableSet_eq_fun hW hw
  have he := (Measure.ae_ae_comm (μ := μ) (ν := P) (p := fun X ω => W (X, ω) =
      ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω)) hset).1 hh
  filter_upwards [he] with ω hω
  exact lintegral_congr_ae hω

end KPZ.Removal
