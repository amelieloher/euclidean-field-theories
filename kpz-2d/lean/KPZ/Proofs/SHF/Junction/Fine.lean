module

public import KPZ.Statements.SHF.Junction
import KPZ.Proofs.SHF.Junction.Reveal
import KPZ.Proofs.SHF.Junction.Frozen
import KPZ.Proofs.Sec08.RemovalRatio.Conditional
import KPZ.Proofs.Sec08.RemovalRatio.FrozenMoments
import KPZ.Proofs.Sec08.RemovalRatio.PairTest
import KPZ.Proofs.Sec08.RemovalChange.Freezing
import KPZ.Proofs.Common.NoiseRegions
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Theorem 3.1 of the SHF paper: the mean and the fine bound

(e.junction.fine) of `paper-shf/sections/03-junction.tex` (Theorem 3.1, Section 3.2): given
`F_{J₀}`, `Ξ = ∫ W d𝐏^{I∖J₀}` with a fresh weight `W`, so `E[Ξ | F_{J₀}] = 1`, and the frozen bound
of `junction_frozen` gives `E[(Ξ - 1)² | F_{J₀}] ≤ C Λ_J / (1 + log(2/ς))`.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.SHF

open Removal

/-- The ends of the removed middle half. -/
private theorem junction_end_eq (a b : ℝ) :
    a + (b - a) / 4 + 2 * ((b - a) / 4) = b - (b - a) / 4 := by ring

/-- `Λ_J` is the pair profile under the frozen law of the path. -/
private theorem junctionProfile_eq_pair {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ) (I : Set ℝ) (s t : ℝ)
    (ν : Kernel Ω (Plane × Plane)) (a b : ℝ) (ω : Ω) :
    junctionProfile η d v ξ I s t ν a b ω =
      ∫⁻ p, pathProfilePair d l ((b - a) / 4) (a + (b - a) / 4)
        (a + (b - a) / 4 + 2 * ((b - a) / 4)) p
        ∂(pathLaw η d v ξ (I \ middleHalf a b) s t ν ω).prod
          (pathLaw η d v ξ (I \ middleHalf a b) s t ν ω) := by
  simp only [junctionProfile, pathProfilePair, profilePair, junction_end_eq]

/-- **Theorem 3.1, the mean**: `E[Ξ | F_{J₀}] = 1`. -/
public theorem junction_partMean : Junction.partMean.Stmt := by
  intro η d v l hd hv hdl Ω mΩ P _ ξ hξ I s t hst hI _ ν hν a b hsa hab hbt 𝓗 hνH hExt hInd
    hmass B hB
  obtain ⟨hH', hCf, hInd', K, hMark, hKm, W, hW, hWfix, -, hratio, -, -, -⟩ :=
    junction_reveal hξ η hd hv hdl hst hI ν hsa hab hbt 𝓗 hνH hExt hInd hmass
  rw [lintegral_congr_ae (ae_restrict_of_ae hratio)]
  have hdiag : (∫⁻ ω in B, ∫⁻ X, W (X, ω) ∂K ω ∂P) =
      ∫⁻ ω in B, ∫⁻ ω', ∫⁻ X, W (X, ω') ∂K ω ∂P ∂P := by
    let H := 𝓗.1 ⊔ noiseSigma ξ ((middleHalf a b)ᶜ ×ˢ Set.univ)
    let C := noiseSigma ξ (middleHalf a b ×ˢ Set.univ)
    let _ : MeasurableSpace (Ω × Ω) := H.prod C
    let L : Kernel[H.prod C] (Ω × Ω) Path :=
      (@kernelOn Ω Path mΩ _ H K hKm).comap Prod.fst measurable_fst
    let w (p : (Ω × Ω) × Path) := W (p.2, p.1.2)
    have hw : Measurable[(H.prod C).prod inferInstance] w :=
      hW.comp (measurable_snd.prodMk measurable_fst.snd)
    have hQ : Measurable[H.prod C] (fun p => ∫⁻ X, w (p, X) ∂L p) :=
      hw.lintegral_kernel_prod_right'
    exact KPZ.lintegral_diagonal_of_indep hH' hCf hInd' hQ hB
  rw [hdiag]
  have hA := (hI.inter (measurableSet_Icc : MeasurableSet (middleHalf a b))).inter
    (measurableSet_Icc (a := s) (b := t))
  have hAf : volume ((I ∩ middleHalf a b) ∩ Set.Icc s t) < ⊤ :=
    ((Metric.isBounded_Icc s t).subset Set.inter_subset_right).measure_lt_top
  have hmean := ratio_freshMean hξ.toIsWhiteNoise η hd hv.le hdl hA hAf hWfix
  have hWm := ratio_regional_measurable hCf hW
  have hone (ω : Ω) : (∫⁻ ω', ∫⁻ X, W (X, ω') ∂K ω ∂P) = 1 := by
    have := hMark
    rw [lintegral_lintegral_swap (f := fun ω' X => W (X, ω'))
      (hWm.comp measurable_swap).aemeasurable]
    simp only [hmean, lintegral_const, measure_univ, mul_one]
  simp only [hone, lintegral_const, Measure.restrict_apply_univ, one_mul]

/-- **Theorem 3.1, the fine bound**: `E[(Ξ - 1)² | F_{J₀}] ≤ C Λ_J / (1 + log(2/ς))`. -/
public theorem junction_partFine : Junction.partFine.Stmt := by
  intro η V' hV
  obtain ⟨C, hC, hfrozen⟩ := junction_frozen η V' hV
  refine ⟨C, hC, ?_⟩
  intro d v hw l hl hdl Ω mΩ P _ ξ hξ I s t hst hI _ ν hν a b hsa hab hbt hD4 𝓗 hνH hExt hInd
    hmass B hB
  obtain ⟨hH', hCf, hInd', K, hMark, hKm, W, hW, hWfix, hKlaw, hratio, -, htrim, -⟩ :=
    junction_reveal hξ η hw.d_pos hw.v_pos hdl hst hI ν hsa hab hbt 𝓗 hνH hExt hInd hmass
  have := hMark
  have hh : 0 < (b - a) / 4 := by linarith
  have hh1 : (b - a) / 4 ≤ 1 := by linarith
  have hlog : 1 / ((b - a) / 4) = 4 / (b - a) := one_div_div _ _
  rw [lintegral_congr_ae (ae_restrict_of_ae (hratio.mono fun ω hω =>
    congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal ((z.toReal - 1) ^ 2)) hω))]
  have hWm := ratio_regional_measurable hCf hW
  have hA := (hI.inter (measurableSet_Icc : MeasurableSet (middleHalf a b))).inter
    (measurableSet_Icc (a := s) (b := t))
  have hAf : volume ((I ∩ middleHalf a b) ∩ Set.Icc s t) < ⊤ :=
    ((Metric.isBounded_Icc s t).subset Set.inter_subset_right).measure_lt_top
  have hAs : (I ∩ middleHalf a b) ∩ Set.Icc s t ⊆
      Set.Icc (a + (b - a) / 4) (a + (b - a) / 4 + 2 * ((b - a) / 4)) := by
    rw [junction_end_eq]
    exact Set.inter_subset_left.trans Set.inter_subset_right
  have hf : Measurable fun z : ℝ≥0∞ × ℝ≥0∞ => ENNReal.ofReal ((z.1.toReal - 1) ^ 2) :=
    ENNReal.measurable_ofReal.comp
      (((ENNReal.measurable_toReal.comp measurable_fst).sub_const 1).pow_const 2)
  have key := ratio_conditional_update hH' hCf hInd' K hKm hW (F := 1) measurable_const
    (f := fun z : ℝ≥0∞ × ℝ≥0∞ => ENNReal.ofReal ((z.1.toReal - 1) ^ 2)) hf
    (M := fun ω => ENNReal.ofReal (C / (1 + Real.log (4 / (b - a)))) *
      ∫⁻ p, pathProfilePair d l ((b - a) / 4) (a + (b - a) / 4)
        (a + (b - a) / 4 + 2 * ((b - a) / 4)) p ∂(K ω).prod (K ω)) hB (by
      filter_upwards [htrim] with ω hω
      have h := hfrozen hw hl hdl hh hh1 (K ω) hω hξ.toIsWhiteNoise hA hAf hAs hWm hWfix
      rw [hlog] at h
      exact h)
  refine key.trans (le_of_eq ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hKlaw] with ω hω
  rw [junctionProfile_eq_pair, hω]

end KPZ.SHF
