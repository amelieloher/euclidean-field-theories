module

public import SigmaModel.Proofs.Loc.LogDetCorrection.SymbolBounds
public import SigmaModel.Proofs.Obs.FreeStep.PeriodicBox
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-! Integrability of the form logarithm for `LocLogDetCorrection.Stmt` (L3134-L3136). -/

public section

namespace SigmaModel.LocLogDetCorrectionAnalysis

open MeasureTheory Set FreeStep

theorem formSymbol_continuous {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) :
    Continuous (formSymbol κ) := by
  have hstrip (p : Fin 2 → ℝ) : realEmbedding p ∈ Bg.momentumStrip (F.rate / 2) := by
    intro i
    simpa [realMomentum] using (half_pos F.rate_pos)
  have hc := (waveSymbol_of_sums F.rate_pos hκ.decay).1.2.1.continuousOn
  have h := Complex.continuous_re.comp
    (hc.comp_continuous realEmbedding.continuous hstrip)
  convert h using 1
  funext p
  simp only [Function.comp_apply, waveSymbol_realEmbedding hκ, Complex.ofReal_re]

private theorem log_form_norm_le {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {p : Fin 2 → ℝ} (hp : ∀ i, |p i| ≤ Real.pi) (h₀ : p 0 ≠ 0) :
    ‖Real.log (formSymbol κ p)‖ ≤
      |Real.log (F.lower * (4 / Real.pi ^ 2))| +
        |Real.log (max 1 (8 * F.upper))| + 2 * ‖Real.log (p 0)‖ := by
  let a := F.lower * (4 / Real.pi ^ 2)
  have ha : 0 < a := by dsimp [a]; have := F.lower_pos; positivity
  have hF : 0 ≤ F.upper := by simpa using hκ.decay ∅
  have hlo : a * (p 0) ^ 2 ≤ formSymbol κ p := by
    have hi : |p 0| ≤ ‖p‖ := by simpa using norm_le_pi_norm p 0
    have h := pow_le_pow_left₀ (abs_nonneg _) hi 2
    rw [sq_abs] at h
    refine (mul_le_mul_of_nonneg_left h ha.le).trans ?_
    dsimp [a]
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (latticeSymbol_norm_lower p hp) F.lower_pos.le).trans
      (hκ.elliptic p hp).1
  have hup : formSymbol κ p ≤ max 1 (8 * F.upper) := by
    have hω : latticeSymbol p ≤ 8 := by
      rw [latticeSymbol, Fin.sum_univ_two]
      linarith only [Real.neg_one_le_cos (p 0), Real.neg_one_le_cos (p 1)]
    refine ((hκ.elliptic p hp).2.trans (mul_le_mul_of_nonneg_left hω hF)).trans ?_
    simpa only [mul_comm] using le_max_right (1 : ℝ) (8 * F.upper)
  have hlpos := mul_pos ha (sq_pos_of_ne_zero h₀)
  have hl := Real.log_le_log hlpos hlo
  have hu := Real.log_le_log (hlpos.trans_le hlo) hup
  rw [Real.log_mul ha.ne' (pow_ne_zero _ h₀), Real.log_pow] at hl
  norm_num at hl
  simp only [Real.norm_eq_abs]
  change |Real.log (formSymbol κ p)| ≤ |Real.log a| + _ + _
  rw [abs_le]
  constructor
  · linarith only [hl, neg_abs_le (Real.log a), neg_abs_le (Real.log (p 0)),
      abs_nonneg (Real.log (max 1 (8 * F.upper)))]
  · linarith only [hu, le_abs_self (Real.log (max 1 (8 * F.upper))),
      abs_nonneg (Real.log a), abs_nonneg (Real.log (p 0))]

theorem formLog_integrable {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) :
    IntegrableOn (fun p : Fin 2 → ℝ => Real.log (formSymbol κ p))
      (Icc (fun _ => -Real.pi) (fun _ => Real.pi)) := by
  let I := Icc (-Real.pi) Real.pi
  let μ : Measure ℝ := volume.restrict I
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have he := volume_preserving_finTwoArrow ℝ
  have hs : e ⁻¹' (I ×ˢ I) = Icc (fun _ => -Real.pi) (fun _ => Real.pi) := by
    ext p
    simp only [e, I, MeasurableEquiv.finTwoArrow_apply, mem_preimage, mem_prod, mem_Icc,
      Pi.le_def, Fin.forall_fin_two]
    tauto
  let G (z : ℝ × ℝ) := Real.log (formSymbol κ (e.symm z))
  change IntegrableOn (G ∘ e) _
  rw [← hs, he.integrableOn_comp_preimage e.measurableEmbedding, Measure.volume_eq_prod]
  change Integrable G (((volume : Measure ℝ).prod volume).restrict (I ×ˢ I))
  rw [← Measure.prod_restrict]
  have hi : Integrable Real.log μ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [Real.pi_pos])).mp
      intervalIntegral.intervalIntegrable_log'
  let D := |Real.log (F.lower * (4 / Real.pi ^ 2))| + |Real.log (max 1 (8 * F.upper))|
  have hg := ((integrable_const (μ := μ) D).add (hi.norm.const_mul 2)).comp_fst μ
  have hG : Measurable G :=
    Real.measurable_log.comp ((formSymbol_continuous hκ).measurable.comp e.symm.measurable)
  refine hg.mono' hG.aestronglyMeasurable ?_
  have hI : ∀ᵐ y ∂μ, y ∈ I := ae_restrict_mem measurableSet_Icc
  have hne : ∀ᵐ y ∂μ, y ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hI,
    Measure.quasiMeasurePreserving_snd.ae hI, Measure.quasiMeasurePreserving_fst.ae hne]
    with z hz₁ hz₂ hz₀
  have hz : e.symm z ∈ Icc (fun _ => -Real.pi) (fun _ => Real.pi) := by
    rw [← hs]
    simpa only [mem_preimage, MeasurableEquiv.apply_symm_apply, mem_prod] using And.intro hz₁ hz₂
  exact log_form_norm_le hκ (fun i => abs_le.mpr ⟨hz.1 i, hz.2 i⟩) hz₀

end SigmaModel.LocLogDetCorrectionAnalysis
