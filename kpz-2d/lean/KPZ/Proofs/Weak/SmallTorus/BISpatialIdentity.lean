module

public import KPZ.Statements.Weak.SmallTorus
public import KPZ.Proofs.Sec08.BoundedInput.Mass
public import KPZ.Defs.StationaryLaw
public import KPZ.Statements.Window
import KPZ.Proofs.Sec08.StationaryRemoval
import KPZ.Proofs.Sec08.StationaryRemoval.Geometry
import KPZ.Proofs.Sec08.StationaryRemoval.Laws
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Weak.SmallTorus.StationaryRemoval

/-! The spatial comparison after the first free unit
(Steps 3 and 4 of the proof of Lemma 8.11). -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.BoundedInputProof.SmallTorus

open Foundations

private theorem removed_mass {η : Mollifier} {l : ℝ≥0∞} {d v : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {ξ : NoiseSpace l → Ω → ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hξ : Measurable (Function.uncurry ξ))
    {t : ℝ} (ht : 1 ≤ t) (y : Plane) (g : Height)
    (F : Plane → ℝ) (hFm : Measurable F) (m : ℝ) {ν : Kernel Ω (Plane × Plane)} (ω : Ω)
    (hν : ν ω = (maximiser (t + 1) g y).prod (Measure.dirac y))
    (hF : ∀ x, twoEndedMass η d v ξ 0 (t + 1) x y ω = ENNReal.ofReal (Real.exp (F x)))
    (hfin : pathMass η d v ξ (Icc 0 t \ Icc 0 1) 0 (t + 1) ν 1 ω ≠ ⊤) :
    let I := ∫ x, heatKernel (t + 1) (y - x) * Real.exp (F x - m) *
      Real.exp (g x - smoothedHeight 1 g 0)
    pathMass η d v ξ (Icc 0 t \ Icc 0 1) 0 (t + 1) ν 1 ω =
      ENNReal.ofReal (Real.exp (m + smoothedHeight 1 g 0 - smoothedHeight (t + 1) g y) * I) := by
  let S := t + 1
  have hS : 0 < S := by dsimp only [S]; linarith
  have hSet : Icc 0 t \ Icc 0 1 = Ioc 1 t := by
    ext x; simp only [Set.mem_sdiff, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨hx0, hxt⟩, hx⟩
      exact ⟨lt_of_not_ge (fun h => hx ⟨hx0, h⟩), hxt⟩
    · rintro ⟨hx, hxt⟩
      exact ⟨⟨by linarith, hxt⟩, fun h => (not_le_of_gt hx) h.2⟩
  have hcongr := StationaryRemovalProof.pathMass_congr_active (η := η) (ξ := ξ) hd hv hl
    (measurableSet_Icc.diff measurableSet_Icc) measurableSet_Icc
    (show (Icc 0 t \ Icc 0 1) =ᵐ[volume] Icc 1 t by rw [hSet]; exact Ioc_ae_eq_Icc)
    0 S ν 1 ω
  have he : pathMass η d v ξ (Icc 0 t \ Icc 0 1) 0 S ν 1 ω =
      ∫⁻ x, ENNReal.ofReal (Real.exp (F x)) ∂maximiser S g y := by
    rw [hcongr]
    rw [← mass_eq_pathMass]
    rw [mass_endpoints (η := η) hd hv hl hξ measurableSet_Icc hν]
    apply lintegral_congr
    intro x
    rw [← hF x, twoEndedMass, mass, Kernel.const_apply, lintegral_dirac, zero_add, add_sub_cancel_right]
  let w (x : Plane) := heatKernel S (y - x) * Real.exp (F x - m) *
    Real.exp (g x - smoothedHeight 1 g 0)
  let A := Real.exp (m + smoothedHeight 1 g 0 - smoothedHeight S g y)
  have hw : Measurable w := by unfold w heatKernel; fun_prop
  have hAw : Measurable (fun x => A * w x) := hw.const_mul _
  have hwn (x : Plane) : 0 ≤ w x := by dsimp only [w]; positivity [HeightHeat.kernel_pos hS (y - x)]
  have he' : pathMass η d v ξ (Icc 0 t \ Icc 0 1) 0 S ν 1 ω =
      ∫⁻ x, ENNReal.ofReal (A * w x) := by
    rw [he, maximiser, lintegral_withDensity_eq_lintegral_mul]
    · apply lintegral_congr
      intro x
      simp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (by positivity [HeightHeat.kernel_pos hS (y - x)])]
      congr 1
      dsimp only [A, w]
      simp only [mul_assoc, ← Real.exp_add, mul_left_comm (Real.exp _)]
      congr 2
      ring
    · exact ENNReal.measurable_ofReal.comp (by unfold heatKernel; fun_prop)
    · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hFm)
  have hAw0 : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ A * w x :=
    ae_of_all _ fun x => mul_nonneg (Real.exp_pos _).le (hwn x)
  have hAi : Integrable (fun x => A * w x) := ⟨hAw.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hAw0).mpr (by rw [← he']; exact lt_top_iff_ne_top.mpr hfin)⟩
  rw [he', ← ofReal_integral_eq_lintegral_ofReal hAi hAw0, integral_const_mul]

/-- At each terminal point, the difference between the noisy output and the localized
two-ended integral is a logarithmic ratio with uniform moments. -/
public theorem spatial_log_identity (η : Mollifier) (C₀ q : ℝ) (hC₀ : 1 ≤ C₀) (hq : 1 ≤ q) :
    ∃ B : ℝ, 0 < B ∧ ∀ {d v : ℝ}, Window C₀ d v → ∀ {l : ℝ≥0∞}, 1 ≤ l →
      ENNReal.ofReal d ≤ l → l < ⊤ →
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ξ : NoiseSpace l → Ω → ℝ}, IsRegularWhiteNoise l ξ P →
      ∀ {μ : Measure Height}, IsStationaryLaw η d v l μ → ∀ {H : Ω → Height},
        Measurable H → P.map H = μ →
        Indep (MeasurableSpace.comap H inferInstance) (noiseSigma ξ (Ici 0 ×ˢ univ)) P →
      ∀ {t : ℝ}, 1 ≤ t → ∀ y : Plane, ∀ m : ℝ, ∃ E : Ω → ℝ,
        Measurable E ∧ eLpNorm E (ENNReal.ofReal q) P ≤ ENNReal.ofReal B ∧
        ∀ᵐ ω ∂P,
          let I := ∫ x, heatKernel (t + 1) (y - x) *
            Real.exp (twoEndedHeight η d v ξ 0 (t + 1) x y ω - m) *
            Real.exp (H ω x - smoothedHeight 1 (H ω) 0)
          0 < I ∧ smoothedHeight 1 (flow η d v ξ 0 t (H ω) ω) y =
            E ω + m + smoothedHeight 1 (H ω) 0 + Real.log I := by
  obtain ⟨C, hC, hrem⟩ := KPZ.Weak.stationaryRemoval η C₀ hC₀ 1 one_pos
  refine ⟨q * (C + 1) ^ (1 / q : ℝ), by positivity [zero_lt_one.trans_le hq], ?_⟩
  intro d v hw l hl hdl hlt Ω _ P _ ξ hξ μ hμ H hH hmap hind t ht y m
  have hl0 := (ENNReal.ofReal_pos.2 hw.d_pos).trans_le hdl
  have hperMean := StationaryProof.start_support hl0 hlt hμ hH hmap
  have hper := hperMean.mono fun _ h => h.1
  have hcenter : (fun ω => center l (H ω)) =ᵐ[P] H := by
    filter_upwards [hperMean] with ω hω
    ext x
    change H ω x - cellMean l (H ω) = H ω x
    rw [hω.2, sub_zero]
  have hmap' : P.map (fun ω => center l (H ω)) = μ := (Measure.map_congr hcenter).trans hmap
  have ht0 := zero_lt_one.trans_le ht
  have hS : 0 < t + 1 := by positivity
  obtain ⟨ν, hν, hνeq⟩ := endpoint_kernel hH hl0 hlt hper hS y
  let J := Icc (0 : ℝ) t
  let J' := J \ Icc 0 1
  let M := pathMass η d v ξ J 0 (t + 1) ν 1
  let N := pathMass η d v ξ J' 0 (t + 1) ν 1
  have hJ' : MeasurableSet J' := measurableSet_Icc.diff measurableSet_Icc
  have hMm : Measurable M :=
    Measurability.measurable_pathMass η hw.d_pos hw.v_pos.le hl0 hξ.measurable_uncurry
      measurableSet_Icc 0 (t + 1) ν measurable_const
  have hNm : Measurable N :=
    Measurability.measurable_pathMass η hw.d_pos hw.v_pos.le hl0 hξ.measurable_uncurry
      hJ' 0 (t + 1) ν measurable_const
  obtain ⟨hfin, hmom⟩ := hrem d v hw l hl hdl hlt Ω P ξ hξ μ hμ H hH hper hmap' hind t 1 1
    one_pos ht (by norm_num) le_rfl y J measurableSet_Icc (Subset.rfl) ν hν hνeq 1 (Or.inl rfl)
  let E (ω : Ω) := Real.log (M ω / N ω).toReal
  have hratio : ∀ᵐ ω ∂P, M ω / N ω ≠ 0 ∧ M ω / N ω ≠ ⊤ := by
    filter_upwards [hfin] with ω hω
    exact ⟨ENNReal.div_ne_zero.mpr ⟨hω.1, hω.2.2.2⟩, ENNReal.div_ne_top hω.2.1 hω.2.2.1⟩
  refine ⟨E, (hMm.div hNm).ennreal_toReal.log,
    log_ratio_norm (hMm.div hNm) hratio hC hq hmom, ?_⟩
  have hst : 0 + 2 ≤ t + 1 := by linarith only [ht]
  obtain ⟨hFeq, _, _, hFcont⟩ := twoEndedConvex η d v l hw.d_pos hw.v_pos.le hdl Ω P ξ
    hξ.toIsWhiteNoise 0 (t + 1) hst
  filter_upwards [hfin, hνeq, hFeq, mass_full (η := η) hξ hw.d_pos hw.v_pos.le hdl hlt ht0 one_pos y hper hνeq]
    with ω hω hνω hFe hfull
  let I := ∫ x, heatKernel (t + 1) (y - x) *
    Real.exp (twoEndedHeight η d v ξ 0 (t + 1) x y ω - m) * Real.exp (H ω x - smoothedHeight 1 (H ω) 0)
  have hn := removed_mass hw.d_pos hw.v_pos.le hl0 hξ.measurable_uncurry ht y (H ω)
    (fun x => twoEndedHeight η d v ξ 0 (t + 1) x y ω)
    ((hFcont ω).comp (continuous_id.prodMk continuous_const)).measurable m ω hνω (fun x => hFe x y) hω.2.2.2
  change N ω = ENNReal.ofReal (Real.exp (m + smoothedHeight 1 (H ω) 0 -
    smoothedHeight (t + 1) (H ω) y) * I) at hn
  change 0 < I ∧ _
  have hI0 : 0 < I := by
    have H : N ω ≠ 0 := hω.2.2.1
    rw [hn, ne_eq, ENNReal.ofReal_eq_zero, not_le] at H
    exact pos_of_mul_pos_right H (Real.exp_pos _).le
  refine ⟨hI0, ?_⟩
  have hMs : M ω = ENNReal.ofReal (Real.exp (smoothedHeight 1 (flow η d v ξ 0 t (H ω) ω) y -
        smoothedHeight (t + 1) (H ω) y)) := by
    simpa only [M, ← mass_eq_pathMass] using hfull
  change smoothedHeight 1 (flow η d v ξ 0 t (H ω) ω) y =
    Real.log (M ω / N ω).toReal + m + smoothedHeight 1 (H ω) 0 + Real.log I
  have hm0 : 0 < (M ω).toReal := ENNReal.toReal_pos hω.1 hω.2.1
  have hn0 : 0 < (N ω).toReal := ENNReal.toReal_pos hω.2.2.1 hω.2.2.2
  rw [ENNReal.toReal_div, Real.log_div hm0.ne' hn0.ne', hMs, hn,
    ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (mul_pos (Real.exp_pos _) hI0).le,
    Real.log_mul (Real.exp_ne_zero _) hI0.ne', Real.log_exp, Real.log_exp]
  ring

end KPZ.BoundedInputProof.SmallTorus
