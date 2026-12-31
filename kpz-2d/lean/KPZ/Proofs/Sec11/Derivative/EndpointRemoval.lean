module

public import KPZ.Statements.Sec11.PrelimitKernel
import KPZ.Proofs.Closed.RemovalPartRatio
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Sec08.CutBounds.Removal
import KPZ.Proofs.Sec08.Rough.Ratio
import KPZ.Proofs.Sec08.StationaryRemoval.Geometry
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Prescribed endpoints in the two removals -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.DerivativeProof

private theorem left_trim (s t : ℝ) :
    Icc (s + 1) (t - 1) \ middleHalf (s + 1 / 2) (s + 5 / 2) =ᵐ[volume]
      Icc (s + 2) (t - 1) := by
  have he : middleHalf (s + 1 / 2) (s + 5 / 2) = Icc (s + 1) (s + 2) := by
    unfold middleHalf
    congr 1 <;> ring
  rw [he, show Icc (s + 1) (t - 1) \ Icc (s + 1) (s + 2) = Ioc (s + 2) (t - 1) by
    ext z
    simp only [Set.mem_sdiff, mem_Icc, mem_Ioc, not_and, not_le]
    constructor <;> intro hz
    · exact ⟨hz.2 hz.1.1, hz.1.2⟩
    · exact ⟨⟨by linarith [hz.1], hz.2⟩, fun _ => hz.1⟩]
  exact Ioc_ae_eq_Icc

private theorem right_trim (s t : ℝ) :
    Icc (s + 2) t \ middleHalf (t - 3 / 2) (t + 1 / 2) =ᵐ[volume]
      Icc (s + 2) (t - 1) := by
  have he : middleHalf (t - 3 / 2) (t + 1 / 2) = Icc (t - 1) t := by
    unfold middleHalf
    congr 1 <;> ring
  rw [he, show Icc (s + 2) t \ Icc (t - 1) t = Ico (s + 2) (t - 1) by
    ext z
    simp only [Set.mem_sdiff, mem_Icc, mem_Ico, not_and, not_le]
    constructor <;> intro hz
    · refine ⟨hz.1.1, lt_of_not_ge ?_⟩
      intro h
      exact (hz.2 h).not_ge hz.1.2
    · exact ⟨⟨hz.1, by linarith [hz.2]⟩, fun h => (hz.2.not_ge h).elim⟩]
  exact Ico_ae_eq_Icc

private theorem tail_log_bound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) {C ε : ℝ}
    (hC : (∫⁻ ω, ENNReal.ofReal (Real.exp |f ω|) ∂P) ≤ ENNReal.ofReal C) :
    P {ω | ε < |f ω|} ≤ ENNReal.ofReal C / ENNReal.ofReal (Real.exp ε) := by
  let g (ω : Ω) := ENNReal.ofReal (Real.exp |f ω|)
  have hg : Measurable g := by simpa only [Real.norm_eq_abs] using hf.norm.exp.ennreal_ofReal
  refine (measure_mono (t := {ω | ENNReal.ofReal (Real.exp ε) ≤ g ω}) ?_).trans
    ((meas_ge_le_lintegral_div (μ := P) hg.aemeasurable
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).trans
      (by gcongr))
  intro ω hω
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (show ε < |f ω| from hω).le)

private theorem det_log_kernel {Ω : Type} [MeasurableSpace Ω] {η : Mollifier} {d v : ℝ}
    {l : ℝ≥0∞} (ξ : NoiseSpace l → Ω → ℝ) {s u : ℝ} (hsu : s < u) (x y : Plane)
    {I : Set ℝ} (ω : Ω)
    (hM : mass η d v ξ I s u (Kernel.const Ω (Measure.dirac (x, y))) ω ≠ 0)
    (hTop : mass η d v ξ I s u (Kernel.const Ω (Measure.dirac (x, y))) ω ≠ ⊤) :
    Real.log (transitionKernel η d v ξ I s u x y ω).toReal =
      Real.log (heatKernel (u - s) (y - x)) +
        Real.log (mass η d v ξ I s u (Kernel.const Ω (Measure.dirac (x, y))) ω).toReal := by
  have hp := Foundations.HeightHeat.kernel_pos (sub_pos.mpr hsu) (y - x)
  have hEq : transitionKernel η d v ξ I s u x y ω =
      ENNReal.ofReal (heatKernel (u - s) (y - x)) *
        mass η d v ξ I s u (Kernel.const Ω (Measure.dirac (x, y))) ω := by
    simp only [transitionKernel, mass, Kernel.const_apply, lintegral_dirac]
  rw [hEq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le,
    Real.log_mul hp.ne' (ENNReal.toReal_pos hM hTop).ne']

/-- The two one-sided convolutions have logarithms differing
by a random variable with a uniform exponential tail, before convolution errors
are compared with the unshifted and shifted slices. -/
public theorem endpoint_cut_log_tail (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : KernelScale Cw) (s t : ℝ), s + 4 ≤ t →
      ∀ (x y : Plane) (ε : ℝ),
        S.P {ω | ε < |Real.log (transitionKernel η S.d S.v S.ξ
          (Icc (s + 1) (t - 1)) s (t + 1) x y ω).toReal -
          Real.log (transitionKernel η S.d S.v S.ξ
            (Icc (s + 2) t) s (t + 1) x y ω).toReal|} ≤
          2 * (ENNReal.ofReal C / ENNReal.ofReal (Real.exp (ε / 2))) := by
  obtain ⟨C, hC, hcut⟩ := CutBounds.exp_log_ratio removal_partRatio η Cw hCw
  refine ⟨C, hC, ?_⟩
  intro S s t hst x y ε
  have hsu : s < t + 1 := by linarith
  have hdl : ENNReal.ofReal S.d ≤ S.side :=
    (ENNReal.ofReal_le_ofReal S.window.d_le_one).trans
      (by simpa only [ENNReal.ofReal_one] using (show (1 : ℝ≥0∞) ≤ S.side from
        (by norm_num : (1 : ℝ≥0∞) ≤ 8).trans S.side_ge))
  let I₁ := Icc (s + 1) (t - 1)
  let I₂ := Icc (s + 2) t
  let J := Icc (s + 2) (t - 1)
  let ν := Kernel.const S.Ω (Measure.dirac (x, y))
  let M (I : Set ℝ) := mass η S.d S.v S.ξ I s (t + 1) ν
  let L (I : Set ℝ) (ω : S.Ω) := Real.log (M I ω).toReal
  have hfacts (I : Set ℝ) (hI : MeasurableSet I) :=
    Rough.det_mass_facts (η := η) S.window.d_pos S.window.v_pos.le hdl S.white.toIsWhiteNoise
      hI hsu (x, y)
  have hm (I : Set ℝ) (hI : MeasurableSet I) : Measurable (L I) :=
    (hfacts I hI).1.ennreal_toReal.log
  have hsame {I : Set ℝ} {a b : ℝ} (hI : MeasurableSet I)
      (he : (I \ middleHalf a b) =ᵐ[volume] J) (ω : S.Ω) :
      L (I \ middleHalf a b) ω = L J ω := by
    change Real.log (M (I \ middleHalf a b) ω).toReal = Real.log (M J ω).toReal
    change Real.log (mass η S.d S.v S.ξ _ s (t + 1) ν ω).toReal =
      Real.log (mass η S.d S.v S.ξ _ s (t + 1) ν ω).toReal
    simp only [mass_eq_pathMass]
    rw [Foundations.StationaryRemovalProof.pathMass_congr_active S.window.d_pos S.window.v_pos.le
      ((by norm_num : (0 : ℝ≥0∞) < 8).trans_le S.side_ge)
      (hI.diff (show MeasurableSet (middleHalf a b) from measurableSet_Icc))
      (show MeasurableSet J from measurableSet_Icc) he s (t + 1) ν 1 ω]
  have hleft := hcut S.d S.v S.window.toWindow S.side S.side_ge hdl S.Ω S.P S.ξ S.white
    I₁ s (t + 1) hsu measurableSet_Icc (Metric.isBounded_Icc _ _) x y
    (s + 1 / 2) (s + 5 / 2) (by linarith) (by linarith) (by linarith) (by linarith)
  change (∫⁻ ω, ENNReal.ofReal (Real.exp
    |L I₁ ω - L (I₁ \ middleHalf (s + 1 / 2) (s + 5 / 2)) ω|) ∂S.P) ≤ _ at hleft
  have hleft_eq (ω : S.Ω) := hsame (I := I₁) measurableSet_Icc (left_trim s t) ω
  simp_rw [hleft_eq] at hleft
  have hright := hcut S.d S.v S.window.toWindow S.side S.side_ge hdl S.Ω S.P S.ξ S.white
    I₂ s (t + 1) hsu measurableSet_Icc (Metric.isBounded_Icc _ _) x y
    (t - 3 / 2) (t + 1 / 2) (by linarith) (by linarith) (by linarith) (by linarith)
  change (∫⁻ ω, ENNReal.ofReal (Real.exp
    |L I₂ ω - L (I₂ \ middleHalf (t - 3 / 2) (t + 1 / 2)) ω|) ∂S.P) ≤ _ at hright
  have hright_eq (ω : S.Ω) := hsame (I := I₂) measurableSet_Icc (right_trim s t) ω
  simp_rw [hright_eq] at hright
  let f₁ (ω : S.Ω) := L I₁ ω - L J ω
  let f₂ (ω : S.Ω) := L I₂ ω - L J ω
  have h₁ := tail_log_bound (ε := ε / 2)
    ((hm I₁ measurableSet_Icc).sub (hm J measurableSet_Icc)) hleft
  have h₂ := tail_log_bound (ε := ε / 2)
    ((hm I₂ measurableSet_Icc).sub (hm J measurableSet_Icc)) hright
  have hinc : ∀ᵐ ω ∂S.P,
      ω ∈ {ω | ε < |Real.log (transitionKernel η S.d S.v S.ξ I₁ s (t + 1) x y ω).toReal -
        Real.log (transitionKernel η S.d S.v S.ξ I₂ s (t + 1) x y ω).toReal|} →
      ω ∈ {ω | ε / 2 < |f₁ ω|} ∪ {ω | ε / 2 < |f₂ ω|} := by
    filter_upwards [(hfacts I₁ measurableSet_Icc).2.2.1, (hfacts I₂ measurableSet_Icc).2.2.1]
      with ω htop₁ htop₂ hh
    change ε < |Real.log (transitionKernel η S.d S.v S.ξ I₁ s (t + 1) x y ω).toReal -
      Real.log (transitionKernel η S.d S.v S.ξ I₂ s (t + 1) x y ω).toReal| at hh
    rw [det_log_kernel S.ξ hsu x y ω ((hfacts I₁ measurableSet_Icc).2.1 ω).ne' htop₁,
      det_log_kernel S.ξ hsu x y ω ((hfacts I₂ measurableSet_Icc).2.1 ω).ne' htop₂] at hh
    change ε < |Real.log (heatKernel (t + 1 - s) (y - x)) + L I₁ ω -
      (Real.log (heatKernel (t + 1 - s) (y - x)) + L I₂ ω)| at hh
    rw [show _ + L I₁ ω - (_ + L I₂ ω) = f₁ ω - f₂ ω by dsimp [f₁, f₂]; abel] at hh
    have hab := hh.trans_le (abs_sub _ _)
    change ε / 2 < |f₁ ω| ∨ ε / 2 < |f₂ ω|
    by_contra! h
    linarith [h.1, h.2]
  exact (measure_mono_ae hinc).trans ((measure_union_le _ _).trans
    (by simpa only [two_mul, f₁, f₂, Pi.sub_apply] using add_le_add h₁ h₂))

end KPZ.DerivativeProof
