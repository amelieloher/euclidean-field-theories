module

public import KPZ.Statements.Strong.BoxPlane
import KPZ.Proofs.Foundations.CellCoupling
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Sec08.Rough.Height
import KPZ.Proofs.Sec08.Rough.Ratio
import KPZ.Proofs.Strong.Size
import KPZ.Proofs.Strong.TorusPlane

/-!
# The gains of the torus converge in probability to those of the plane

Proof of `KPZ.Strong.TorusPlaneGain.Stmt` (paper 2, proof of Corollary 7.3,
`07-measurements.tex:200`: "Since `K_{0,t}(x,y) > 0`, `G^{(L)}_{0,t}(x,y) → G_{0,t}(x,y)` in
probability").

With `a, b` the two masses (the exponentials of the two gains) and `θ = 1 - e^{-ε}`: if
`b > κ` and `|a - b| < θκ` then `|log a - log b| < ε` (`abs_log_sub_lt`). So
`P[|G^{(l)} - G| ≥ ε] ≤ P[|G| ≥ log(1/κ)] + P[|a - b| ≥ θκ]`. The first term is at most
`E|G| / log(1/κ)`, and `E|G|` is the same for every white noise on the plane (`TwoEndedLaw`); it
is read off one reference noise (`Foundations.CellCoupling` at side `8`), before the side and the
coupling are chosen. The second term is at most `E|a - b|/(θκ) ≤ 2 P^{x,y}[exit]/(θκ)`
(`lintegral_abs_mass_sub_le`), small for large sides (`bridge_exit_small`).
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace KPZ.Strong

/-- If `b > κ > 0`, `a > 0` and `|a - b| < (1 - e^{-ε}) κ`, then `|log a - log b| < ε`. -/
public theorem abs_log_sub_lt {a b κ ε : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (ha : 0 < a)
    (hb : κ < b) (hab : |a - b| < (1 - Real.exp (-ε)) * κ) : |Real.log a - Real.log b| < ε := by
  have hb0 : 0 < b := hκ.trans hb
  have hθ0 : 0 ≤ 1 - Real.exp (-ε) := by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 hε.le)
    linarith
  have hθε : 1 - Real.exp (-ε) < ε := by
    have := Real.add_one_lt_exp (x := -ε) (by linarith)
    linarith
  have hab' : |a - b| < (1 - Real.exp (-ε)) * b :=
    hab.trans_le (mul_le_mul_of_nonneg_left hb.le hθ0)
  rw [abs_lt] at hab' ⊢
  rw [← Real.log_div ha.ne' hb0.ne']
  have hlo : Real.exp (-ε) < a / b := by
    rw [lt_div_iff₀ hb0]
    nlinarith
  have hhi : a / b - 1 < 1 - Real.exp (-ε) := by
    rw [div_sub_one hb0.ne', div_lt_iff₀ hb0]
    linarith
  constructor
  · have := Real.log_lt_log (Real.exp_pos _) hlo
    rw [Real.log_exp] at this
    exact this
  · have := Real.log_le_sub_one_of_pos (div_pos ha hb0)
    linarith

/-- **The gains of the torus converge in probability to those of the plane.** -/
public theorem torusPlaneGain : TorusPlaneGain.Stmt := by
  intro η d v hd hv s t hst x y ε hε
  have hst' : s < t := by linarith
  -- a reference white noise on the plane, and `m = E|G|`
  obtain ⟨Ω₀, m₀, P₀, -, ξ₀, hP₀, -, hξ₀, -⟩ :=
    Foundations.cellCoupling η 8 (by norm_num) (by simp)
  let _ : MeasurableSpace Ω₀ := m₀
  have _ := hP₀
  set m := ∫⁻ ω, ENNReal.ofReal |twoEndedHeight η d v ξ₀ s t x y ω| ∂P₀
  have hm : m ≠ ⊤ :=
    ((Foundations.twoEndedIntegrable η d v ⊤ hd hv le_top Ω₀ P₀ ξ₀ hξ₀.toIsWhiteNoise s t hst
      x y 1 (by simp)).integrable le_rfl).abs.lintegral_lt_top.ne
  set lam := 2 * m.toReal / ε + 1
  have hlam : 0 < lam := by positivity
  set κ := Real.exp (-lam)
  have hκ : 0 < κ := Real.exp_pos _
  set θ := 1 - Real.exp (-ε)
  have hθ : 0 < θ := by
    have := Real.exp_lt_one_iff.2 (show -ε < 0 by linarith)
    simp only [θ]
    linarith
  set ε' := ε * θ * κ / 4
  have hε' : 0 < ε' := by positivity
  obtain ⟨R₀, hR₀⟩ := bridge_exit_small s t x y hε'
  refine ⟨4 * max R₀ 0, ?_⟩
  intro l hlL hl hdl Ω _ P _ ξl ξ hξl hξ hc
  dsimp only at hc
  have hlR : R₀ ≤ l.toReal / 4 := by
    have h := (ENNReal.ofReal_le_iff_le_toReal hl.ne).1 hlL
    have := le_max_left R₀ 0
    linarith
  set ν : Kernel Ω (Plane × Plane) := Kernel.const Ω (Measure.dirac (x, y))
  set I := Icc (s + 1) (t - 1)
  set a := fun ω => (mass η d v ξl I s t ν ω).toReal
  set b := fun ω => (mass η d v ξ I s t ν ω).toReal
  -- the `L¹` bound
  have hL1 : ∫⁻ ω, ENNReal.ofReal |a ω - b ω| ∂P ≤ 2 * ENNReal.ofReal ε' := by
    refine (lintegral_abs_mass_sub_le hd hv hdl hξl hξ hst' (isActiveSet_Icc _ _) x y
      Metric.isClosed_closedBall hc).trans ?_
    gcongr
    refine (measure_mono fun X hX => ?_).trans (hR₀ _ hlR)
    obtain ⟨r, hr, hXr⟩ := hX
    exact ⟨r, hr.2, hXr⟩
  obtain ⟨hma, hpa, hfa, -⟩ := Rough.det_mass_facts (η := η) hd hv hdl hξl.toIsWhiteNoise
    (I := I) measurableSet_Icc hst' (x, y)
  obtain ⟨hmb, hpb, hfb, -⟩ := Rough.det_mass_facts (η := η) hd hv le_top hξ.toIsWhiteNoise
    (I := I) measurableSet_Icc hst' (x, y)
  have hfm : Measurable fun ω => ENNReal.ofReal |a ω - b ω| :=
    ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp (hma.ennreal_toReal.sub hmb.ennreal_toReal))
  -- Markov for `|a - b|`
  have hθκ : 0 < θ * κ := mul_pos hθ hκ
  have hM1 : P {ω | ENNReal.ofReal (θ * κ) ≤ ENNReal.ofReal |a ω - b ω|} ≤
      ENNReal.ofReal (ε / 2) := by
    refine (meas_ge_le_lintegral_div hfm.aemeasurable (by simpa using hθκ) ENNReal.ofReal_ne_top).trans ?_
    calc (∫⁻ ω, ENNReal.ofReal |a ω - b ω| ∂P) / ENNReal.ofReal (θ * κ)
        ≤ 2 * ENNReal.ofReal ε' / ENNReal.ofReal (θ * κ) := by gcongr
      _ = ENNReal.ofReal (ε / 2) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_div_of_pos hθκ]
        congr 1
        simp only [ε']
        field_simp
        ring
  -- Markov for `|G|`
  set G := twoEndedHeight η d v ξ s t x y
  have hGm : Measurable G :=
    (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ.toIsWhiteNoise s t hst).2.1 x y
  have hgm : Measurable fun ω => ENNReal.ofReal |G ω| := ENNReal.measurable_ofReal.comp
    (continuous_abs.measurable.comp hGm)
  have hmG : ∫⁻ ω, ENNReal.ofReal |G ω| ∂P = m := by
    have hmeas : Measurable fun z : ℝ => ENNReal.ofReal |z| :=
      ENNReal.measurable_ofReal.comp continuous_abs.measurable
    rw [← lintegral_map hmeas hGm, map_twoEndedHeight_congr_of hd hv hξ.toIsWhiteNoise
      hξ₀.toIsWhiteNoise hst x y, lintegral_map hmeas
      ((Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω₀ P₀ ξ₀ hξ₀.toIsWhiteNoise s t
        hst).2.1 x y)]
  have hM2 : P {ω | ENNReal.ofReal lam ≤ ENNReal.ofReal |G ω|} ≤ ENNReal.ofReal (ε / 2) := by
    refine (meas_ge_le_lintegral_div hgm.aemeasurable (by simpa using hlam)
      ENNReal.ofReal_ne_top).trans ?_
    rw [hmG, ← ENNReal.ofReal_toReal hm, ← ENNReal.ofReal_div_of_pos hlam]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hlam]
    have : 2 * m.toReal / ε * ε = 2 * m.toReal := div_mul_cancel₀ _ hε.ne'
    nlinarith [ENNReal.toReal_nonneg (a := m)]
  -- the inclusion
  have hGl := Rough.height_ae_eq_log_mass (η := η) hd hv hdl hξl.toIsWhiteNoise hst x y
  have hGp := Rough.height_ae_eq_log_mass (η := η) hd hv le_top hξ.toIsWhiteNoise hst x y
  have hincl : {ω | ε ≤ |twoEndedHeight η d v ξl s t x y ω - G ω|} ≤ᵐ[P]
      ({ω | ENNReal.ofReal lam ≤ ENNReal.ofReal |G ω|} ∪
        {ω | ENNReal.ofReal (θ * κ) ≤ ENNReal.ofReal |a ω - b ω|} : Set Ω) := by
    filter_upwards [hGl, hGp, hfa, hfb] with ω h1 h2' h3 h4 hω
    have h2 : G ω = Real.log (b ω) := h2'
    change ε ≤ |twoEndedHeight η d v ξl s t x y ω - G ω| at hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot
    obtain ⟨hG', hab⟩ := hnot
    rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)] at hG' hab
    have ha0 : 0 < a ω := ENNReal.toReal_pos (hpa ω).ne' h3
    have hb0 : 0 < b ω := ENNReal.toReal_pos (hpb ω).ne' h4
    have hbκ : κ < b ω := by
      have : Real.exp (G ω) = b ω := by rw [h2, Real.exp_log hb0]
      rw [← this]
      exact Real.exp_lt_exp.2 (by linarith [neg_abs_le (G ω)])
    have := abs_log_sub_lt hε hκ ha0 hbκ hab
    rw [h1, h2] at hω
    exact absurd hω (not_le.2 this)
  calc P {ω | ε ≤ |twoEndedHeight η d v ξl s t x y ω - G ω|}
      ≤ P ({ω | ENNReal.ofReal lam ≤ ENNReal.ofReal |G ω|} ∪
        {ω | ENNReal.ofReal (θ * κ) ≤ ENNReal.ofReal |a ω - b ω|}) := measure_mono_ae hincl
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        (measure_union_le _ _).trans (add_le_add hM2 hM1)
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

end KPZ.Strong
