module

public import KPZ.Statements.Foundations.Kernel
import KPZ.Proofs.Foundations.Flow.Weak.Drift
import KPZ.Proofs.Foundations.Flow.Weak.SmoothingInput
import KPZ.Proofs.Foundations.Flow.Weak.TimeMeasurable
import KPZ.Proofs.Foundations.Flow.Stationary.SmoothMeasurable
import KPZ.Proofs.Foundations.Flow.Tools.HeightLaw
import Mathlib.MeasureTheory.Integral.Prod

/-!
# An integrable spatial bound on the mild drift

The gradients at a countable dense set give a measurable supremum. At the
times where the height is smooth this supremum bounds the gradient at
every point. The window smoothing estimates control its time integral.
-/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal

namespace KPZ.Foundations

/-- On a positive-time slab, the spatial supremum of the squared gradient has
a pathwise integrable bound, also for a random periodic initial height. -/
public theorem flowMild_drift_bound {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (h1 : FlowSmoothing.Stmt) (h2 : FlowBasic.Stmt)
    {s r t : ℝ} (hsr : s < r) {h : Ω → Height} (hh : Measurable h)
    (hp : ∀ᵐ ω ∂P, IsPeriodic l (h ω)) :
    ∃ B : ℝ × Ω → ℝ, Measurable B ∧
      ∀ᵐ ω ∂P, IntegrableOn (fun q => B (q, ω)) (Icc r t) ∧
        ∀ᵐ q ∂volume.restrict (Icc r t),
          let u := flow η d v ξ s q (h ω) ω
          IsPeriodic l u ∧ ContDiff ℝ (⊤ : ℕ∞) u ∧
            ∀ x, ‖fderiv ℝ u x‖ ^ 2 ≤ B (q, ω) := by
  let T : Measure ℝ := volume.restrict (Icc r t)
  let : IsFiniteMeasure T := ⟨by
    dsimp only [T]
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩
  let H (p : ℝ × Ω) := flow η d v ξ s (max p.1 s) (h p.2) p.2
  obtain ⟨x, hx⟩ := exists_dense_seq Plane
  let b (p : ℝ × Ω) (i : ℕ) := ‖fderiv ℝ (H p) (x i)‖ ^ 2
  let E (p : ℝ × Ω) := ⨆ i : ℕ, ENNReal.ofReal (b p i)
  let B (p : ℝ × Ω) := (E p).toReal
  have hf := flowWeak_measurable_clamped_flow (ξ := ξ) η hd hv hdl hξ.measurable_uncurry s
  have harg : Measurable (fun p : ℝ × Ω => ((p.1, h p.2), p.2)) :=
    (measurable_fst.prodMk (hh.comp measurable_snd)).prodMk measurable_snd
  have hHm : Measurable H := hf.comp harg
  have hb (i : ℕ) : Measurable (fun p => b p i) :=
    ((flowWeak_measurable_fderiv.comp (hHm.prodMk measurable_const)).norm).pow_const 2
  have hEm : Measurable E := Measurable.iSup fun i => (hb i).ennreal_ofReal
  have hBm : Measurable B := hEm.ennreal_toReal
  obtain ⟨C, hC, hS⟩ := flowWeak_smoothing_input η hd hv hdl hlt hξ h1 h2 hsr 1
  have htime : ∀ᵐ q ∂T, q ∈ Icc r t := ae_restrict_mem measurableSet_Icc
  have hrow (q : ℝ) (hq : r ≤ q) :
      Integrable (fun ω => B (q, ω)) P ∧ (∫ ω, ‖B (q, ω)‖ ∂P) ≤ C 2 ∧
      ∀ᵐ ω ∂P, IsPeriodic l (H (q, ω)) ∧ ContDiff ℝ (⊤ : ℕ∞) (H (q, ω)) ∧ E (q, ω) < ⊤ := by
    obtain ⟨A, _, hAi, hgood⟩ := hS q hq
    have hsq := hsr.le.trans hq
    have hper := (h2 η d v l hd hv hdl hlt Ω P ξ hξ s q hsq).2.2.1
    have ha : ∀ᵐ ω ∂P, IsPeriodic l (H (q, ω)) ∧ ContDiff ℝ (⊤ : ℕ∞) (H (q, ω)) ∧
        E (q, ω) ≤ ENNReal.ofReal (Real.exp ((2 : ℝ) * A ω)) := by
      filter_upwards [hgood, hp, hper] with ω hw hpω hp'
      have hs := hw (h ω) hpω
      refine ⟨?_, ?_, iSup_le fun i => ENNReal.ofReal_le_ofReal ?_⟩
      · simpa only [H, max_eq_left hsq] using (hp' (h ω) hpω).1
      · simpa only [H, max_eq_left hsq] using hs.2.2.1
      · have hb' := hs.2.2.2 1 (by decide) (by decide) (x i)
        rw [norm_iteratedFDeriv_one] at hb'
        have hh' := pow_le_pow_left₀ (norm_nonneg _) hb' 2
        rw [pow_two (Real.exp _), ← Real.exp_add, ← two_mul] at hh'
        simpa only [b, H, max_eq_left hsq] using hh'
    have hle : ∀ᵐ ω ∂P, ‖B (q, ω)‖ ≤ Real.exp ((2 : ℝ) * A ω) := by
      filter_upwards [ha] with ω ⟨_, _, he⟩
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, ← ENNReal.toReal_ofReal (Real.exp_pos _).le]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    have hAi' : Integrable (fun ω => Real.exp ((2 : ℝ) * A ω)) P := by simpa using (hAi 2).1
    have hB := hAi'.mono' (hBm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable hle
    refine ⟨hB, (integral_mono_ae hB.norm hAi' hle).trans (by simpa using (hAi 2).2), ?_⟩
    exact ha.mono fun ω ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, h₃.trans_lt ENNReal.ofReal_lt_top⟩
  have hBi : Integrable B (T.prod P) := by
    refine (integrable_prod_iff hBm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact htime.mono fun q hq => (hrow q hq.1).1
    · refine Integrable.of_bound ((hBm.norm.stronglyMeasurable.integral_prod_right'
        (ν := P)).aestronglyMeasurable) (C 2) ?_
      filter_upwards [htime] with q hq
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      exact (hrow q hq.1).2.1
  have hset : MeasurableSet {p | IsPeriodic l (H p) ∧ ContDiff ℝ (⊤ : ℕ∞) (H p) ∧ E p < ⊤} :=
    (hHm (Tools.measurableSet_isPeriodic l)).inter
      ((hHm StationaryProof.measurableSet_smooth).inter (measurableSet_lt hEm measurable_const))
  have hs := (Measure.ae_ae_comm (μ := T) (ν := P) hset).mp
    (htime.mono fun q hq => (hrow q hq.1).2.2)
  refine ⟨B, hBm, ?_⟩
  filter_upwards [hBi.prod_left_ae, hs] with ω hBiω hsω
  refine ⟨hBiω, ?_⟩
  filter_upwards [htime, hsω] with q hq ⟨hp', hsm, hfin⟩
  have he : H (q, ω) = flow η d v ξ s q (h ω) ω := by simp only [H, max_eq_left (hsr.le.trans hq.1)]
  rw [← he]
  refine ⟨hp', hsm, fun y => ?_⟩
  have hc : Continuous (fun x => ‖fderiv ℝ (H (q, ω)) x‖ ^ 2) :=
    ((hsm.continuous_fderiv (by simp)).norm).pow 2
  refine hx.induction_on y (isClosed_le hc continuous_const) fun i => ?_
  have hi := ENNReal.toReal_mono hfin.ne (le_iSup (fun i => ENNReal.ofReal (b (q, ω) i)) i)
  rwa [ENNReal.toReal_ofReal (sq_nonneg _)] at hi

end KPZ.Foundations
