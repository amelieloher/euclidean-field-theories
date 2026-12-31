module

public import KPZ.Proofs.Foundations.Flow.Weak.OneStep
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import KPZ.Proofs.Foundations.Flow.Weak.Drift
import KPZ.Proofs.Foundations.Flow.Weak.Freeze
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Flow.Pullback.Blocks
import KPZ.Proofs.Foundations.Profile.Covariance
import Mathlib.MeasureTheory.Function.LpSeminorm.Trim

/-!
# Conditional one-step bounds

Apply the local Feynman–Kac expansion at a random height that is measurable for the
past. Adjacent noise strips are independent, since their common time slice is null.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Laplacian

namespace KPZ.Foundations

variable {l : ℝ≥0∞} {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}

omit m in
/-- The noise σ-algebra of a closed time interval. -/
public abbrev flowTimeSigma (ξ : NoiseSpace l → Ω → ℝ) (s t : ℝ) :=
  noiseSigma ξ (Icc s t ×ˢ (univ : Set Plane))

/-- The past and the next strip are independent even with their common endpoint included. -/
public theorem flowWeak_adjacent_indep (hξ : IsWhiteNoise l ξ P) (s q t : ℝ) :
    Indep (flowTimeSigma ξ s q) (flowTimeSigma ξ q t) P :=
  indep_of_indep_of_le_right (indep_of_indep_of_le_left (Pullback.time_indep hξ q)
    (Regional.noiseSigma_mono (fun _ hp => ⟨hp.1.2, hp.2⟩)))
    (Regional.noiseSigma_mono (fun _ hp => ⟨hp.1.1, hp.2⟩))

omit m in
/-- The noise at a fixed point belongs to the σ-algebra of its time strip. -/
public theorem flowWeak_noiseField_measurable (η : Mollifier) {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (s t : ℝ) (x : Plane) :
    Measurable[flowTimeSigma ξ s t] (noiseField η d v ξ s t x) := by
  let X := ContinuousMap.const ℝ x
  let k := pathProfile η d v l (Icc s t) X
  have hk : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ Icc s t ×ˢ (univ : Set Plane) → k p = 0 := by
    filter_upwards [Profile.ae_profile_eq η hd hv hl measurableSet_Icc
      isCompact_Icc.measure_lt_top X] with p hp hout
    have hnot : p.1 ∉ Icc s t := fun hmem => hout ⟨hmem, mem_univ _⟩
    change pathProfile η d v l (Icc s t) X p = _
    rw [hp, pathProfileFun, indicator_of_notMem hnot, mul_zero, zero_mul]
  exact Measurable.mono (comap_measurable (ξ k)) (le_iSup₂ (f := fun z _ =>
    MeasurableSpace.comap (ξ z) inferInstance) k hk) le_rfl

omit [IsProbabilityMeasure P] in
private theorem trim_memLp {m₂ : MeasurableSpace Ω} (h₂ : m₂ ≤ m) {f : Ω → ℝ}
    (hf : Measurable[m₂] f) (hLp : MemLp f 2 P) :
    MemLp f 2 (@Measure.trim Ω m₂ m P h₂) := by
  change eLpNorm f 2 (@Measure.trim Ω m₂ m P h₂) < ⊤
  rw [eLpNorm_trim h₂ hf.stronglyMeasurable]
  exact hLp

/-- Conditional version of the short-step expansion with bounds supplied by the
oscillation and derivative estimates for the initial random height. -/
public theorem flowWeak_conditional_step (η : Mollifier) {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (h2 : FlowBasic.Stmt) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ (s q τ : ℝ), 0 < τ → τ ≤ 1 → ∀ (x : Plane)
      (Y : Ω → Height), Measurable[flowTimeSigma ξ s q] Y →
      ∀ a b : Ω → ℝ,
      (∀ᵐ ω ∂P, IsPeriodic l (Y ω) ∧ ContDiff ℝ 3 (Y ω) ∧ osc (Y ω) ≤ a ω ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ 3 → ∀ y, ‖iteratedFDeriv ℝ i (Y ω) y‖ ≤ b ω) →
      let K := fun ω => C * Real.exp (N * a ω) * (1 + b ω) ^ N
      Integrable K P → (∀ᵐ ω ∂P, 0 ≤ K ω) →
      let D := fun ω => flow η d v ξ q (q + τ) (Y ω) ω x - Y ω x -
        noiseField η d v ξ q (q + τ) x ω
      MemLp D 2 P ∧ (∫ ω, D ω ^ 2 ∂P) ≤ (∫ ω, K ω ∂P) * τ ^ 2 ∧
      ∀ᵐ ω ∂P, |condExp (flowTimeSigma ξ s q) P D ω - τ *
        flowWeakDrift (pairPotential η d v 0) (Y ω, x)| ≤ K ω * τ ^ (3 / 2 : ℝ) := by
  obtain ⟨C, N, he⟩ := flowOneStep_of h2 η d v l hd hv hdl hlt
  have hC : 0 ≤ C := by
    let h : Height := ContinuousMap.const Plane 0
    have hp : IsPeriodic l h := fun _ _ _ => rfl
    have hs : ContDiff ℝ 3 h := contDiff_const
    have ho : osc h ≤ 0 := by
      change sSup (range (fun _ : Plane => (0 : ℝ))) - sInf (range (fun _ : Plane => (0 : ℝ))) ≤ 0
      rw [range_const, csSup_singleton, csInf_singleton, sub_self]
    have hb (i : ℕ) (hi : 1 ≤ i) (_ : i ≤ 3) (y : Plane) :
        ‖iteratedFDeriv ℝ i h y‖ ≤ 0 := by
      change ‖iteratedFDeriv ℝ i (fun _ : Plane => (0 : ℝ)) y‖ ≤ 0
      simp only [iteratedFDeriv_const_of_ne (Nat.ne_of_gt hi), Pi.zero_apply, norm_zero, le_rfl]
    have h := (he Ω P ξ hξ 0 0 h hp hs ho hb 0 1 zero_lt_one le_rfl 0).2.2
    simpa only [mul_zero, Real.exp_zero, mul_one, add_zero, one_pow] using
      (integral_nonneg (μ := P) (fun _ => sq_nonneg _)).trans h
  refine ⟨C, N, hC, fun s q τ hτ hτ₁ x Y hY a b hYb => ?_⟩
  dsimp only
  intro hK hKn
  let K := fun ω => C * Real.exp (N * a ω) * (1 + b ω) ^ N
  let D := fun ω => flow η d v ξ q (q + τ) (Y ω) ω x - Y ω x -
    noiseField η d v ξ q (q + τ) x ω
  have hwhite := hξ.toIsWhiteNoise
  let m₁ := flowTimeSigma ξ s q
  let m₂ := flowTimeSigma ξ q (q + τ)
  let : MeasurableSpace Ω := m
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hle₁ : m₁ ≤ m := Regional.noiseSigma_le (mΩ := m) (P := P) hwhite
  have hle₂ : m₂ ≤ m := Regional.noiseSigma_le (mΩ := m) (P := P) hwhite
  let μ := @Measure.trim Ω m₂ m P hle₂
  have hind : Indep m₁ m₂ P := @flowWeak_adjacent_indep l Ω m P _ ξ hwhite s q (q + τ)
  have hq : q ≤ q + τ := le_add_of_nonneg_right hτ.le
  obtain ⟨Ψ, hΨm, hΨ⟩ := (@h2 η d v l hd hv hdl hlt Ω m P _ ξ hξ q (q + τ) hq).2.1
  let F (p : Ω × Ω) :=
    Ψ ((q + τ, Y p.1), p.2) x - Y p.1 x - noiseField η d v ξ q (q + τ) x p.2
  have hF : Measurable[m₁.prod m₂] F := by
    let j (p : Ω × Ω) : (ℝ × Height) × Ω := ((q + τ, Y p.1), p.2)
    have hj : @Measurable _ _ (m₁.prod m₂) ((inferInstance : MeasurableSpace (ℝ × Height)).prod m₂) j :=
      (measurable_const.prodMk (hY.comp measurable_fst)).prodMk measurable_snd
    have heval : Measurable (fun h : Height => h x) := ContinuousMap.measurable_eval x
    have h₃ : Measurable[m₂] (noiseField η d v ξ q (q + τ) x) :=
      flowWeak_noiseField_measurable η hd hv hl q (q + τ) x
    exact ((heval.comp (hΨm.comp hj)).sub (heval.comp (hY.comp measurable_fst))).sub
      (h₃.comp measurable_snd)
  have hsec (z : Ω) : Measurable[m₂] (fun ω => F (z, ω)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hfreeze (h : Height) (hh : IsPeriodic l h) :
      ∀ᵐ ω ∂P, flow η d v ξ q (q + τ) h ω = Ψ ((q + τ, h), ω) :=
    (hΨ _ ⟨hq, le_rfl⟩).mono fun _ he' => he' h hh
  have heq : D =ᵐ[P] fun ω => F (ω, ω) := by
    filter_upwards [hYb, hΨ _ ⟨hq, le_rfl⟩] with ω hb' hω
    dsimp only [D, F]
    rw [hω (Y ω) hb'.1]
  have hbound : ∀ᵐ z ∂P, MemLp (fun ω => F (z, ω)) 2 μ ∧
      (∫ ω, F (z, ω) ^ 2 ∂μ) ≤ K z * τ ^ 2 ∧
      |(∫ ω, F (z, ω) ∂μ) - τ * flowWeakDrift (pairPotential η d v 0) (Y z, x)| ≤
        K z * τ ^ (3 / 2 : ℝ) := by
    filter_upwards [hYb] with z hz
    obtain ⟨hp, hs, ho, hd'⟩ := hz
    obtain ⟨hLp, hmean, hsq⟩ := @he Ω m P _ ξ hξ (a z) (b z) (Y z) hp hs ho hd' q τ hτ hτ₁ x
    let f := fun ω => flow η d v ξ q (q + τ) (Y z) ω x - Y z x -
      noiseField η d v ξ q (q + τ) x ω
    have hEq : f =ᵐ[P] fun ω => F (z, ω) := by
      filter_upwards [hfreeze (Y z) hp] with ω hω
      dsimp only [f, F]
      rw [hω]
    refine ⟨trim_memLp (P := P) hle₂ (hsec z) (hLp.ae_eq hEq), ?_, ?_⟩
    · have hEq₂ : (fun ω => f ω ^ 2) =ᵐ[P] fun ω => F (z, ω) ^ 2 :=
        hEq.mono fun ω hω => congrArg (· ^ 2) hω
      rw [← integral_trim (μ := P) hle₂ ((hsec z).pow_const 2).stronglyMeasurable,
        ← integral_congr_ae hEq₂]
      exact hsq
    · rw [← integral_trim (μ := P) hle₂ (hsec z).stronglyMeasurable, ← integral_congr_ae hEq,
        flowWeak_drift_eq (hs.of_le (by norm_num))]
      convert hmean using 2; ring
  obtain ⟨hLp, hsq, hcond⟩ := @flowWeak_freeze_step Ω m m₁ m₂ P _ hle₁ hle₂ hind F hF (fun z => K z * τ ^ 2)
    (hK.mul_const (τ ^ 2))
    (hKn.mono fun ω h => mul_nonneg h (sq_nonneg τ)) (hbound.mono fun _ h => h.1)
    (hbound.mono fun _ h => h.2.1)
  refine ⟨hLp.ae_eq heq.symm, ?_, ?_⟩
  · have heq₂ : (fun ω => D ω ^ 2) =ᵐ[P] fun ω => F (ω, ω) ^ 2 :=
      heq.mono fun ω hω => congrArg (· ^ 2) hω
    change (∫ ω, D ω ^ 2 ∂P) ≤ (∫ ω, K ω ∂P) * τ ^ 2
    rw [integral_congr_ae heq₂, ← integral_mul_const]
    exact hsq
  · filter_upwards [(condExp_congr_ae heq).trans hcond, hbound] with ω hω hb'
    exact hω ▸ hb'.2.2

end KPZ.Foundations
