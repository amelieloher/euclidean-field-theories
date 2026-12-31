module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Measurable Picard iteration for additive continuous forcing, P2:L2570. -/

public section

open MeasureTheory Filter Set Finset
open scoped Topology

namespace SigmaModel.EuclidFlowTools

noncomputable section

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def picard (F : E → E) (A : Ω → ℝ → E) : ℕ → Ω → ℝ → E
  | 0 => fun p t => A p (max t 0)
  | n+1 => fun p t => A p (max t 0) + ∫ s in 0..max t 0, F (picard F A n p s)

private theorem picard_continuous {F : E → E} {A : Ω → ℝ → E}
    (hF : Continuous F) (hA : ∀ p, Continuous (A p)) (n : ℕ) (p : Ω) :
    Continuous (picard F A n p) := by
  induction n with
  | zero => exact (hA p).comp (continuous_id.max continuous_const)
  | succ n ih =>
    exact ((hA p).comp (continuous_id.max continuous_const)).add
      ((intervalIntegral.continuous_primitive
        (fun a b => (hF.comp ih).intervalIntegrable a b) 0).comp
        (continuous_id.max continuous_const))

private theorem picard_clamp (F : E → E) (A : Ω → ℝ → E) (n : ℕ) (p : Ω) (t : ℝ) :
    picard F A n p t = picard F A n p (max t 0) := by
  cases n <;> simp [picard]

private theorem picard_measurable [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {F : E → E} {A : Ω → ℝ → E}
    (hF : Continuous F) (hA : Measurable (Function.uncurry A)) (n : ℕ) :
    Measurable (Function.uncurry (picard F A n)) := by
  have hbase : Measurable (fun p : Ω × ℝ => A p.1 (max p.2 0)) :=
    hA.comp (measurable_fst.prodMk (measurable_snd.max measurable_const))
  induction n with
  | zero => exact hbase
  | succ n ih =>
    have hset : MeasurableSet {q : (Ω × ℝ) × ℝ | 0 < q.2 ∧ q.2 ≤ max q.1.2 0} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd ((measurable_snd.comp measurable_fst).max
          measurable_const))
    have hfun : Measurable (fun q : (Ω × ℝ) × ℝ => F (picard F A n q.1.1 q.2)) :=
      hF.measurable.comp (ih.comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    have hi := ((hfun.indicator hset).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure ℝ))).measurable
    apply hbase.add
    convert hi using 1
    ext q
    change (∫ s in 0..max q.2 0, F (picard F A n q.1 s)) =
      ∫ s, Set.indicator {q : (Ω × ℝ) × ℝ | 0 < q.2 ∧ q.2 ≤ max q.1.2 0}
        (fun q => F (picard F A n q.1.1 q.2)) (q,s)
    rw [intervalIntegral.integral_of_le (le_max_right ..), ← integral_indicator
      measurableSet_Ioc]
    rfl

private theorem picard_bound {F : E → E} {A : Ω → ℝ → E} {L : NNReal}
    (hF : LipschitzWith L F) (hA : ∀ p, Continuous (A p)) (p : Ω)
    {T : ℝ} :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n t, t ∈ Set.Icc 0 T →
      ‖picard F A (n+1) p t - picard F A n p t‖ ≤
        M * (L : ℝ)^n * t^n / n.factorial := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((picard_continuous hF.continuous hA 1 p).sub
      (picard_continuous hF.continuous hA 0 p)).continuousOn
      (s := Set.Icc 0 T)
  refine ⟨max M 0, le_max_right .., ?_⟩
  intro n
  induction n with
  | zero =>
    intro t ht
    simpa using (hM t ht).trans (le_max_left M 0)
  | succ n ih =>
    intro t ht
    have hcont (k : ℕ) : Continuous (fun s => F (picard F A k p s)) :=
      hF.continuous.comp (picard_continuous hF.continuous hA k p)
    have he : picard F A (n+2) p t - picard F A (n+1) p t =
        ∫ s in 0..t, F (picard F A (n+1) p s) - F (picard F A n p s) := by
      change (A p (max t 0) + ∫ s in 0..max t 0, F (picard F A (n+1) p s)) -
        (A p (max t 0) + ∫ s in 0..max t 0, F (picard F A n p s)) = _
      rw [max_eq_left ht.1]
      rw [intervalIntegral.integral_sub (f := fun s => F (picard F A (n+1) p s))
        (g := fun s => F (picard F A n p s))
        ((hcont (n+1)).intervalIntegrable 0 t) ((hcont n).intervalIntegrable 0 t)]
      abel
    rw [he]
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
    calc
      _ ≤ ∫ s in 0..t, ((L : ℝ) * max M 0 * (L : ℝ)^n / n.factorial) * s^n := by
        apply intervalIntegral.integral_mono_on ht.1
        · exact ((hcont (n+1)).sub (hcont n)).norm.intervalIntegrable ..
        · exact (continuous_const.mul (continuous_id.pow n)).intervalIntegrable ..
        · intro s hs
          refine (hF.norm_sub_le ..).trans ?_
          have h := mul_le_mul_of_nonneg_left (ih s ⟨hs.1,hs.2.trans ht.2⟩) L.coe_nonneg
          convert h using 1; ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
        have hn : (n.factorial : ℝ) ≠ 0 := by positivity
        have hn' : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring

private def picardLimit (F : E → E) (A : Ω → ℝ → E) (p : Ω) (t : ℝ) : E :=
  picard F A 0 p t + ∑' n, (picard F A (n+1) p t - picard F A n p t)

private theorem picard_uniform [CompleteSpace E] {F : E → E} {A : Ω → ℝ → E}
    {L : NNReal} (hF : LipschitzWith L F) (hA : ∀ p, Continuous (A p)) (p : Ω)
    {T : ℝ} (hT : 0 ≤ T) :
    TendstoUniformlyOn (fun n => picard F A n p) (picardLimit F A p) atTop (Set.Iic T) := by
  obtain ⟨M, hM, hbound⟩ := picard_bound hF hA p (T := T)
  have hs : Summable (fun n : ℕ => M * ((L : ℝ) * T)^n / n.factorial) := by
    simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial ((L : ℝ) * T)).mul_left M
  have hu := tendstoUniformlyOn_tsum_nat
    (f := fun n t => picard F A (n+1) p t - picard F A n p t) (s := Set.Iic T) hs
    (fun n t ht => by
      rw [picard_clamp F A (n+1) p t, picard_clamp F A n p t]
      refine (hbound n (max t 0) ⟨le_max_right .., max_le ht hT⟩).trans ?_
      rw [mul_pow, ← mul_assoc]
      gcongr
      exact max_le ht hT)
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro ε hε
  filter_upwards [hu ε hε] with n hn t ht
  specialize hn t ht
  rw [Finset.sum_range_sub (fun n => picard F A n p t), dist_eq_norm] at hn
  rw [dist_eq_norm]
  convert hn using 1
  congr 1
  dsimp [picardLimit]
  abel

private theorem picard_limit_continuous [CompleteSpace E] {F : E → E} {A : Ω → ℝ → E}
    {L : NNReal} (hF : LipschitzWith L F) (hA : ∀ p, Continuous (A p)) (p : Ω) :
    Continuous (picardLimit F A p) := by
  rw [continuous_iff_continuousAt]
  intro t
  let T := max t 0 + 1
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have ht : t < T := by dsimp [T]; linarith [le_max_left t 0]
  have hc := (picard_uniform hF hA p hT).continuousOn
    (Frequently.of_forall fun n => (picard_continuous hF.continuous hA n p).continuousOn)
  exact (hc t ht.le).continuousAt (Iic_mem_nhds ht)

private theorem picard_limit_eq [CompleteSpace E] {F : E → E} {A : Ω → ℝ → E}
    {L : NNReal} (hF : LipschitzWith L F) (hA : ∀ p, Continuous (A p)) (p : Ω)
    (t : ℝ) (ht : 0 ≤ t) :
    picardLimit F A p t = A p t + ∫ s in 0..t, F (picardLimit F A p s) := by
  have hu := picard_uniform hF hA p ht
  have hc := picard_limit_continuous hF hA p
  have hi : Tendsto (fun n => ∫ s in 0..t, F (picard F A n p s)) atTop
      (𝓝 (∫ s in 0..t, F (picardLimit F A p s))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hδ : 0 < ε / ((1 + (L : ℝ)) * (1 + t)) := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hu) _ hδ)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm, ← intervalIntegral.integral_sub
      (f := fun s => F (picard F A n p s))
      (g := fun s => F (picardLimit F A p s))
      ((hF.continuous.comp (picard_continuous hF.continuous hA n p)).intervalIntegrable 0 t)
      ((hF.continuous.comp hc).intervalIntegrable 0 t)]
    have hnorm : ∀ s ∈ Set.uIoc 0 t,
        ‖F (picard F A n p s) - F (picardLimit F A p s)‖ ≤
          (L : ℝ) * (ε / ((1 + (L : ℝ)) * (1 + t))) := by
      intro s hs
      rw [uIoc_of_le ht] at hs
      refine (hF.norm_sub_le ..).trans ?_
      apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
      have h := hN n hn s hs.2
      rw [dist_comm, dist_eq_norm] at h
      exact h.le
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hnorm).trans_lt ?_
    rw [sub_zero, abs_of_nonneg ht]
    have hden : 0 < (1 + (L : ℝ)) * (1 + t) := by positivity
    rw [mul_comm (L : ℝ), div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith [L.coe_nonneg]
  have he : Tendsto (fun n => picard F A (n+1) p t) atTop
      (𝓝 (picardLimit F A p t)) :=
    (hu.tendsto_at (by exact le_rfl)).comp (tendsto_add_atTop_nat 1)
  have he' : Tendsto (fun n => picard F A (n+1) p t) atTop
      (𝓝 (A p t + ∫ s in 0..t, F (picardLimit F A p s))) := by
    simpa only [picard, max_eq_left ht] using tendsto_const_nhds.add hi
  exact tendsto_nhds_unique he he'

/-- The additive integral equation with a globally Lipschitz drift has a jointly measurable
continuous solution, for an arbitrary jointly measurable continuous forcing. -/
theorem measurable_additive_integral_solution [CompleteSpace E] [MeasurableSpace Ω]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {F : E → E} {A : Ω → ℝ → E} {L : NNReal}
    (hF : LipschitzWith L F) (hA : ∀ p, Continuous (A p))
    (hm : Measurable (Function.uncurry A)) :
    ∃ X : Ω → ℝ → E, Measurable (Function.uncurry X) ∧
      (∀ p, Continuous (X p)) ∧
      ∀ p t, 0 ≤ t → X p t = A p t + ∫ s in 0..t, F (X p s) := by
  refine ⟨picardLimit F A, ?_, picard_limit_continuous hF hA,
    picard_limit_eq hF hA⟩
  exact (picard_measurable hF.continuous hm 0).add
    (Measurable.tsum fun n => (picard_measurable hF.continuous hm (n+1)).sub
      (picard_measurable hF.continuous hm n))

/-- Uniqueness for the additive integral equation on nonnegative times. -/
theorem additive_integral_unique [CompleteSpace E] {F : E → E} {A X Y : ℝ → E}
    {L : NNReal} (hF : LipschitzWith L F) (hX : Continuous X) (hY : Continuous Y)
    (hx : ∀ t, 0 ≤ t → X t = A t + ∫ s in 0..t, F (X s))
    (hy : ∀ t, 0 ≤ t → Y t = A t + ∫ s in 0..t, F (Y s))
    (t : ℝ) (ht : 0 ≤ t) : X t = Y t := by
  have hd : Continuous (fun s => F (X s) - F (Y s)) :=
    (hF.continuous.comp hX).sub (hF.continuous.comp hY)
  have he (s : ℝ) (hs : 0 ≤ s) :
      X s - Y s = ∫ r in 0..s, F (X r) - F (Y r) := by
    rw [hx s hs, hy s hs, intervalIntegral.integral_sub
      (f := fun r => F (X r)) (g := fun r => F (Y r))
      ((hF.continuous.comp hX).intervalIntegrable ..)
      ((hF.continuous.comp hY).intervalIntegrable ..)]
    abel
  apply sub_eq_zero.mp
  refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f' := fun s => F (X s) - F (Y s)) (K := (L : ℝ)) (a := 0) (b := t)
    (hX.sub hY).continuousOn (fun s hs => ?_) (by change X 0 - Y 0 = 0; rw [he 0 le_rfl]; simp)
    (fun s _ => hF.norm_sub_le ..) t ⟨ht,le_rfl⟩
  apply (intervalIntegral.integral_hasDerivAt_right
    (hd.intervalIntegrable 0 s) hd.stronglyMeasurable.stronglyMeasurableAtFilter
    hd.continuousAt).hasDerivWithinAt.congr
  · intro r hr
    exact he r (hs.1.trans hr)
  · exact he s hs.1

/-- Stability for the common additive forcing and two initial conditions. -/
theorem additive_integral_stable [CompleteSpace E] {F : E → E} {A X Y : ℝ → E}
    {L : NNReal} (hF : LipschitzWith L F) (hX : Continuous X) (hY : Continuous Y)
    {x y : E}
    (hx : ∀ t, 0 ≤ t → X t = x + A t + ∫ s in 0..t, F (X s))
    (hy : ∀ t, 0 ≤ t → Y t = y + A t + ∫ s in 0..t, F (Y s))
    (t : ℝ) (ht : 0 ≤ t) : ‖X t - Y t‖ ≤ ‖x-y‖ * Real.exp (L * t) := by
  have hd : Continuous (fun s => F (X s) - F (Y s)) :=
    (hF.continuous.comp hX).sub (hF.continuous.comp hY)
  have he (s : ℝ) (hs : 0 ≤ s) :
      X s - Y s = x-y + ∫ r in 0..s, F (X r) - F (Y r) := by
    rw [hx s hs, hy s hs, intervalIntegral.integral_sub
      (f := fun r => F (X r)) (g := fun r => F (Y r))
      ((hF.continuous.comp hX).intervalIntegrable ..)
      ((hF.continuous.comp hY).intervalIntegrable ..)]
    abel
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun s => X s - Y s) (f' := fun s => F (X s) - F (Y s))
    (K := (L : ℝ)) (δ := ‖x-y‖) (ε := 0) (a := 0) (b := t) (hX.sub hY).continuousOn
    (fun s hs => ?_) (by simp [he 0 le_rfl])
    (fun s _ => by simpa using hF.norm_sub_le (X s) (Y s)) t ⟨ht,le_rfl⟩
  · simpa [gronwallBound_ε0] using h
  · apply ((intervalIntegral.integral_hasDerivAt_right
      (hd.intervalIntegrable 0 s) hd.stronglyMeasurable.stronglyMeasurableAtFilter
      hd.continuousAt).const_add (x-y)).hasDerivWithinAt.congr
    · intro r hr
      exact he r (hs.1.trans hr)
    · exact he s hs.1

end
end SigmaModel.EuclidFlowTools
