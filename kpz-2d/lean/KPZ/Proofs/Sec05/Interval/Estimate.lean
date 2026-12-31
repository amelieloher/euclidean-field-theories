module

public import KPZ.Proofs.Sec05.Interval.ErrorBound
public import KPZ.Proofs.Sec05.Interval.Envelope
public import KPZ.Proofs.Sec05.Interval.Evolution
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-!
# One-interval estimate before choosing the cutoff exponents

The coefficientwise uniform bound follows from the drift estimates and
the time and noise averages in Step 4 of the proof of Proposition 5.15.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Interval

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height}

private theorem sum_bound_form (i : ℕ) (g : ℕ → ℝ≥0∞) (L : ℝ≥0∞) :
    (∑ j ∈ Finset.range (i+1), if j = i then L else g j) = L + ∑ j ∈ Finset.range i, g j := by
  rw [Finset.sum_range_succ, ite_eq_left rfl]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [ite_eq_right (Finset.mem_range.mp hj).ne]

private theorem observed_moment (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hμ : IsStationaryLaw η d v l μ) [IsProbabilityMeasure P]
    (hξ : IsRegularWhiteNoise l ξ P) {S t p : ℝ} (ht : 0 ≤ t) (htS : t < S)
    (hp : 0 < p) {Y : Height × Ω → ℝ≥0∞} (hY : Measurable Y) {H C : ℝ≥0∞}
    (hH : eLpNorm' Y (2*p) (μ.prod P) ≤ H) (f : Measure Plane → ℝ≥0∞)
    (hf : Measurable (fun q : ℝ × Height => f (maximiser q.1 q.2 0)))
    (hC : eLpNorm' (fun h : Height => f (maximiser (S-t) h 0)) (2*p) μ ≤ C) :
    eLpNorm' (fun q : Height × Ω => Y q *
      f (maximiser (S-max 0 t) (flow η d v ξ 0 (max 0 t) q.1 q.2) 0)) p (μ.prod P) ≤ H*C := by
  let W (q : Height × Ω) := f (maximiser (S-max 0 t) (flow η d v ξ 0 (max 0 t) q.1 q.2) 0)
  let z (q : Height × Ω) : ℝ × (Height × Ω) := (t,q)
  have hz : Measurable z := measurable_prodMk_left
  let V (q : ℝ × (Height × Ω)) := f (maximiser (S-max 0 q.1)
    (flow η d v ξ 0 (max 0 q.1) q.2.1 q.2.2) 0)
  have hv' : Measurable V := measurable_flow_observable (η := η) (F := f) hd hv hdl hξ S hf
  have hw : Measurable W := by
    change Measurable (V ∘ z)
    exact hv'.comp hz
  change eLpNorm' (fun q => Y q * W q) p (μ.prod P) ≤ _
  refine (ennNorm_mul hp hY hw).trans (mul_le_mul' hH ?_)
  let u (h : Height) := (S-t,h)
  have hu : Measurable u := measurable_const.prodMk measurable_id
  have hf' : Measurable (fun h : Height => f (maximiser (S-t) h 0)) := by
    change Measurable ((fun q : ℝ × Height => f (maximiser q.1 q.2 0)) ∘ u)
    exact hf.comp hu
  let W' (q : Height × Ω) := f (maximiser (S-t) (flow η d v ξ 0 t q.1 q.2) 0)
  have hW : W = W' := by
    funext q
    exact congrArg (fun r : ℝ => f (maximiser (S-r) (flow η d v ξ 0 r q.1 q.2) 0)) (max_eq_right ht)
  have he : eLpNorm' W' (2*p) (μ.prod P) =
      eLpNorm' (fun h : Height => f (maximiser (S-t) h 0)) (2*p) μ :=
    norm_flow_observable (F := f) hd hv hdl hlt hμ hξ ht (sub_pos.mpr htS) hf' (2*p)
  exact (congrArg (fun g => eLpNorm' g (2*p) (μ.prod P)) hW).le.trans (he.le.trans hC)

public theorem interval_estimate (h1 : ValueAlongFlow.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 1 ≤ l) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hμ : IsStationaryLaw η d v l μ) [IsProbabilityMeasure P] (hξ : IsRegularWhiteNoise l ξ P)
    {s T : ℝ} (hs : 0 < s) (hT : 0 ≤ T) (hT₁ : T ≤ 1) {D : ℕ → ℝ} (hD : ∀ j, 0 < D j)
    (n i k : ℕ) {p : ℝ} (hp : 1 ≤ p) {B K : ℕ → ℝ}
    (hB : ∀ j, 0 ≤ B j) (hK : ∀ j < i, 0 < K j)
    (hb : ∀ f ∈ unitTests l n, ∀ j ≤ i, ∀ b τ, τ ∈ Icc (0 : ℝ) 1 →
      ∀ X, |trialTest η d v l s D f j τ b X| ≤ B j)
    (hreg : ∀ f ∈ unitTests l n, ∀ j ≤ i, ∀ b, Measurable
      (Function.uncurry (fun τ => trialTest η d v l s D f j τ b)))
    (hstar : ∀ f ∈ unitTests l n, ∀ j < i, ∀ b τ, τ ∈ Ioc (0 : ℝ) 1 →
      let g := trialTest η d v l s D f j τ b
      ContDiff ℝ 1 g ∧ IsPeriodicTest l g ∧ starNorm l g ≤
        ENNReal.ofReal (K j * timeWeight T (T-τ)))
    (H E : ℝ≥0∞) (C : ℕ → ℝ≥0∞)
    (hheight : ∀ t ∈ Ioo 0 T, eLpNorm' (fun q : Height × Ω =>
      coefficientWeight k (valueAlong η d v ξ (s+T) t q.1 0 q.2)) (2*p) (μ.prod P) ≤ H)
    (henergy : ∀ t ∈ Ioo 0 T, eLpNorm' (fun h : Height =>
      pairing η d v l (maximiser (s+T-t) h 0) (maximiser (s+T-t) h 0)) (2*p) μ ≤ E)
    (hcompare : ∀ j < i, ∀ t ∈ Ioo 0 T, eLpNorm' (fun h : Height =>
      comparisonDefect η d v l (D j) (n+2*j) (maximiser (s+T-t) h 0)) (2*p) μ ≤ C j) :
    eLpNorm (fun h : Height => ∑ c ∈ Finset.range (k+1), ⨆ f ∈ unitTests l n,
      ‖(∫ ω, coefficient c (valueAlong η d v ξ (s+T) T h 0 ω) *
          ∫ X, f X ∂Measure.pi (fun _ => maximiser s (flow η d v ξ 0 T h ω) 0) ∂P) -
        trialIntegral η d v l s D T i c h f‖ₑ) (ENNReal.ofReal p) μ ≤
      (k+1) * (ENNReal.ofReal (Trial.insertionConstant (n+2*i) * B i) * (H*E) +
        ∑ j ∈ Finset.range i, (ENNReal.ofReal (Trial.insertionConstant (n+2*j) * K j) * 3) * (H*C j)) := by
  classical
  let : IsProbabilityMeasure μ := hμ.1
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hl₀ := zero_lt_one.trans_le hl
  have hD₁ j := defect_observable (η := η) (v := v) hd hv hl₀ hdl hlt (hD j) (n+2*j)
  choose Def hDef hEq using hD₁
  let A (q : ℝ × (Height × Ω)) := maximiser (s+T-max 0 q.1)
    (flow η d v ξ 0 (max 0 q.1) q.2.1 q.2.2) 0
  let Y (q : ℝ × (Height × Ω)) :=
    coefficientWeight k (valueAlong η d v ξ (s+T) (max 0 q.1) q.2.1 0 q.2.2)
  let energy (m : Measure Plane) := ENNReal.ofReal (pairing η d v l m m)
  let F (j : ℕ) (q : ℝ × (Height × Ω)) := Y q * if j = i then energy (A q) else Def j (A q)
  let L (j : ℕ) := Trial.insertionConstant (n+2*j)
  let Z (j : ℕ) := ENNReal.ofReal (L j * if j = i then B j else K j)
  let ρ (j : ℕ) (t : ℝ) := Z j * if j = i then 1 else ENNReal.ofReal (timeWeight T t)
  let G (q : ℝ × (Height × Ω)) := ∑ j ∈ Finset.range (i+1), ρ j q.1 * F j q
  have hmY : Measurable Y := (measurable_coefficientWeight k).comp
    (measurable_flow_value (η := η) hd hv hdl hξ (s+T))
  have henergyM : Measurable (fun q : ℝ × Height => energy (maximiser q.1 q.2 0)) :=
    measurable_energy_observable (η := η) (v := v) hd hl₀
  have hmE : Measurable (fun q => energy (A q)) :=
    measurable_flow_observable (η := η) hd hv hdl hξ (s+T) (F := energy) henergyM
  have hmD (j : ℕ) : Measurable (fun q => Def j (A q)) :=
    measurable_flow_observable (η := η) hd hv hdl hξ (s+T) (F := Def j) (hDef j)
  have hmF (j : ℕ) : Measurable (F j) := by
    by_cases hj : j = i
    · have h : F j = Y * (fun q => energy (A q)) := by
        funext q
        change Y q * (if j = i then energy (A q) else Def j (A q)) = Y q * energy (A q)
        rw [ite_eq_left hj]
      rw [h]
      exact hmY.mul hmE
    · have h : F j = Y * (fun q => Def j (A q)) := by
        funext q
        change Y q * (if j = i then energy (A q) else Def j (A q)) = Y q * Def j (A q)
        rw [ite_eq_right hj]
      rw [h]
      exact hmY.mul (hmD j)
  have hmρ (j : ℕ) : Measurable (ρ j) := by
    by_cases hj : j = i
    · simp only [ρ, ite_eq_left hj, mul_one]
      exact measurable_const
    · simp only [ρ, ite_eq_right hj]
      exact (measurable_timeWeight T).ennreal_ofReal.const_mul _
  have hmG : Measurable G :=
    Finset.measurable_sum _ fun j _ => ((hmρ j).comp measurable_fst).mul (hmF j)
  have hmajor (h : Height) (hh : IsPeriodic l h)
      (f : (Fin n → Plane) → ℝ) (hf : f ∈ unitTests l n) (c : ℕ) (hc : c ≤ k) :
      ∀ᵐ q ∂(volume.restrict (Ioo 0 T)).prod P,
        ‖∑ j ∈ Finset.range (i+1), ∑ a ∈ Finset.range (c+1),
          trialDrift η d v l ξ s T D h f j a (c-a) q.1 q.2‖ₑ ≤ G (q.1,h,q.2) := by
    have htime := Measure.quasiMeasurePreserving_fst (ν := P) |>.ae
      (ae_restrict_mem (μ := volume) (s := Ioo 0 T) measurableSet_Ioo)
    filter_upwards [htime, ae_periodic_flow hd hv hdl hlt hξ hh T] with q ht hper
    have ht₀ := ht.1.le
    have hτ : T-q.1 ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith⟩
    have hpM : IsProbabilityMeasure (A (q.1,h,q.2)) :=
      (Foundations.smoothedHeightCalculus _
        (KPZ.Foundations.Tools.bounded_of_periodic hl₀ hlt (h := _) hper) _
        (by rw [max_eq_right ht₀]; linarith [ht.2])).1 0
    have hpM' : IsProbabilityMeasure (maximiser (s+T-q.1) (flow η d v ξ 0 q.1 h q.2) 0) := by
      simpa only [A, max_eq_right ht₀] using hpM
    have hM (j : ℕ) (hj : j ≤ i) (b : ℕ) :
        Measurable (trialTest η d v l s D f j (T-q.1) b) :=
      (hreg f hf j hj b).comp (measurable_const.prodMk measurable_id)
    have hKB (j : ℕ) (hj : j < i) (b : ℕ) :
        let g := trialTest η d v l s D f j (T-q.1) b
        ContDiff ℝ 1 g ∧ IsPeriodicTest l g ∧ starNorm l g ≤
          ENNReal.ofReal (K j * timeWeight T q.1) := by
      simpa only [sub_sub_cancel] using hstar f hf j hj b _ hτ
    have hh := drift_bound (h := h) (ω := q.2) hd hv hdl hlt hD hc hM
      (fun j hj b => hb f hf j hj b _ ⟨hτ.1.le,hτ.2⟩)
      (fun j hj => mul_pos (hK j hj) (timeWeight_pos _ _)) hKB hpM'
    refine hh.trans_eq ?_
    let x := (q.1,h,q.2)
    have hEq' (j : ℕ) := hEq j (A x) inferInstance
    have hL₀ (j : ℕ) : 0 ≤ L j := Trial.insertionConstant_nonneg _
    have hGlast : ρ i q.1 * F i x = Y x *
        (ENNReal.ofReal (L i) * ENNReal.ofReal (B i * pairing η d v l (A x) (A x))) := by
      simp only [ρ, F, Z, energy, ite_true, mul_one, ENNReal.ofReal_mul (hB i),
        ENNReal.ofReal_mul (hL₀ i)]
      ring
    have hGprev (j : ℕ) (hj : j < i) : ρ j q.1 * F j x = Y x *
        (ENNReal.ofReal (L j) * (ENNReal.ofReal (K j * timeWeight T q.1) *
          comparisonDefect η d v l (D j) (n+2*j) (A x))) := by
      simp only [Z, ρ, F, ite_eq_right hj.ne, hEq',
        ENNReal.ofReal_mul (hL₀ j), ENNReal.ofReal_mul (hK j hj).le]
      ring
    have hy : Y x = coefficientWeight k (valueAlong η d v ξ (s+T) q.1 h 0 q.2) := by
      simp only [Y, x, max_eq_right ht₀]
    have ha : A x = maximiser (s+T-q.1) (flow η d v ξ 0 q.1 h q.2) 0 := by
      simp only [A, x, max_eq_right ht₀]
    rw [← hy, ← ha]
    change Y x * (ENNReal.ofReal (L i) * ENNReal.ofReal (B i * pairing η d v l (A x) (A x)) +
      ∑ j ∈ Finset.range i, ENNReal.ofReal (L j) * (ENNReal.ofReal (K j * timeWeight T q.1) *
          comparisonDefect η d v l (D j) (n+2*j) (A x))) = G x
    change _ = ∑ j ∈ Finset.range (i+1), ρ j q.1 * F j x
    rw [Finset.sum_range_succ, hGlast, mul_add, add_comm, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j hj => (hGprev j (Finset.mem_range.mp hj)).symm
  have hctrl := control_readout h1 hd hv hl hdl hlt hμ hξ hs hT hT₁ hD n i k hp hB hb hmG hmajor
  refine hctrl.trans (mul_le_mul_right ?_ _)
  let Q (j : ℕ) := if j = i then E else C j
  let Mass j := Z j * if j = i then 1 else 3
  have hMass (j : ℕ) : ((volume.restrict (Ioo 0 T)).withDensity (ρ j)) univ ≤ Mass j := by
    by_cases hj : j = i
    · simpa only [ρ, Mass, ite_eq_left hj, Bool.false_eq_true, ite_false] using
        weighted_time_le hT hT₁ (Z j) false
    · simpa only [ρ, Mass, ite_eq_right hj, ite_true] using weighted_time_le hT hT₁ (Z j) true
  have hmoment (j : ℕ) (hj : j ∈ Finset.range (i+1)) (t : ℝ) (ht : t ∈ Ioo 0 T) :
      eLpNorm' (fun q => F j (t,q)) p (μ.prod P) ≤ H*Q j := by
    have ht₀ := ht.1.le
    have htS : t < s+T := by linarith [ht.2]
    have hY₀ : Measurable (fun q : Height × Ω => Y (t,q)) := hmY.comp measurable_prodMk_left
    have hY₁ : eLpNorm' (fun q : Height × Ω => Y (t,q)) (2*p) (μ.prod P) ≤ H := by
      simpa only [Y, max_eq_right ht₀] using hheight t ht
    by_cases hji : j = i
    · have hE := (energy_norm_initial (η := η) (d := d) (v := v) (l := l)
        (s+T-t) (2*p) (by positivity)).trans (henergy t ht)
      exact (by
        simp only [F, Q, ite_eq_left hji]
        exact observed_moment hd hv hdl hlt hμ hξ ht₀ htS hp₀ hY₀ hY₁ energy henergyM hE)
    · have hji' : j < i := by have := Finset.mem_range.mp hj; omega
      have hE := (defect_norm_initial hl₀ hlt (sub_pos.mpr htS) hμ _ (hEq j) _).le.trans
        (hcompare j hji' t ht)
      simp only [F, Q, ite_eq_right hji]
      exact observed_moment hd hv hdl hlt hμ hξ ht₀ htS hp₀ hY₀ hY₁ (Def j) (hDef j) hE

  refine (average_envelope hp (Finset.range (i+1)) ρ F (fun j _ => hmρ j)
    (fun j _ => hmF j) Mass (fun j => H * Q j)
    (fun j _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by split <;> norm_num))
    (fun j _ => hMass j) hmoment).trans_eq ?_
  have hform (j : ℕ) : Mass j * (H*Q j) =
      if j = i then ENNReal.ofReal (L i * B i) * (H*E)
      else (ENNReal.ofReal (L j * K j) * 3) * (H*C j) := by
    by_cases hj : j = i
    · subst j
      simp only [Mass, Q, Z, ite_true, mul_one]
    · simp only [Mass, Q, Z, ite_eq_right hj]
  simp_rw [hform]
  exact sum_bound_form _ _ _

end KPZ.Interval
