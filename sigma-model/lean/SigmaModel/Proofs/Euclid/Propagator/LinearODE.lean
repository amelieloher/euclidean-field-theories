module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Measurable solutions of bounded linear time-dependent ODEs (P2:L2566)
-/

public section

namespace SigmaModel.LinearODE

open MeasureTheory Set Filter Finset intervalIntegral
open scoped Topology

noncomputable section

variable {P E : Type*} [MeasurableSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [CompleteSpace E] in
/-- Integration between two measurable endpoints preserves joint measurability. -/
theorem measurable_intervalIntegral {f : P × ℝ → E} (hf : Measurable f)
    {s t : P → ℝ} (hs : Measurable s) (ht : Measurable t) :
    Measurable (fun p => ∫ r in s p..t p, f (p,r)) := by
  have aux (a b : P → ℝ) (ha : Measurable a) (hb : Measurable b) :
      Measurable (fun p => ∫ r in Ioc (a p) (b p), f (p,r)) := by
    have hm : MeasurableSet {q : P × ℝ | a q.1 < q.2 ∧ q.2 ≤ b q.1} :=
      (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hb.comp measurable_fst))
    have h := ((hf.indicator hm).stronglyMeasurable.integral_prod_right'
      (ν := volume)).measurable
    convert h using 1
    funext p
    rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
    rfl
  exact (aux s t hs ht).sub (aux t s ht hs)

variable (A : P → ℝ → E →L[ℝ] E) (initial : P → E) (s : P → ℝ)

private def term : ℕ → P → ℝ → E
  | 0, p, _ => initial p
  | n+1, p, t => ∫ r in s p..t, A p r (term n p r)

omit [MeasurableSpace P] [MeasurableSpace E] [BorelSpace E] in
private theorem term_continuous
    (hA : ∀ p, Continuous (fun q : ℝ × E => A p q.1 q.2)) (n : ℕ) (p : P) :
    Continuous (term A initial s n p) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have h : Continuous (fun r => A p r (term A initial s n p r)) :=
      (hA p).comp (continuous_id.prodMk ih)
    exact continuous_iff_continuousAt.mpr fun t =>
      (integral_hasDerivAt_right (h.intervalIntegrable _ _)
        h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).continuousAt

omit [CompleteSpace E] in
private theorem term_measurable
    (hA : Measurable (fun q : P × ℝ × E => A q.1 q.2.1 q.2.2))
    (hi : Measurable initial) (hs : Measurable s) (n : ℕ) :
    Measurable (fun q : P × ℝ => term A initial s n q.1 q.2) := by
  induction n with
  | zero => exact hi.comp measurable_fst
  | succ n ih =>
    change Measurable (fun q : P × ℝ => ∫ r in s q.1..q.2,
      A q.1 r (term A initial s n q.1 r))
    apply measurable_intervalIntegral (f := fun q : (P × ℝ) × ℝ =>
      A q.1.1 q.2 (term A initial s n q.1.1 q.2)) _
      (hs.comp measurable_fst) measurable_snd
    have hm : Measurable (fun q : (P × ℝ) × ℝ => (q.1.1,q.2)) :=
      measurable_fst.fst.prodMk measurable_snd
    exact hA.comp (hm.fst.prodMk (hm.snd.prodMk (ih.comp hm)))

omit [MeasurableSpace P] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
  [SecondCountableTopology E] in
private theorem term_bound
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ p t v, ‖A p t v‖ ≤ K * ‖v‖)
    (p : P) (n : ℕ) (t : ℝ) :
    ‖term A initial s n p t‖ ≤ ‖initial p‖ * K^n * |t-s p|^n / n.factorial := by
  induction n generalizing t with
  | zero => simp [term]
  | succ n ih =>
    change ‖∫ r in s p..t, A p r (term A initial s n p r)‖ ≤ _
    rw [norm_intervalIntegral_eq]
    calc
      _ ≤ ∫ r in uIoc (s p) t,
          (‖initial p‖ * K^(n+1) / n.factorial) * |r-s p|^n := by
        apply MeasureTheory.norm_integral_le_of_norm_le
          (Continuous.integrableOn_uIoc (by fun_prop : Continuous (fun r : ℝ =>
            (‖initial p‖ * K^(n+1) / n.factorial) * |r-s p|^n)))
        filter_upwards with r
        calc
          _ ≤ K * ‖term A initial s n p r‖ := hb _ _ _
          _ ≤ K * (‖initial p‖ * K^n * |r-s p|^n / n.factorial) :=
            mul_le_mul_of_nonneg_left (ih r) hK
          _ = _ := by ring
      _ = _ := by
        rw [MeasureTheory.integral_const_mul, integral_pow_abs_sub_uIoc, Nat.factorial_succ]
        push_cast
        field_simp

omit [MeasurableSpace P] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
private theorem term_summable (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ p t v, ‖A p t v‖ ≤ K * ‖v‖) (p : P) (t : ℝ) :
    Summable (fun n => term A initial s n p t) := by
  apply Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial (K * |t-s p|)).mul_left ‖initial p‖)
  intro n
  convert term_bound A initial s K hK hb p n t using 1
  rw [mul_pow]
  ring

omit [MeasurableSpace P] [MeasurableSpace E] [BorelSpace E] in
private theorem series_derivative
    (hA : ∀ p, Continuous (fun q : ℝ × E => A p q.1 q.2))
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ p t v, ‖A p t v‖ ≤ K * ‖v‖)
    (p : P) (t : ℝ) :
    HasDerivAt (fun t => initial p + ∑' n, term A initial s (n+1) p t)
      (A p t (∑' n, term A initial s n p t)) t := by
  let D := |t-s p| + 1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hd : ∀ r ∈ Ioo (t-1) (t+1), |r-s p| ≤ D := by
    intro r hr
    have hr' : |r-t| ≤ 1 := abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
    dsimp [D]
    calc
      |r-s p| = |(r-t)+(t-s p)| := by ring_nf
      _ ≤ |r-t| + |t-s p| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hs := (Real.summable_pow_div_factorial (K*D)).mul_left (K * ‖initial p‖)
  have hterm (n : ℕ) (r : ℝ) :
      HasDerivAt (term A initial s (n+1) p)
        (A p r (term A initial s n p r)) r := by
    have h : Continuous (fun r => A p r (term A initial s n p r)) :=
      (hA p).comp (continuous_id.prodMk (term_continuous A initial s hA n p))
    exact integral_hasDerivAt_right (h.intervalIntegrable _ _)
      h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  have hbd (n : ℕ) (r : ℝ) (hr : r ∈ Ioo (t-1) (t+1)) :
      ‖A p r (term A initial s n p r)‖ ≤
        (K * ‖initial p‖) * ((K*D)^n / n.factorial) := by
    calc
      _ ≤ K * ‖term A initial s n p r‖ := hb _ _ _
      _ ≤ K * (‖initial p‖ * K^n * |r-s p|^n / n.factorial) :=
        mul_le_mul_of_nonneg_left (term_bound A initial s K hK hb p n r) hK
      _ ≤ K * (‖initial p‖ * K^n * D^n / n.factorial) := by
        gcongr
        exact hd r hr
      _ = _ := by rw [mul_pow]; ring
  have ht : t ∈ Ioo (t-1) (t+1) := ⟨by linarith, by linarith⟩
  have h := hasDerivAt_tsum_of_isPreconnected hs isOpen_Ioo
    (convex_Ioo (t-1) (t+1)).isPreconnected
    (fun n r _ => hterm n r) hbd ht
    ((term_summable A initial s K hK hb p t).comp_injective Nat.succ_injective) ht
  rw [← (A p t).map_tsum (term_summable A initial s K hK hb p t)] at h
  exact h.const_add _

/-- A globally bounded linear field with continuous time sections has a jointly measurable
global solution for measurable initial values and initial times. -/
theorem exists_solution
    (hA : Measurable (fun q : P × ℝ × E => A q.1 q.2.1 q.2.2))
    (hc : ∀ p, Continuous (fun q : ℝ × E => A p q.1 q.2))
    (hi : Measurable initial) (hs : Measurable s)
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ p t v, ‖A p t v‖ ≤ K * ‖v‖) :
    ∃ u : P → ℝ → E, Measurable (Function.uncurry u) ∧
      (∀ p, u p (s p) = initial p) ∧
      ∀ p t, HasDerivAt (u p) (A p t (u p t)) t := by
  let u := fun p t => initial p + ∑' n, term A initial s (n+1) p t
  refine ⟨u, ?_, ?_, ?_⟩
  · exact (hi.comp measurable_fst).add
      (Measurable.tsum fun n => term_measurable A initial s hA hi hs (n+1))
  · intro p
    simp [u, term]
  · intro p t
    have h := series_derivative A initial s hc K hK hb p t
    rw [(term_summable A initial s K hK hb p t).tsum_eq_zero_add] at h
    exact h

end

end SigmaModel.LinearODE
