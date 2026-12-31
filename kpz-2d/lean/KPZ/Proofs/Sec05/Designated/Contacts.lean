module

import KPZ.Proofs.Common.Coupling
public import KPZ.Proofs.Sec05.Designated.Scales
import KPZ.Proofs.Sec05.Kernel.Coupling
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Products of contact factors

A product is controlled by one maximal factor to the power of the
number of factors, as in Step 3 of the proof of Proposition 5.10. We use this both on the
incoming edges and on the edges joining different outgoing pairs.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Designated

/-- All strict unordered edges represented in increasing order. -/
@[expose] public def edges (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun ij => ij.1 < ij.2

public theorem mem_edges {n : ℕ} {ij : Fin n × Fin n} :
    ij ∈ edges n ↔ ij.1 < ij.2 := by simp [edges]

/-- At each radius, test both membership above the cutoff and closeness. -/
@[expose] public noncomputable def contact {E : Type*} (d r : ℝ) (s : E → ℝ)
    (j : ℕ) : E → ℝ≥0∞ :=
  {x | d ≤ dyadic r j ∧ s x ≤ dyadic r j}.indicator 1

public theorem measurable_contact {E : Type*} [MeasurableSpace E] {d r : ℝ} {s : E → ℝ}
    (hs : Measurable s) (j : ℕ) : Measurable (contact d r s j) :=
  measurable_const.indicator ((measurableSet_le
    (measurable_const (a := d) : Measurable fun _ : E => d)
    (measurable_const (a := dyadic r j))).inter (measurableSet_le hs measurable_const))

/-- The factor on a single edge is bounded by the sum of its dyadic close
events with polynomial weights. -/
public theorem factor_pow_le_contacts {η : Mollifier} {d v r s : ℝ}
    (hw : WeakCoupling η (2 * Real.pi) d v) (hdr : d ≤ r) (hr : r ≤ 1) (k : ℕ) :
    ENNReal.ofReal (factor η d v r s) ^ k ≤
      1 + ∑' j, ((2 : ℝ≥0∞) + j) ^ k * contact d r id j s := by
  by_cases h : r ≤ s
  · have hg := KPZ.one_le_gammaFactor hw hr
    rw [factor, min_eq_right h, div_self (zero_lt_one.trans_le hg).ne', ENNReal.ofReal_one, one_pow]
    exact le_self_add
  · let a := max (min s r) d
    have ha : 0 < a := hw.d_pos.trans_le (le_max_right _ _)
    obtain ⟨j, hj, hj'⟩ := exists_dyadic_shell ha (max_le (min_le_right _ _) hdr)
    have hhit : s ∈ {x | d ≤ dyadic r j ∧ id x ≤ dyadic r j} := by
      have hs : s ≤ a := by
        dsimp only [a]
        rw [min_eq_left (le_of_not_ge h)]
        exact le_max_left _ _
      exact ⟨(le_max_right _ _).trans hj', hs.trans hj'⟩
    have hterm : contact d r id j s = 1 := indicator_of_mem hhit _
    have hbound := factor_le_shell hw hdr hr hj.le
    calc
      _ ≤ ((2 : ℝ≥0∞) + j) ^ k := by
        apply pow_le_pow_left' _ k
        simpa only [ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hbound
      _ ≤ _ := by
        have hle := ENNReal.le_tsum (f := fun i : ℕ => (2 + (i : ℝ≥0∞)) ^ k * contact d r id i s) j
        rw [hterm, mul_one] at hle
        exact hle.trans le_add_self

/-- Maximum-factor bound for a finite set of edges. -/
public theorem prod_le_one_add_sum_pow {E : Type*} (S : Finset E) (f : E → ℝ≥0∞) {k : ℕ}
    (hk : S.card ≤ k) :
    (∏ i ∈ S, f i) ≤ 1 + ∑ i ∈ S, f i ^ k := by
  classical
  by_cases h : ∀ i ∈ S, f i ≤ 1
  · exact (Finset.prod_le_one h).trans le_self_add
  · push Not at h
    obtain ⟨i, hi, hfi⟩ := h
    obtain ⟨j, hj, hmax⟩ := S.exists_max_image f ⟨i, hi⟩
    calc
      _ ≤ f j ^ S.card := Finset.prod_le_pow_card _ _ _ hmax
      _ ≤ f j ^ k := pow_le_pow_right' (hfi.le.trans (hmax _ hi)) hk
      _ ≤ ∑ i ∈ S, f i ^ k := Finset.single_le_sum (f := fun i => f i ^ k) (fun _ _ => zero_le) hj
      _ ≤ _ := le_add_self

/-- The polynomial weights in the shell decomposition are summable
against any positive power of the dyadic radius. -/
public theorem dyadic_series_finite (k : ℕ) {a : ℝ} (ha : 0 < a) :
    (∑' j : ℕ, ((2 : ℝ≥0∞) + j) ^ k * ENNReal.ofReal ((1 / 2 : ℝ) ^ j) ^ a) < ⊤ := by
  let c := a * Real.log 2
  have hc : 0 < c := mul_pos ha (Real.log_pos (by norm_num))
  have hs : Summable (fun j : ℕ => (2 + (j : ℝ)) ^ k * Real.exp (-c * j)) := by
    have h := Real.summable_pow_mul_exp_neg_nat_mul k hc
    have h' := (summable_nat_add_iff (f := fun j : ℕ => (j : ℝ) ^ k * Real.exp (-c * j)) 2).2 h
    apply (h'.mul_right (Real.exp (2 * c))).congr
    intro j
    rw [Nat.cast_add, Nat.cast_ofNat, mul_assoc, ← Real.exp_add, add_comm (j : ℝ)]
    congr 2
    ring
  have he (j : ℕ) :
      ((2 : ℝ≥0∞) + j) ^ k * ENNReal.ofReal ((1 / 2 : ℝ) ^ j) ^ a =
        ENNReal.ofReal ((2 + (j : ℝ)) ^ k * Real.exp (-c * j)) := by
    have hb : ENNReal.ofReal (2 + (j : ℝ)) = (2 : ℝ≥0∞) + j := by
      rw [ENNReal.ofReal_add (by norm_num) (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      norm_num
    rw [← hb, ← ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_rpow_of_nonneg
      (by positivity) ha.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [Real.rpow_def_of_pos (by positivity), Real.log_pow, Real.log_div (by norm_num) (by norm_num),
      Real.log_one, zero_sub]
    congr 1
    unfold c
    ring
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
  exact ENNReal.ofReal_lt_top

/-- Integrating a contact factor requires only a bound on the measure
of its dyadic close events. -/
public theorem lintegral_factor_pow_le {E : Type*} [MeasurableSpace E]
    (μ : Measure E) {η : Mollifier} {d v r : ℝ} {s : E → ℝ}
    (hw : WeakCoupling η (2 * Real.pi) d v) (hdr : d ≤ r) (hr : r ≤ 1)
    (hs : Measurable s) (k : ℕ) {B a : ℝ≥0∞}
    (hμ : ∀ j : ℕ, ∫⁻ x, contact d r s j x ∂μ ≤ B * a ^ j) :
    (∫⁻ x, ENNReal.ofReal (factor η d v r (s x)) ^ k ∂μ) ≤
      μ univ + B * ∑' j : ℕ, ((2 : ℝ≥0∞) + j) ^ k * a ^ j := by
  let f (j : ℕ) (x : E) := ((2 : ℝ≥0∞) + j) ^ k * contact d r s j x
  have hf (j : ℕ) : Measurable (f j) := (measurable_contact hs j).const_mul _
  calc
    _ ≤ ∫⁻ x, 1 + ∑' j, f j x ∂μ := lintegral_mono fun x =>
      factor_pow_le_contacts hw hdr hr k
    _ ≤ _ := by
      rw [lintegral_add_left measurable_const, lintegral_one,
        lintegral_tsum (fun _ => (hf _).aemeasurable), ← ENNReal.tsum_mul_left]
      gcongr with j
      dsimp only [f]
      rw [lintegral_const_mul _ (measurable_contact hs j)]
      exact (mul_le_mul_right (hμ j) _).trans_eq (by ac_rfl)

end KPZ.Designated
