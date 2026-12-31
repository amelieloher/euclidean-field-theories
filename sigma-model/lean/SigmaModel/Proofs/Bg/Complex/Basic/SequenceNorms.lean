module

public import SigmaModel.Statements.Bg.Complex.SequenceNorms
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Real-time trace norms and derivative (L7115–L7119, L7257–L7262). -/

public section

open Set Filter
open scoped Topology

namespace SigmaModel.Bg

private theorem summable_power {ι : Type*} {b t : ℝ} {ev : ι → ℝ} (hb : 0 < b)
    (hev : ∀ i, 0 ≤ ev i ∧ ev i ≤ 1) (hs : Summable (fun i => (ev i) ^ b))
    (ht : b ≤ t) : Summable (fun i => (ev i) ^ t) :=
  hs.of_nonneg_of_le (fun i => Real.rpow_nonneg (hev i).1 _)
    (fun i => Real.rpow_le_rpow_of_exponent_ge' (hev i).1 (hev i).2 hb.le ht)

private theorem power_hasDerivAt {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => x ^ u) (x ^ t * Real.log x) t := by
  rcases hx.eq_or_lt with rfl | hx
  · simp only [Real.log_zero, mul_zero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with u hu
    exact Real.zero_rpow hu.ne'
  · exact (Real.hasStrictDerivAt_const_rpow hx t).hasDerivAt

private theorem trace_hasDerivAt {ι : Type*} {b t : ℝ} {ev : ι → ℝ} (hb : 0 < b)
    (hev : ∀ i, 0 ≤ ev i ∧ ev i ≤ 1) (hs : Summable (fun i => (ev i) ^ b))
    (ht : b < t) :
    Summable (fun i => (ev i) ^ t * Real.log (ev i)) ∧
    HasDerivAt (fun u : ℝ => ∑' i, (ev i) ^ u)
      (∑' i, (ev i) ^ t * Real.log (ev i)) t := by
  -- Reserve half of the gap above b to absorb the logarithm uniformly.
  let δ := (t - b) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have ht' : t ∈ Ioi (b + δ) := by change b + δ < t; dsimp [δ]; linarith
  have hdom (i : ι) (u : ℝ) (hu : u ∈ Ioi (b + δ)) :
      ‖(ev i) ^ u * Real.log (ev i)‖ ≤ 1 / δ * (ev i) ^ b := by
    change b + δ < u at hu
    rcases (hev i).1.eq_or_lt with hi | hi
    · simp [← hi, Real.zero_rpow hb.ne']
    have hle := Real.rpow_le_rpow_of_exponent_ge' hi.le (hev i).2 (by positivity :
      0 ≤ b + δ) hu.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hi.le _)]
    calc
      (ev i) ^ u * |Real.log (ev i)| ≤ (ev i) ^ (b + δ) * |Real.log (ev i)| :=
        mul_le_mul_of_nonneg_right hle (abs_nonneg _)
      _ = (ev i) ^ b * |Real.log (ev i) * (ev i) ^ δ| := by
        rw [Real.rpow_add hi, abs_mul, abs_of_nonneg (Real.rpow_nonneg hi.le _)]
        ring
      _ ≤ 1 / δ * (ev i) ^ b := by
        rw [mul_comm (1 / δ)]
        exact mul_le_mul_of_nonneg_left
          (Real.abs_log_mul_self_rpow_lt _ _ hi (hev i).2 hδ).le (Real.rpow_nonneg hi.le _)
  have hsum := hs.mul_left (1 / δ)
  refine ⟨Summable.of_norm_bounded hsum (fun i => hdom i t ht'), ?_⟩
  refine hasDerivAt_tsum_of_isPreconnected hsum isOpen_Ioi (convex_Ioi _).isPreconnected
    (fun i u hu => power_hasDerivAt (hev i).1 ?_) hdom ht'
    (summable_power hb hev hs ht.le) ht'
  exact hb.trans ((lt_add_of_pos_right b hδ).trans hu)

private theorem trace_log_convex {ι : Type*} {b : ℝ} {ev : ι → ℝ} (hb : 0 < b)
    (hev : ∀ i, 0 ≤ ev i)
    (htrace : ∀ t ≥ b, Summable (fun i => (ev i) ^ t) ∧ 0 < ∑' i, (ev i) ^ t) :
    ConvexOn ℝ (Ici b) (fun t => Real.log (∑' i, (ev i) ^ t)) := by
  let Z (t : ℝ) := ∑' i, (ev i) ^ t
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a c ha hc hac
  change b ≤ x at hx
  change b ≤ y at hy
  have ht : b ≤ a * x + c * y := by
    calc
      b = a * b + c * b := by rw [← add_mul, hac, one_mul]
      _ ≤ a * x + c * y :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hc)
  -- Apply weighted AM–GM to the terms of the two normalized traces.
  let D := (Z x) ^ a * (Z y) ^ c
  have hD : 0 < D :=
    mul_pos (Real.rpow_pos_of_pos (htrace x hx).2 _) (Real.rpow_pos_of_pos (htrace y hy).2 _)
  have hpoint (i : ι) :
      (ev i) ^ (a * x + c * y) / D ≤ a * ((ev i) ^ x / Z x) + c * ((ev i) ^ y / Z y) := by
    have h := Real.geom_mean_le_arith_mean2_weighted ha hc
      (div_nonneg (Real.rpow_nonneg (hev i) x) (htrace x hx).2.le)
      (div_nonneg (Real.rpow_nonneg (hev i) y) (htrace y hy).2.le) hac
    rw [Real.div_rpow (Real.rpow_nonneg (hev i) x) (htrace x hx).2.le,
      Real.div_rpow (Real.rpow_nonneg (hev i) y) (htrace y hy).2.le,
      div_mul_div_comm, ← Real.rpow_mul (hev i), ← Real.rpow_mul (hev i),
      ← Real.rpow_add' (hev i) (by
        rw [mul_comm x a, mul_comm y c]
        exact (hb.trans_le ht).ne'),
      mul_comm x a, mul_comm y c] at h
    exact h
  have hsx := (htrace x hx).1.div_const (Z x)
  have hsy := (htrace y hy).1.div_const (Z y)
  have h := ((htrace _ ht).1.div_const D).tsum_le_tsum hpoint
    ((hsx.mul_left a).add (hsy.mul_left c))
  rw [tsum_div_const, (hsx.mul_left a).tsum_add (hsy.mul_left c),
    tsum_mul_left, tsum_mul_left, tsum_div_const, tsum_div_const] at h
  change Z (a * x + c * y) / D ≤ a * (Z x / Z x) + c * (Z y / Z y) at h
  rw [div_self (htrace x hx).2.ne', div_self (htrace y hy).2.ne',
    mul_one, mul_one, hac, div_le_iff₀ hD, one_mul] at h
  change Real.log (Z (a * x + c * y)) ≤ a * Real.log (Z x) + c * Real.log (Z y)
  have hlog := Real.log_le_log (htrace _ ht).2 h
  rwa [Real.log_mul (Real.rpow_pos_of_pos (htrace x hx).2 _).ne'
    (Real.rpow_pos_of_pos (htrace y hy).2 _).ne',
    Real.log_rpow (htrace x hx).2, Real.log_rpow (htrace y hy).2] at hlog

private theorem trace_norm_antitone {ι : Type*} {b : ℝ} {ev : ι → ℝ} (hb : 0 < b)
    (hev : ∀ i, 0 ≤ ev i)
    (htrace : ∀ t ≥ b, Summable (fun i => (ev i) ^ t) ∧ 0 < ∑' i, (ev i) ^ t) :
    AntitoneOn (fun t => (∑' i, (ev i) ^ t) ^ (1 / t)) (Ici b) := by
  let Z (t : ℝ) := ∑' i, (ev i) ^ t
  intro x hx y hy hxy
  change b ≤ x at hx
  change b ≤ y at hy
  have hxpos := hb.trans_le hx
  have hypos := hb.trans_le hy
  have hZx := (htrace x hx).2
  have hZy := (htrace y hy).2
  have hD : 0 < (Z x) ^ (y / x) := Real.rpow_pos_of_pos hZx _
  have hpoint (i : ι) : (ev i) ^ y / (Z x) ^ (y / x) ≤ (ev i) ^ x / Z x := by
    have hnonneg := Real.rpow_nonneg (hev i) x
    have hle : (ev i) ^ x ≤ Z x := (htrace x hx).1.le_tsum i
      (fun j _ => Real.rpow_nonneg (hev j) _)
    have h := Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hnonneg hZx.le)
      ((div_le_one hZx).mpr hle) zero_le_one ((le_div_iff₀ hxpos).mpr (by simpa using hxy))
    rw [Real.rpow_one, Real.div_rpow hnonneg hZx.le, ← Real.rpow_mul (hev i),
      show x * (y / x) = y by field_simp] at h
    exact h
  have h := ((htrace y hy).1.div_const ((Z x) ^ (y / x))).tsum_le_tsum hpoint
    ((htrace x hx).1.div_const (Z x))
  rw [tsum_div_const, tsum_div_const] at h
  change Z y / (Z x) ^ (y / x) ≤ Z x / Z x at h
  rw [div_self hZx.ne', div_le_iff₀ hD, one_mul] at h
  have hp := Real.rpow_le_rpow hZy.le h (by positivity : 0 ≤ 1 / y)
  rw [← Real.rpow_mul hZx.le, show y / x * (1 / y) = 1 / x by field_simp] at hp
  exact hp

theorem SequenceNorms.proof : SequenceNorms.Stmt := by
  intro ι b ev hb hev hpos hs
  have htrace (t : ℝ) (ht : b ≤ t) :
      Summable (fun i => (ev i) ^ t) ∧ 0 < ∑' i, (ev i) ^ t := by
    have hsum := summable_power hb hev hs ht
    obtain ⟨i, hi⟩ := hpos
    exact ⟨hsum, (Real.rpow_pos_of_pos hi t).trans_le
      (hsum.le_tsum i fun j _ => Real.rpow_nonneg (hev j).1 _)⟩
  refine ⟨htrace, trace_log_convex hb (fun i => (hev i).1) htrace,
    trace_norm_antitone hb (fun i => (hev i).1) htrace, ?_⟩
  intro t ht
  obtain ⟨hsum, hd⟩ := trace_hasDerivAt hb hev hs ht
  exact ⟨hsum, hd.log (htrace t ht.le).2.ne'⟩

end SigmaModel.Bg
