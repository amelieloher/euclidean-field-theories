module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Limits of sums over the lattice

The steps of `paper/phi44eps.tex`, lines 1041–1054, that concern only sums of nonnegative numbers, along any filter.

* `tendsto_tsum_ofReal_zero`: dominated convergence to zero.
* `tendsto_tsum_of_le`: convergence of every term and an upper bound of the sums give convergence of the sums.
* `tendsto_tsum_abs_sub`: "Since `(G_R - G^{(k)})_+ ≤ G_R` tends to zero at every site, the covariances converge in `ℓ¹`."
* `tendsto_tsum_weighted`: a uniform exponential decay and convergence of every term give convergence with a smaller exponential weight.
-/

public section

open Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Limits

variable {ι X : Type*} {l : Filter ι}

theorem tendsto_tsum_ofReal_zero {f : ι → X → ℝ} {B : X → ℝ} (hB : Summable B) (h0 : ∀ᶠ i in l, ∀ x, 0 ≤ f i x) (hle : ∀ᶠ i in l, ∀ x, f i x ≤ B x)
    (hlim : ∀ x, Tendsto (fun i => f i x) l (𝓝 0)) : Tendsto (fun i => ∑' x, ENNReal.ofReal (f i x)) l (𝓝 0) := by
  have h1 : Tendsto (fun i => ∑' x, f i x) l (𝓝 (∑' _x : X, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hB hlim ?_
    filter_upwards [h0, hle] with i hi hi' x
    rw [Real.norm_of_nonneg (hi x)]
    exact hi' x
  have h2 := (ENNReal.continuous_ofReal.tendsto _).comp h1
  rw [tsum_zero, ENNReal.ofReal_zero] at h2
  refine h2.congr' ?_
  filter_upwards [h0, hle] with i hi hi'
  exact ENNReal.ofReal_tsum_of_nonneg hi (hB.of_nonneg_of_le hi hi')

theorem tendsto_tsum_of_le {a : ι → X → ℝ≥0∞} {c : X → ℝ≥0∞} (h : ∀ x, Tendsto (fun i => a i x) l (𝓝 (c x)))
    (hle : ∀ᶠ i in l, ∑' x, a i x ≤ ∑' x, c x) : Tendsto (fun i => ∑' x, a i x) l (𝓝 (∑' x, c x)) := by
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => hle.mono fun _ hi => hi.trans_lt hb⟩
  rw [ENNReal.tsum_eq_iSup_sum] at hb
  obtain ⟨s, hs⟩ := lt_iSup_iff.1 hb
  exact ((tendsto_finsetSum s fun x _ => h x).eventually_const_lt hs).mono fun i hi => hi.trans_le (ENNReal.sum_le_tsum s)

/-- Lower limits of the terms and an upper limit of the sums give convergence in `ℓ¹`. -/
theorem tendsto_tsum_abs_sub {a : ι → X → ℝ} {c : X → ℝ} (ha : ∀ᶠ i in l, ∀ x, 0 ≤ a i x) (hc : ∀ x, 0 ≤ c x)
    (hfin : ∑' x, ENNReal.ofReal (c x) < ⊤) (hlow : ∀ x, ∀ η > (0 : ℝ), ∀ᶠ i in l, c x - η ≤ a i x)
    (hup : ∀ η > (0 : ℝ), ∀ᶠ i in l, ∑' x, ENNReal.ofReal (a i x) ≤ ∑' x, ENNReal.ofReal (c x) + ENNReal.ofReal η) :
    Tendsto (fun i => ∑' x, ENNReal.ofReal |a i x - c x|) l (𝓝 0) := by
  have hcs : Summable c := (ENNReal.summable_toReal hfin.ne).congr fun x => ENNReal.toReal_ofReal (hc x)
  have hP : Tendsto (fun i => ∑' x, ENNReal.ofReal (max (c x - a i x) 0)) l (𝓝 0) := by
    refine tendsto_tsum_ofReal_zero hcs (.of_forall fun i x => le_max_right _ _)
      (ha.mono fun i hi x => max_le (sub_le_self _ (hi x)) (hc x)) fun x => ?_
    refine tendsto_order.2 ⟨fun b hb => .of_forall fun i => hb.trans_le (le_max_right _ _), fun b hb => ?_⟩
    filter_upwards [hlow x (b / 2) (half_pos hb)] with i hi
    exact max_lt (by linarith) hb
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  obtain ⟨δ, hδ, hδη⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ η / 2 := by
    rcases eq_or_ne η ⊤ with rfl | hη'
    · exact ⟨1, one_pos, by rw [ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top]; exact le_top⟩
    · have h1 : η / 2 ≠ ⊤ := (ENNReal.div_lt_top hη' two_ne_zero).ne
      exact ⟨(η / 2).toReal, ENNReal.toReal_pos (ENNReal.half_pos hη.ne').ne' h1, (ENNReal.ofReal_toReal h1).le⟩
  have h4 : 0 < η / 2 / 2 := ENNReal.half_pos (ENNReal.half_pos hη.ne').ne'
  filter_upwards [ha, hup δ hδ, (ENNReal.tendsto_nhds_zero.1 hP) _ h4] with i hi h1 h2
  have h3 : ∑' x, ENNReal.ofReal |a i x - c x| + ∑' x, ENNReal.ofReal (c x) =
      ∑' x, ENNReal.ofReal (a i x) + 2 * ∑' x, ENNReal.ofReal (max (c x - a i x) 0) := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
    refine tsum_congr fun x => ?_
    rw [← ENNReal.ofReal_add (abs_nonneg _) (hc x), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_add (hi x) (mul_nonneg zero_le_two (le_max_right _ _))]
    congr 1
    rcases le_total (a i x) (c x) with h | h
    · rw [abs_of_nonpos (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]
      ring
    · rw [abs_of_nonneg (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]
      ring
  refine (ENNReal.add_le_add_iff_right hfin.ne).1 ?_
  calc _ = _ := h3
    _ ≤ (∑' x, ENNReal.ofReal (c x) + η / 2) + 2 * (η / 2 / 2) := add_le_add (h1.trans (add_le_add le_rfl hδη)) (mul_le_mul_right h2 2)
    _ = η + ∑' x, ENNReal.ofReal (c x) := by
        rw [ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top, add_assoc, ENNReal.add_halves, add_comm]

/-- Uniform exponential decay and convergence of every term. -/
theorem tendsto_tsum_weighted {V : ι → X → ℝ} {W r : X → ℝ} {C C' c : ℝ} (hsum : ∑' x, ENNReal.ofReal (Real.exp (-(c / 2 * r x))) < ⊤)
    (hV : ∀ᶠ i in l, ∀ x, |V i x| ≤ C * Real.exp (-(c * r x))) (hW : ∀ x, |W x| ≤ C' * Real.exp (-(c * r x)))
    (hlim : ∀ x, Tendsto (fun i => V i x) l (𝓝 (W x))) :
    Tendsto (fun i => ∑' x, ENNReal.ofReal |V i x - W x| * ENNReal.ofReal (Real.exp (c / 2 * r x))) l (𝓝 0) := by
  have hs : Summable fun x => (C + C') * Real.exp (-(c / 2 * r x)) :=
    ((ENNReal.summable_toReal hsum.ne).congr fun x => ENNReal.toReal_ofReal (Real.exp_pos _).le).mul_left _
  have h := tendsto_tsum_ofReal_zero (l := l) (f := fun i x => |V i x - W x| * Real.exp (c / 2 * r x)) hs
    (.of_forall fun i x => by positivity) (hV.mono fun i hi x => ?_) fun x => ?_
  · refine h.congr fun i => tsum_congr fun x => ENNReal.ofReal_mul (abs_nonneg _)
  · have h1 : |V i x - W x| ≤ (C + C') * Real.exp (-(c * r x)) := by
      rw [add_mul]
      exact (abs_sub _ _).trans (add_le_add (hi x) (hW x))
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · have h1 := (((hlim x).sub_const (W x)).abs).mul_const (Real.exp (c / 2 * r x))
    rwa [sub_self, abs_zero, zero_mul] at h1

end Phi44Eps.Proofs.Limits
