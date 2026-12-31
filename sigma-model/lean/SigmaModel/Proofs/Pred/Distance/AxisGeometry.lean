module

public import SigmaModel.Statements.Pred.Incoming
public import SigmaModel.Proofs.Compact.GridFacts.Intervals

/-! Lifted interval geometry for CutGridDistance and CutPredictionRows,
P2:L2440–2457 and P2:L3230–3234. -/

public section

namespace SigmaModel.Pred.Distance

open Compact CompactGridFacts

private theorem legal_side (g : Grid) (hg : g.Legal) :
    (g.fine : ℤ) = (g.L : ℤ) * g.coarse + g.remainder := by
  have h := Nat.add_sub_of_le hg.2.2.1
  exact_mod_cast h.symm

private theorem lift_decomp (g : Grid) (hg : g.Legal) (x : ℤ) :
    ∃ q t o : ℤ, 0 ≤ t ∧ t < g.coarse ∧ 0 ≤ o ∧ o ≤ g.L ∧
      g.liftAxis x = q * g.coarse + t ∧
      x = q * g.fine + g.L * t + min t (g.remainder : ℤ) + o := by
  let u := (x % (g.fine : ℤ)).toNat
  let t := axisIndex g.L g.remainder u
  have hR : (0 : ℤ) < g.fine := by exact_mod_cast NeZero.pos g.fine
  have hr : (u : ℤ) = x % (g.fine : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hR.ne')
  have hu : u < g.fine := by
    have := Int.emod_lt_of_pos x hR
    omega
  have ht := axisIndex_lt hg hu
  have hi := axisIndex_interval (L := g.L) (r := g.remainder) (x := u)
    (by have := hg.2.1; omega)
  change axisStart g.L g.remainder t ≤ u ∧ u < axisStart g.L g.remainder (t + 1) at hi
  rw [start_succ] at hi
  have hw : g.width t ≤ g.L + 1 := by unfold Grid.width; split <;> omega
  refine ⟨x / g.fine, t, (u : ℤ) - axisStart g.L g.remainder t,
    by positivity, by exact_mod_cast ht, by omega, by omega, rfl, ?_⟩
  have he := Int.ediv_mul_add_emod x (g.fine : ℤ)
  rw [← hr] at he
  simp only [axisStart, Nat.cast_add, Nat.cast_mul, Nat.cast_min]
  linarith

private theorem correction_monotone {c r q q' t t' : ℤ}
    (hc : 0 < c) (hr : 0 ≤ r) (hrc : r ≤ c)
    (ht : 0 ≤ t) (htc : t < c) (ht' : 0 ≤ t') (htc' : t' < c)
    (hle : q * c + t ≤ q' * c + t') :
    0 ≤ (q' - q) * r + min t' r - min t r ∧
      (q' - q) * r + min t' r - min t r ≤ (q' - q) * c + t' - t := by
  have hq : q ≤ q' := by
    by_contra! h
    have := mul_le_mul_of_nonneg_right (show 1 ≤ q - q' by omega) hc.le
    nlinarith
  rcases hq.eq_or_lt with he | he
  · subst q'
    have ht'' : t ≤ t' := by linarith
    simp only [sub_self, zero_mul, zero_add]
    constructor
    · exact sub_nonneg.mpr (min_le_min_right _ ht'')
    · rw [sub_le_sub_iff]
      omega
  · have hqr := mul_le_mul_of_nonneg_right (show 1 ≤ q' - q by omega) hr
    have hqc := mul_le_mul_of_nonneg_right (show 1 ≤ q' - q by omega) (sub_nonneg.mpr hrc)
    constructor
    · omega
    · have hqc' : c-r ≤ (q'-q)*c-(q'-q)*r := by nlinarith
      omega

/-- Both directions of the interval scale bound on one lifted axis. -/
theorem liftAxis_bounds (g : Grid) (hg : g.Legal) (x y : ℤ) :
    (g.L : ℤ) * (|g.liftAxis x - g.liftAxis y| - 1) ≤ |x-y| ∧
      |x-y| ≤ ((g.L : ℤ) + 1) * (|g.liftAxis x - g.liftAxis y| + 1) := by
  suffices H : ∀ x y : ℤ, g.liftAxis x ≤ g.liftAxis y →
      (g.L : ℤ) * (|g.liftAxis x - g.liftAxis y| - 1) ≤ |x-y| ∧
        |x-y| ≤ ((g.L : ℤ) + 1) * (|g.liftAxis x - g.liftAxis y| + 1) by
    rcases le_total (g.liftAxis x) (g.liftAxis y) with h | h
    · exact H x y h
    · simpa only [abs_sub_comm y x, abs_sub_comm (g.liftAxis y) (g.liftAxis x)] using H y x h
  intro x y hxy
  obtain ⟨q,t,o,ht,htc,ho,hoL,hi,hx⟩ := lift_decomp g hg x
  obtain ⟨q',t',o',ht',htc',ho',hoL',hi',hy⟩ := lift_decomp g hg y
  have hc : (0 : ℤ) < g.coarse := by exact_mod_cast NeZero.pos g.coarse
  have hr : (0 : ℤ) ≤ g.remainder := by positivity
  have hrc : (g.remainder : ℤ) ≤ g.coarse := by exact_mod_cast hg.2.2.2.2
  have hL : (0 : ℤ) ≤ g.L := by positivity
  have h := correction_monotone hc hr hrc ht htc ht' htc' (hi ▸ hi' ▸ hxy)
  have hd : y - x = (g.L : ℤ) * (g.liftAxis y - g.liftAxis x) +
      ((q'-q) * g.remainder + min t' (g.remainder : ℤ) - min t g.remainder) + o' - o := by
    rw [hi, hi', hx, hy, legal_side g hg]
    ring
  rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
  have hlo := h.1
  have hhi : (q' - q) * (g.remainder : ℤ) + min t' (g.remainder : ℤ) -
      min t g.remainder ≤ g.liftAxis y - g.liftAxis x := by
    rw [hi, hi']
    nlinarith [h.2]
  constructor
  · have := le_abs_self (y-x)
    rw [abs_sub_comm y x] at this
    nlinarith
  · rw [abs_le]
    constructor <;> nlinarith

end SigmaModel.Pred.Distance
