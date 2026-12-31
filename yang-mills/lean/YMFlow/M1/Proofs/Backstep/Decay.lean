module

public import YMFlow.Defs.Lattice
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Series.Series01

/-!
# Backstep, helper: the tails of the period sums

If `|g(v)| ≤ C e^{-c(M|v| - D)}` for `v ∈ ℤ⁴`, `M ≥ 1`, then `g` is summable and
`|Σ_v g(v) - g(0)| ≤ C S(c) e^{-c(M - 1 - D)}`, `S(c) = Σ_v e^{-c|v|}`. The lattice sums are copied
from the proof of Statement 4.15.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Backstep

open YMFlow

theorem exists_coord_pdist (x y : Pt ℤ) : ∃ k, pdist x y = (x k - y k).natAbs := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset Dir) Finset.univ_nonempty
    (fun i => CoordAbs.cabs (x i - y i))
  exact ⟨k, hk⟩

/-- `M|v| ≤ |x - (y + Mv)| + |x - y|`. -/
theorem smul_pdist_le (x y v : Pt ℤ) (M : ℕ) :
    (M : ℝ) * pdist v 0 ≤ pdist x (y + (M : ℤ) • v) + pdist x y := by
  obtain ⟨k, hk⟩ := exists_coord_pdist v 0
  have h1 := Lib.LatticeSym.natAbs_le_pdist x (y + (M : ℤ) • v) k
  have h2 := Lib.LatticeSym.natAbs_le_pdist x y k
  rw [hk]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero] at h1 h2 ⊢
  have h3 : ((M : ℤ) * v k).natAbs ≤ (x k - (y k + M * v k)).natAbs + (x k - y k).natAbs := by
    have h4 := Int.natAbs_sub_le (x k - y k) (x k - (y k + M * v k))
    have h5 : (x k - y k) - (x k - (y k + M * v k)) = (M : ℤ) * v k := by ring
    rw [h5] at h4
    omega
  rw [Int.natAbs_mul, Int.natAbs_natCast] at h3
  have : ((M * (v k).natAbs : ℕ) : ℝ) ≤ (((x k - (y k + M * v k)).natAbs +
      (x k - y k).natAbs : ℕ) : ℝ) := by exact_mod_cast h3
  push_cast at this
  have e1 : (((x k - (y k + ↑M * v k)).natAbs : ℕ) : ℝ) ≤ (pdist x (y + (M : ℤ) • v) : ℝ) := by
    exact_mod_cast h1
  have e2 : (((x k - y k).natAbs : ℕ) : ℝ) ≤ (pdist x y : ℝ) := by exact_mod_cast h2
  linarith

theorem pdist_triangle0 (x y : Pt ℤ) : (pdist x y : ℝ) ≤ pdist x 0 + pdist y 0 := by
  obtain ⟨k, hk⟩ := exists_coord_pdist x y
  have h1 := Lib.LatticeSym.natAbs_le_pdist x 0 k
  have h2 := Lib.LatticeSym.natAbs_le_pdist y 0 k
  simp only [Pi.zero_apply, sub_zero] at h1 h2
  rw [hk]
  have := Int.natAbs_sub_le (x k) (y k)
  have h3 : ((x k - y k).natAbs : ℝ) ≤ ((x k).natAbs : ℝ) + ((y k).natAbs : ℝ) := by
    exact_mod_cast this
  have e1 : ((x k).natAbs : ℝ) ≤ (pdist x 0 : ℝ) := by exact_mod_cast h1
  have e2 : ((y k).natAbs : ℝ) ≤ (pdist y 0 : ℝ) := by exact_mod_cast h2
  linarith

/-- **The tail of a period sum.** -/
theorem tail_le {c C : ℝ} (hc : 0 < c) (g : Pt ℤ → ℝ) {M : ℕ} (hM : 1 ≤ M) {D : ℝ}
    (hg : ∀ v, |g v| ≤ C * Real.exp (-(c * ((M : ℝ) * pdist v 0 - D)))) :
    Summable g ∧ |∑' v, g v - g 0| ≤ C * Lib.Misc.Sp c * Real.exp (-(c * ((M : ℝ) - 1 - D))) := by
  classical
  have hC : 0 ≤ C := by
    have h0 := hg 0
    by_contra hneg
    have : C * Real.exp (-(c * ((M : ℝ) * pdist (0 : Pt ℤ) 0 - D))) < 0 :=
      mul_neg_of_neg_of_pos (not_le.1 hneg) (Real.exp_pos _)
    linarith [abs_nonneg (g 0)]
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hsum := Lib.Series.summable_exp_pt hc
  have hbd : ∀ v, |g v| ≤ C * Real.exp (c * D) * Real.exp (-(c * (pdist v 0 : ℝ))) := by
    intro v
    refine (hg v).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
    have hp : (0 : ℝ) ≤ pdist v 0 := by positivity
    have := mul_nonneg hc.le (mul_nonneg (sub_nonneg.2 hM1) hp)
    nlinarith
  have hsg : Summable g :=
    Summable.of_norm_bounded (hsum.mul_left (C * Real.exp (c * D))) fun v => by
      rw [Real.norm_eq_abs]; exact hbd v
  refine ⟨hsg, ?_⟩
  rw [hsg.tsum_eq_add_tsum_ite 0, add_sub_cancel_left]
  have hbd2 : ∀ v, |(if v = 0 then 0 else g v)| ≤
      C * Real.exp (-(c * ((M : ℝ) - 1 - D))) * Real.exp (-(c * (pdist v 0 : ℝ))) := by
    intro v
    by_cases hv : v = 0
    · simp only [hv, if_true, abs_zero]; positivity
    · rw [if_neg hv]
      refine (hg v).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
      have hp : (1 : ℝ) ≤ pdist v 0 := by
        have : pdist v 0 ≠ 0 := by
          intro h0
          apply hv
          funext k
          have := Lib.LatticeSym.natAbs_le_pdist v 0 k
          rw [h0] at this
          simpa using this
        exact_mod_cast Nat.one_le_iff_ne_zero.2 this
      have := mul_nonneg hc.le (mul_nonneg (sub_nonneg.2 hM1) (sub_nonneg.2 hp))
      nlinarith
  have hs2 : Summable fun v : Pt ℤ =>
      C * Real.exp (-(c * ((M : ℝ) - 1 - D))) * Real.exp (-(c * (pdist v 0 : ℝ))) :=
    hsum.mul_left _
  have hsh : Summable fun v : Pt ℤ => (if v = 0 then 0 else g v) :=
    Summable.of_norm_bounded hs2 fun v => by rw [Real.norm_eq_abs]; exact hbd2 v
  calc |∑' v, (if v = 0 then 0 else g v)|
      ≤ ∑' v, |(if v = 0 then 0 else g v)| := by
        have := norm_tsum_le_tsum_norm (f := fun v : Pt ℤ => (if v = 0 then 0 else g v))
          (by simpa [Real.norm_eq_abs] using hsh.abs)
        simpa [Real.norm_eq_abs] using this
    _ ≤ ∑' v, C * Real.exp (-(c * ((M : ℝ) - 1 - D))) * Real.exp (-(c * (pdist v 0 : ℝ))) :=
        Summable.tsum_le_tsum hbd2 hsh.abs hs2
    _ = C * Lib.Misc.Sp c * Real.exp (-(c * ((M : ℝ) - 1 - D))) := by
        rw [tsum_mul_left, Lib.Misc.Sp]; ring

end YMFlow.M1.Backstep
