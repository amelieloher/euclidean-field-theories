module

public import KPZ.Statements.Foundations.LimitExtraction
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The geometrically weighted compact-open metric of Section 11, Step 2 of the proof of Theorem
11.1. -/

open Filter Set
open scoped Topology Uniformity

namespace KPZ.Foundations

private theorem min_one_add_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min 1 (a + b) ≤ min 1 a + min 1 b := by
  by_cases h : a ≤ 1
  · rw [min_eq_right h]
    by_cases h' : b ≤ 1
    · rw [min_eq_right h']
      exact min_le_right _ _
    · rw [min_eq_left (le_of_not_ge h')]
      exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_left (le_of_not_ge h)]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min zero_le_one hb))

public theorem weightedCompactOpenMetric : WeightedCompactOpenMetric.Stmt := by
  intro E _ _ _ K
  let (j : ℕ) : CompactSpace (K j) := isCompact_iff_compactSpace.mp (K.isCompact j)
  let r (j : ℕ) (f : C(E, ℝ)) : C(K j, ℝ) := f.comp ⟨Subtype.val, continuous_subtype_val⟩
  let w (j : ℕ) : ℝ := (1 / 2) ^ (j + 1)
  let t (f g : C(E, ℝ)) (j : ℕ) := w j * min 1 (dist (r j f) (r j g))
  let d (f g : C(E, ℝ)) := ∑' j, t f g j
  have hw (j) : 0 < w j := by dsimp [w]; positivity
  have hs : Summable w := (summable_nat_add_iff 1).2 summable_geometric_two
  have ht0 (f g j) : 0 ≤ t f g j :=
    mul_nonneg (hw j).le (le_min zero_le_one dist_nonneg)
  have htw (f g j) : t f g j ≤ w j :=
    mul_le_of_le_one_right (hw j).le (min_le_left _ _)
  have ht (f g) : Summable (t f g) := .of_nonneg_of_le (ht0 f g) (htw f g) hs
  have hcoord (f g j) : t f g j ≤ d f g := (ht f g).le_tsum j fun k _ => ht0 f g k
  let m : MetricSpace C(E, ℝ) :=
    { dist := d
      dist_self := fun f => by simp [d, t]
      dist_comm := fun f g => by simp only [d, t, dist_comm (r _ f) (r _ g)]
      dist_triangle := fun f g h => by
        rw [show d f g + d g h = ∑' j, (t f g j + t g h j) from
          ((ht f g).tsum_add (ht g h)).symm]
        apply (ht f h).tsum_le_tsum _ ((ht f g).add (ht g h))
        intro j
        rw [show t f g j + t g h j = w j *
          (min 1 (dist (r j f) (r j g)) + min 1 (dist (r j g) (r j h))) from
          (mul_add _ _ _).symm]
        exact mul_le_mul_of_nonneg_left
          ((min_le_min_left _ (dist_triangle _ (r j g) _)).trans
            (min_one_add_le _ _ dist_nonneg dist_nonneg)) (hw j).le
      eq_of_dist_eq_zero := by
        intro f g hfg
        ext x
        obtain ⟨j, hx⟩ : ∃ j, x ∈ K j := by
          exact mem_iUnion.mp (K.iUnion_eq.symm ▸ mem_univ x)
        have h := hcoord f g j
        change d f g = 0 at hfg
        rw [hfg] at h
        have hzero : min 1 (dist (r j f) (r j g)) ≤ 0 :=
          le_of_not_gt fun hp => (mul_pos (hw j) hp).not_ge h
        have hdist : dist (r j f) (r j g) ≤ 0 := by
          rcases min_le_iff.mp hzero with h' | h'
          · exact ((by norm_num : ¬ (1 : ℝ) ≤ 0) h').elim
          · exact h'
        exact congrArg (fun u : C(K j, ℝ) => u ⟨x, hx⟩)
          (eq_of_dist_eq_zero (hdist.antisymm dist_nonneg)) }
  have hb := K.hasBasis_compactConvergenceUniformity (Metric.uniformity_basis_dist (α := ℝ))
  have hm := @Metric.uniformity_basis_dist _ m.toPseudoMetricSpace
  have heq : 𝓤 C(E, ℝ) = 𝓤[m.toUniformSpace] := by
    apply le_antisymm
    · rw [hb.le_basis_iff hm]
      intro ε hε
      have hwlim : Tendsto w atTop (𝓝 0) := by
        simpa only [w, pow_succ, zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num)).mul_const (1 / 2)
      have hsTail : Tendsto (fun n => ∑' j, w (j + n)) atTop (𝓝 0) := by
        have hTail (n : ℕ) : (∑' j, w (j + n)) = w n * 2 := by
          change (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + n + 1)) = w n * 2
          simp_rw [show ∀ j : ℕ, j + n + 1 = (n + 1) + j from fun j => by omega, pow_add]
          rw [tsum_mul_left, tsum_geometric_two]
          simp only [w, pow_add]
        simpa only [hTail, zero_mul] using hwlim.mul_const 2
      obtain ⟨N, hN⟩ := (hsTail.eventually (gt_mem_nhds (half_pos hε))).exists
      have hwSum : (∑' j, w j) = 1 := by
        simp only [w, pow_succ, tsum_mul_right, tsum_geometric_two]
        norm_num
      refine ⟨(N, ε / 2), half_pos hε, ?_⟩
      intro fg hfg
      change d fg.1 fg.2 < ε
      have hp : ∑ j ∈ Finset.range N, t fg.1 fg.2 j ≤ ε / 2 := by
        calc
          _ ≤ ∑ j ∈ Finset.range N, w j * (ε / 2) := by
            apply Finset.sum_le_sum
            intro j hj
            apply mul_le_mul_of_nonneg_left _ (hw j).le
            apply (min_le_right _ _).trans
            apply (ContinuousMap.dist_le (half_pos hε).le).2
            intro x
            exact (hfg x (K.subset (Nat.le_of_lt (Finset.mem_range.mp hj)) x.property)).le
          _ ≤ _ := by
            rw [← Finset.sum_mul]
            exact mul_le_of_le_one_left (half_pos hε).le
              (hwSum ▸ hs.sum_le_tsum _ (fun j _ => (hw j).le))
      have htail := ((summable_nat_add_iff N).2 (ht fg.1 fg.2)).tsum_le_tsum
        (fun j => htw fg.1 fg.2 (j + N)) ((summable_nat_add_iff N).2 hs)
      rw [show d fg.1 fg.2 = _ from ((ht fg.1 fg.2).sum_add_tsum_nat_add N).symm]
      linarith
    · rw [hm.le_basis_iff hb]
      rintro ⟨j, ε⟩ hε
      refine ⟨w j * min 1 ε, mul_pos (hw j) (lt_min zero_lt_one hε), ?_⟩
      intro fg hfg x hx
      change d fg.1 fg.2 < w j * min 1 ε at hfg
      have hsmall := (lt_of_mul_lt_mul_left ((hcoord fg.1 fg.2 j).trans_lt hfg) (hw j).le :
        min 1 (dist (r j fg.1) (r j fg.2)) < min 1 ε)
      have hd : dist (r j fg.1) (r j fg.2) < ε := by
        rcases min_lt_iff.mp hsmall with h | h
        · exact (h.not_ge (min_le_left _ _)).elim
        · exact h.trans_le (min_le_right _ _)
      exact (ContinuousMap.dist_apply_le_dist ⟨x, hx⟩).trans_lt hd
  refine ⟨m.replaceUniformity heq, rfl, fun f g => ?_⟩
  change d f g = _
  simp only [d, t, ContinuousMap.dist_eq_iSup, Real.dist_eq, r, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, w]

end KPZ.Foundations
