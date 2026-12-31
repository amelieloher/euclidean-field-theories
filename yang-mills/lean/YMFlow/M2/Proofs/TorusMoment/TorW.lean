module

public import YMFlow.M2.Proofs.TorusMoment.WRow
public import YMFlow.M1.Defs.Family
public import YMFlow.Defs.Field
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.Defs.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YMFlow.Defs.LocalTerms
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import YMFlow.M1.Defs.Nodes
public import YMFlow.Defs.Measure
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import YMFlow.M1.Defs.GaussStep
public import YMFlow.M1.Defs.Fourier
import YMFlow.Lib.Resolvent.Resolvent04
import YMFlow.Lib.Torus.Torus13

/-!
# The moment of the periodised kernel

`-½ Σ_x |x_1|² K^Λ((0,2),(x,2)) = 1 + O(exp(-cP/8))` for the kernel `K` of local terms with
`|K̂ - K̂₀| ≤ C|k|³`; for the curl kernel (range one) it is exactly one when `P ≥ 2`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TorusMoment

open YMFlow

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The torus moment `-½ Σ_x |x_1|² K^Λ((0,2),(x,2))`. -/
def torMom (K : Kern) (P : ℕ+) : ℝ :=
  -(1 / 2) * ∑ x : Pt (Torus P), ((CoordAbs.cabs (x 0) : ℕ) : ℝ) ^ 2 *
    perKern P P K ((0 : Pt (Torus P)), (1 : Dir)) (x, 1)

theorem torMom_sub (K : Kern) (C : ℝ) (P : ℕ+)
    (hb : ∀ k : Dir → ℝ, mnorm (K.symbolK k - symbolK0 k) ≤ C * ‖k‖ ^ 3) {ν : ℝ} (hν : 0 < ν)
    (hw : Summable fun z : Pt ℤ => Real.exp (ν * ((z 0).natAbs : ℝ)) * |row K z|) :
    |torMom K P - 1| ≤
      (1 / 2) * ∑' z : Pt ℤ, (if (P : ℕ) < 2 * (z 0).natAbs then ((z 0 : ℤ) : ℝ) ^ 2 * |row K z| else 0) := by
  obtain ⟨hs, hs2, hs4⟩ := weighted_row hν hw
  have hm := mom2_eq K C hb hs hs4
  have ht := per_tail K P hs hs2
  unfold torMom
  rw [per_sum K P hs]
  set S := ∑' z : Pt ℤ, ((CoordAbs.cabs ((z 0 : ℤ) : Torus P) : ℕ) : ℝ) ^ 2 * row K z
  rw [hm] at ht
  have : -(1 / 2) * S - 1 = -(1 / 2) * (S - -2) := by ring
  rw [this, abs_mul, sub_neg_eq_add]
  rw [sub_neg_eq_add] at ht
  have h2 : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  rw [h2]
  exact mul_le_mul_of_nonneg_left ht (by norm_num)

/-- **The moment for local terms**, uniformly: `|torMom K P - 1| ≤ 16/c² e^{-cP/8} C(c) C_2`. -/
theorem torMom_W (hN : 2 ≤ N) (W : LocalTerms N c Cj) (hCj : 0 ≤ Cj 2) (C : ℝ)
    (hb : ∀ k : Dir → ℝ, mnorm (W.kernel.symbolK k - symbolK0 k) ≤ C * ‖k‖ ^ 3) (P : ℕ+) :
    |torMom W.kernel P - 1| ≤
      16 / c ^ 2 * Real.exp (-(c * (P : ℝ) / 8)) * (Lib.Resolvent.const c 2 * Cj 2) := by
  have hc := W.c_pos
  obtain ⟨hw, hS⟩ := wrow hN W hCj
  have h1 := torMom_sub W.kernel C P hb (by positivity : 0 < c / 2) hw
  have h2 := tail_le (by positivity : 0 < c / 2) P hw
  refine h1.trans ?_
  have h3 : 8 / (c / 2) ^ 2 * Real.exp (-(c / 2 * (P : ℝ) / 4)) = 32 / c ^ 2 * Real.exp (-(c * (P : ℝ) / 8)) := by
    congr 1
    · field_simp; norm_num
    · congr 1; ring
  rw [h3] at h2
  have h4 : 32 / c ^ 2 * Real.exp (-(c * (P : ℝ) / 8)) *
      ∑' z : Pt ℤ, Real.exp (c / 2 * ((z 0).natAbs : ℝ)) * |row W.kernel z| ≤
      32 / c ^ 2 * Real.exp (-(c * (P : ℝ) / 8)) * (Lib.Resolvent.const c 2 * Cj 2) :=
    mul_le_mul_of_nonneg_left hS (by positivity)
  have h5 := h2.trans h4
  calc 1 / 2 * ∑' z : Pt ℤ, (if (P : ℕ) < 2 * (z 0).natAbs then ((z 0 : ℤ) : ℝ) ^ 2 * |row W.kernel z| else 0)
      ≤ 1 / 2 * (32 / c ^ 2 * Real.exp (-(c * (P : ℝ) / 8)) * (Lib.Resolvent.const c 2 * Cj 2)) :=
        mul_le_mul_of_nonneg_left h5 (by norm_num)
    _ = _ := by ring

/-! ## The curl kernel has range one -/

theorem unit_apply_mem (i j : Dir) : (unit i : Pt ℤ) j = 0 ∨ (unit i : Pt ℤ) j = 1 := by
  unfold unit
  by_cases h : i = j
  · subst h; right; simp
  · left; simp [Ne.symm h]

theorem curl_unitField_eq_zero (j : Dir) (q : Plaq ℤ) (f : Link ℤ) (h0 : f.1 j ≠ q.1 j)
    (h1 : f.1 j ≠ q.1 j + 1) : curl (unitField f) q = 0 := by
  have hne : ∀ v : Pt ℤ, (v j = 0 ∨ v j = 1) → ∀ i : Dir, unitField f (q.1 + v, i) = 0 := by
    intro v hv i
    unfold unitField
    rw [Pi.single_apply, if_neg]
    intro h
    have := congrArg (fun l : Link ℤ => l.1 j) h
    simp only [Pi.add_apply] at this
    rcases hv with hv | hv <;> rw [hv] at this
    · exact h0 (by rw [← this]; ring)
    · exact h1 (by rw [← this])
  have hz : ∀ i : Dir, unitField f (q.1, i) = 0 := fun i => by
    have := hne 0 (Or.inl rfl) i
    simpa using this
  unfold curl
  rw [hz, hz, hne _ (unit_apply_mem _ _), hne _ (unit_apply_mem _ _)]
  ring

theorem plaqAround_fst (j : Dir) (q : Plaq ℤ) (hq : q ∈ plaqAround {((0 : Pt ℤ), (1 : Dir))}) :
    q.1 j = 0 ∨ q.1 j = -1 := by
  unfold plaqAround at hq
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and, exists_eq_left] at hq
  obtain ⟨⟨⟨k, ij⟩, hk⟩, _⟩ := hq
  rw [← hk]
  simp only [Pi.sub_apply, Pi.zero_apply, zero_sub]
  fin_cases k
  · simp
  · rcases unit_apply_mem ij.1.1 j with h | h <;> simp [h]
  · rcases unit_apply_mem ij.1.2 j with h | h <;> simp [h]

theorem curlKern_row_eq_zero (j : Dir) (z : Pt ℤ) (hz : 2 ≤ (z j).natAbs) : row curlKern z = 0 := by
  unfold row curlKern
  refine Finset.sum_eq_zero fun q hq => ?_
  rcases plaqAround_fst j q hq with h | h
  · rw [curl_unitField_eq_zero j q (z, 1) (by simp only; omega) (by simp only; omega), mul_zero]
  · rw [curl_unitField_eq_zero j q (z, 1) (by simp only; omega) (by simp only; omega), mul_zero]

theorem curl_row_summable (g : Pt ℤ → ℝ) : Summable fun z => g z * |row curlKern z| := by
  refine summable_of_ne_finset_zero (s := Fintype.piFinset fun _ : Dir => Finset.Icc (-1 : ℤ) 1) ?_
  intro z hz
  simp only [Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hz
  obtain ⟨j, hj⟩ := hz
  rw [curlKern_row_eq_zero j z (by omega), abs_zero, mul_zero]

/-- **The curl kernel**: the torus moment is exactly one for `P ≥ 2`. -/
theorem torMom_curl (P : ℕ+) (hP : 2 ≤ (P : ℕ)) : torMom curlKern P = 1 := by
  have hw : Summable fun z : Pt ℤ => Real.exp (1 * ((z 0).natAbs : ℝ)) * |row curlKern z| :=
    curl_row_summable _
  have h := torMom_sub curlKern 0 P (fun k => by rw [Lib.Torus.symbolK_curl, sub_self]; simp [mnorm]) one_pos hw
  have h0 : ∑' z : Pt ℤ, (if (P : ℕ) < 2 * (z 0).natAbs then ((z 0 : ℤ) : ℝ) ^ 2 * |row curlKern z| else 0) = 0 := by
    refine (tsum_congr fun z => ?_).trans tsum_zero
    split_ifs with hz
    · rw [curlKern_row_eq_zero 0 z (by omega), abs_zero, mul_zero]
    · rfl
  rw [h0, mul_zero] at h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h)

end YMFlow.M2.Proofs.TorusMoment
