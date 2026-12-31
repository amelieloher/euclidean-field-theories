module

public import SigmaModel.Proofs.Bg.Lp.Square.Martingale

/-! The centred finite sum estimate used in L5012–L5016. -/

public section

open MeasureTheory Finset
open scoped ENNReal RealInnerProductSpace

namespace SigmaModel.CostAngleChord

/-- A finite sum of increments with zero pairing against their preceding partial sum.
The added biases need only satisfy the triangle inequality. -/
theorem orthogonal_sum_bound {Ω E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : Measure Ω)
    (q : ℝ) (hq : 2 ≤ q) (h : ℕ)
    (U W : ℕ → Ω → E) (a c : ℝ) (ha : 0 ≤ a)
    (hU : ∀ i < h, MemLp (U i) (ENNReal.ofReal q) μ)
    (hW : ∀ i < h, MemLp (W i) (ENNReal.ofReal q) μ)
    (hUn : ∀ i < h, lpNorm (U i) (ENNReal.ofReal q) μ ≤ a)
    (hWn : ∀ i < h, lpNorm (W i) (ENNReal.ofReal q) μ ≤ c)
    (hz : ∀ i < h, let S := ∑ j ∈ range i, U j
      (∫ ω, ‖S ω‖ ^ (q - 2) * inner ℝ (S ω) (U i ω) ∂μ) = 0) :
    lpNorm (∑ i ∈ range h, (U i + W i)) (ENNReal.ofReal q) μ ≤
      Real.sqrt ((q - 1) * h) * a + h * c := by
  let S : ℕ → Ω → E := fun i => ∑ j ∈ range i, U j
  have hstep (i : ℕ) : S (i + 1) - S i = U i := by
    dsimp [S]
    rw [sum_range_succ]
    abel
  have hp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨hs, hb⟩ := Bg.OrthogonalLq.proof Ω E μ S h q hq
    (by simp [S]) (fun i hi => by rw [hstep]; exact hU i hi)
    (fun i hi => by
      simp_rw [← Pi.sub_apply, hstep]
      exact hz i hi)
  have hzero : S 0 = 0 := by simp [S]
  rw [hzero, lpNorm_zero] at hb
  norm_num at hb
  have hb' : lpNorm (S h) (ENNReal.ofReal q) μ ^ 2 ≤ (q - 1) * h * a ^ 2 := by
    have hh : ∑ i ∈ range h, lpNorm (S (i + 1) - S i) (ENNReal.ofReal q) μ ^ 2 ≤
        (h : ℝ) * a ^ 2 := by
      calc
        _ ≤ ∑ _i ∈ range h, a ^ 2 := sum_le_sum fun i hi => by
          rw [hstep]
          exact pow_le_pow_left₀ lpNorm_nonneg (hUn i (mem_range.mp hi)) 2
        _ = _ := by simp
    have hm := mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ q - 1)
    simpa only [mul_assoc] using hb.trans hm
  have hS : lpNorm (S h) (ENNReal.ofReal q) μ ≤ Real.sqrt ((q - 1) * h) * a := by
    apply (sq_le_sq₀ lpNorm_nonneg (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (by linarith) (Nat.cast_nonneg h))]
    exact hb'
  have hmem : MemLp (∑ i ∈ range h, W i) (ENNReal.ofReal q) μ :=
    by
      convert (memLp_finsetSum (range h) fun i hi => hW i (mem_range.mp hi)) using 1
      funext ω
      exact Finset.sum_apply ω _ _
  rw [sum_add_distrib]
  calc
    _ ≤ lpNorm (S h) (ENNReal.ofReal q) μ +
        lpNorm (∑ i ∈ range h, W i) (ENNReal.ofReal q) μ := lpNorm_add_le hs hp
    _ ≤ Real.sqrt ((q - 1) * h) * a + h * c := by
      apply add_le_add hS
      calc
        _ ≤ ∑ i ∈ range h, lpNorm (W i) (ENNReal.ofReal q) μ :=
          lpNorm_sum_le (fun i hi => hW i (mem_range.mp hi)) hp
        _ ≤ ∑ _i ∈ range h, c := sum_le_sum fun i hi => hWn i (mem_range.mp hi)
        _ = _ := by simp

end SigmaModel.CostAngleChord
