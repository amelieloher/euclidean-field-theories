module

public import SigmaModel.Proofs.Spin.SameAncestor.Tilt

/-! L3683–L3687: replace local polynomial data by globally bounded
data for the Gaussian tilt expansion. -/

public section

namespace SigmaModel.SpinSameAncestor

open MeasureTheory Classical
open scoped RealInnerProductSpace

/-- Extend the action coefficient outside the good set by the exact
potential divided by the squared noise. The polynomial and test coefficients
are cut off on the same set, preserving the parity relation. -/
theorem cutoff_polynomial {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s : Set Ω) (hs : MeasurableSet s)
    (g L : ℝ) (hg : 0 < g) (hL : 0 ≤ L)
    (f : Ω → E) (A : ℕ → Ω → E) (U W : Ω → ℝ)
    (hf : StronglyMeasurable f) (hA : ∀ j, StronglyMeasurable (A j))
    (hU : Measurable U) (hW : Measurable W)
    (hAB : ∀ j z, 1 ≤ j → j ≤ 4 → z ∈ s → 2*‖A j z‖ ≤ L)
    (hUB : ∀ z ∈ s, |U z| ≤ L) (hWB : ∀ z, |W z| ≤ L*g^2)
    (hpar : ∀ j k z y, z ∈ s → y ∈ s → 1 ≤ j → j ≤ 4 → 1 ≤ k → k ≤ 4 →
      Odd (j+k) → inner ℝ (A j z) (A k y) = 0)
    (hpot : ∀ z ∈ s, |W z-g^2*U z| ≤ L*g^4)
    (hrem : ∀ z ∈ s, ‖f z-∑ j ∈ Finset.Icc 1 4, g^j • A j z‖ ≤ L*g^5) :
    let f₀ := s.indicator f
    let A₀ := fun j => if 1 ≤ j ∧ j ≤ 4 then s.indicator (A j) else 0
    let U₀ := fun z => if z ∈ s then U z else W z/g^2
    StronglyMeasurable f₀ ∧ (∀ j, StronglyMeasurable (A₀ j)) ∧ Measurable U₀ ∧
    (∀ j z, 1 ≤ j → j ≤ 4 → 2*‖A₀ j z‖ ≤ L) ∧
    (∀ j k z y, Odd (j+k) → inner ℝ (A₀ j z) (A₀ k y) = 0) ∧
    (∀ z, |W z| ≤ L*g^2 ∧ |U₀ z| ≤ L ∧ |W z-g^2*U₀ z| ≤ L*g^4) ∧
    (∀ z, ‖f₀ z-∑ j ∈ Finset.Icc 1 4, g^j • A₀ j z‖ ≤ L*g^5) := by
  classical
  intro f₀ A₀ U₀
  refine ⟨hf.indicator hs,?_,hU.ite hs (hW.div_const _),?_,?_,?_,?_⟩
  · intro j
    dsimp [A₀]
    split
    · exact (hA j).indicator hs
    · exact stronglyMeasurable_zero
  · intro j z hj hj'
    simp only [A₀,ite_eq_left (And.intro hj hj')]
    by_cases hz : z ∈ s
    · rw [Set.indicator_of_mem hz]
      exact hAB j z hj hj' hz
    · simp [Set.indicator_of_notMem hz,hL]
  · intro j k z y ho
    by_cases hj : 1 ≤ j ∧ j ≤ 4
    · by_cases hk : 1 ≤ k ∧ k ≤ 4
      · by_cases hz : z ∈ s
        · by_cases hy : y ∈ s
          · simpa [A₀,hj,hk,hz,hy] using hpar j k z y hz hy hj.1 hj.2 hk.1 hk.2 ho
          · simp [A₀,hj,hk,hy]
        · simp [A₀,hj,hk,hz]
      · simp [A₀,hj,hk]
    · simp [A₀,hj]
  · intro z
    refine ⟨hWB z,?_⟩
    by_cases hz : z ∈ s
    · simp only [U₀,ite_eq_left hz]
      exact ⟨hUB z hz,hpot z hz⟩
    · simp only [U₀,ite_eq_right hz,abs_div,abs_of_nonneg (sq_nonneg g)]
      constructor
      · exact (div_le_iff₀ (sq_pos_of_pos hg)).mpr (hWB z)
      · rw [mul_div_cancel₀ _ (sq_pos_of_pos hg).ne',sub_self,abs_zero]
        positivity
  · intro z
    by_cases hz : z ∈ s
    · change ‖s.indicator f z - _‖ ≤ _
      rw [Set.indicator_of_mem hz]
      have he : (∑ j ∈ Finset.Icc 1 4, g^j • A₀ j z) =
          ∑ j ∈ Finset.Icc 1 4, g^j • A j z := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [A₀,Finset.mem_Icc.mp hj,hz]
      rw [he]
      exact hrem z hz
    · have he : (∑ j ∈ Finset.Icc 1 4, g^j • A₀ j z) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        simp [A₀,Finset.mem_Icc.mp hj,hz]
      rw [he]
      simp only [f₀,Set.indicator_of_notMem hz,sub_zero,norm_zero]
      positivity

end SigmaModel.SpinSameAncestor
