module

public import Phi44Eps.Statements.S9.Forms
public import Phi44Eps.Proofs.S10.LocalLimit.Cells

/-!
# Integrals of slowly varying functions

Paper `paper/phi44eps.tex`, lines 3243–3275. The bounds of Steps 1 and 2 of the proof of Theorem 9.10 contain integrals over the centres of the test functions, over the length and over the randomness. As functions of the centres the integrands
vary by a bounded factor on the unit cells. So the integrals can be interchanged up to a factor, without a joint measurability: an integral over the centres is comparable with a sum over the cells
(`lintegral_slow_comm_le`, `lintegral_slow_comm_ge`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.LinearLoss

variable {l : ℕ}

/-- `Φ` varies by at most the factor `C` if every centre moves by at most one. -/
@[expose] def Slow (C : ℝ≥0∞) (Φ : (Fin l → Space) → ℝ≥0∞) : Prop := ∀ a a', (∀ i, ‖a i - a' i‖ ≤ 1) → Φ a ≤ C * Φ a'

private def box (n : Fin l → Site) : Set (Fin l → Space) := Set.univ.pi fun i => LocalLimit.cell 1 (n i)

private noncomputable def centre (n : Fin l → Site) : Fin l → Space := fun i => scaledSite 1 (n i)

private theorem measurableSet_box (n : Fin l → Site) : MeasurableSet (box n) := MeasurableSet.univ_pi fun i => LocalLimit.measurableSet_cell 1 (n i)

private theorem disjoint_box : Pairwise (Function.onFun Disjoint (box : (Fin l → Site) → Set (Fin l → Space))) := by
  intro n m hnm
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hnm
  exact Set.disjoint_left.2 fun a ha hb => Set.disjoint_left.1 (LocalLimit.disjoint_cell one_pos hi) (ha i (Set.mem_univ i)) (hb i (Set.mem_univ i))

private theorem iUnion_box : ⋃ n, (box n : Set (Fin l → Space)) = Set.univ := by
  refine Set.eq_univ_of_forall fun a => ?_
  have h (i : Fin l) : ∃ x : Site, a i ∈ LocalLimit.cell 1 x := by
    have : a i ∈ ⋃ x, LocalLimit.cell 1 x := by rw [LocalLimit.iUnion_cell one_pos]; trivial
    exact Set.mem_iUnion.1 this
  choose n hn using h
  exact Set.mem_iUnion.2 ⟨n, fun i _ => hn i⟩

private theorem lintegral_box (μ : Measure (Fin l → Space)) (f : (Fin l → Space) → ℝ≥0∞) : ∫⁻ a, f a ∂μ = ∑' n, ∫⁻ a in box n, f a ∂μ := by
  rw [← lintegral_iUnion measurableSet_box disjoint_box, iUnion_box, Measure.restrict_univ]

private theorem close_centre {n : Fin l → Site} {a : Fin l → Space} (ha : a ∈ box n) (i : Fin l) : ‖a i - centre n i‖ ≤ 1 := by
  exact (LocalLimit.norm_mem_cell one_pos (ha i (Set.mem_univ i))).trans_eq inv_one

private theorem centre_close {n : Fin l → Site} {a : Fin l → Space} (ha : a ∈ box n) (i : Fin l) : ‖centre n i - a i‖ ≤ 1 := by
  rw [norm_sub_rev]
  exact close_centre ha i

/-- The integral over the randomness is moved to the slowly varying factor. -/
theorem lintegral_slow_comm_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (μ : Measure (Fin l → Space)) {C : ℝ≥0∞} (hC : C ≠ ⊤) {f : (Fin l → Space) → ℝ≥0∞} (hf : Measurable f)
    {Φ : Ω → (Fin l → Space) → ℝ≥0∞} (hΦ : ∀ᵐ ω ∂P, Slow C (Φ ω)) (hm : ∀ a, AEMeasurable (fun ω => Φ ω a) P) :
    ∫⁻ ω, ∫⁻ a, f a * Φ ω a ∂μ ∂P ≤ C * C * ∫⁻ a, f a * ∫⁻ ω, Φ ω a ∂P ∂μ := by
  have h1 (ω : Ω) (h : Slow C (Φ ω)) : ∫⁻ a, f a * Φ ω a ∂μ ≤ ∑' n, (∫⁻ a in box n, f a ∂μ) * C * Φ ω (centre n) := by
    rw [lintegral_box]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [mul_assoc, ← lintegral_mul_const _ hf]
    exact setLIntegral_mono' (measurableSet_box n) fun a ha => mul_le_mul_right (h a _ (close_centre ha)) _
  have h2 (n : Fin l → Site) (a : Fin l → Space) (ha : a ∈ box n) : ∫⁻ ω, Φ ω (centre n) ∂P ≤ C * ∫⁻ ω, Φ ω a ∂P := by
    rw [← lintegral_const_mul' _ _ hC]
    exact lintegral_mono_ae (hΦ.mono fun ω h => h _ a (centre_close ha))
  calc _ ≤ ∫⁻ ω, ∑' n, (∫⁻ a in box n, f a ∂μ) * C * Φ ω (centre n) ∂P := lintegral_mono_ae (hΦ.mono h1)
    _ = ∑' n, (∫⁻ a in box n, f a ∂μ) * C * ∫⁻ ω, Φ ω (centre n) ∂P := by
      rw [lintegral_tsum fun n => (hm _).const_mul _]
      exact tsum_congr fun n => lintegral_const_mul'' _ (hm _)
    _ ≤ ∑' n, ∫⁻ a in box n, C * C * (f a * ∫⁻ ω, Φ ω a ∂P) ∂μ := by
      refine ENNReal.tsum_le_tsum fun n => ?_
      rw [mul_assoc, ← lintegral_mul_const _ hf]
      refine setLIntegral_mono' (measurableSet_box n) fun a ha => ?_
      calc _ ≤ f a * (C * (C * ∫⁻ ω, Φ ω a ∂P)) := mul_le_mul_right (mul_le_mul_right (h2 n a ha) _) _
        _ = _ := by ring
    _ = _ := by rw [← lintegral_box, lintegral_const_mul' _ _ (ENNReal.mul_ne_top hC hC)]

private theorem tsum_lintegral_le {X ι : Type*} [MeasurableSpace X] (ν : Measure X) (f : ι → X → ℝ≥0∞) : ∑' i, ∫⁻ r, f i r ∂ν ≤ ∫⁻ r, ∑' i, f i r ∂ν := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have h : ∑ i ∈ s, ∫⁻ r, f i r ∂ν ≤ ∫⁻ r, ∑ i ∈ s, f i r ∂ν := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)
  exact h.trans (lintegral_mono fun r => ENNReal.sum_le_tsum s)

/-- An outer integral over the centres is moved inside, for an arbitrary dependence on the inner variable. -/
theorem lintegral_slow_comm_ge {X : Type*} [MeasurableSpace X] (ν : Measure X) (μ : Measure (Fin l → Space)) {C : ℝ≥0∞} (hC : C ≠ ⊤) {Φ : X → (Fin l → Space) → ℝ≥0∞} (hΦ : ∀ᵐ r ∂ν, Slow C (Φ r)) :
    ∫⁻ a, ∫⁻ r, Φ r a ∂ν ∂μ ≤ C * C * ∫⁻ r, ∫⁻ a, Φ r a ∂μ ∂ν := by
  have hCC := ENNReal.mul_ne_top hC hC
  have h1 (n : Fin l → Site) : ∫⁻ a in box n, ∫⁻ r, Φ r a ∂ν ∂μ ≤ ∫⁻ r, ∫⁻ a in box n, C * C * Φ r a ∂μ ∂ν := by
    calc _ ≤ ∫⁻ _ in box n, ∫⁻ r, C * Φ r (centre n) ∂ν ∂μ :=
          setLIntegral_mono' (measurableSet_box n) fun a ha => lintegral_mono_ae (hΦ.mono fun r h => h a _ (close_centre ha))
      _ = μ (box n) * ∫⁻ r, C * Φ r (centre n) ∂ν := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ r, μ (box n) * (C * Φ r (centre n)) ∂ν := lintegral_const_mul_le _ _
      _ ≤ _ := lintegral_mono_ae (hΦ.mono fun r h => by
          rw [mul_comm, ← setLIntegral_const]
          refine setLIntegral_mono' (measurableSet_box n) fun a ha => ?_
          rw [mul_assoc]
          exact mul_le_mul_right (h _ a (centre_close ha)) _)
  calc _ = ∑' n, ∫⁻ a in box n, ∫⁻ r, Φ r a ∂ν ∂μ := lintegral_box μ _
    _ ≤ ∑' n, ∫⁻ r, ∫⁻ a in box n, C * C * Φ r a ∂μ ∂ν := ENNReal.tsum_le_tsum h1
    _ ≤ ∫⁻ r, ∑' n, ∫⁻ a in box n, C * C * Φ r a ∂μ ∂ν := tsum_lintegral_le ν _
    _ = ∫⁻ r, C * C * ∫⁻ a, Φ r a ∂μ ∂ν := lintegral_congr fun r => by rw [← lintegral_box, lintegral_const_mul' _ _ hCC]
    _ = _ := lintegral_const_mul' _ _ hCC

end Phi44Eps.Proofs.LinearLoss
