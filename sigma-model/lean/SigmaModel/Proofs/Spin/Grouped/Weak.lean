module

public import SigmaModel.Proofs.Spin.WeakDivergence.Energy

/-! Linear combinations of the weak adjoint identities in L3593. -/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace SigmaModel

theorem SpinWeakDivergence.smul {G : Type} [Fintype G] {n : ℕ}
    {μ : Measure (Config G n)} {U : Config G n → G → Amb n} {f : Config G n → ℝ}
    (h : SpinWeakDivergence μ U f) (a : ℝ) :
    SpinWeakDivergence μ (fun q => a • U q) (fun q => a * f q) := by
  refine ⟨show StronglyMeasurable (a • U) from h.1.const_smul _, h.2.1.const_mul _, ?_, ?_⟩
  · intro q y
    simp [real_inner_smul_right, h.2.2.1 q y]
  · intro F hF
    obtain ⟨hd, ht, he⟩ := h.2.2.2 F hF
    simp only [map_smul, smul_eq_mul, mul_assoc]
    exact ⟨hd.const_mul _, ht.const_mul _, by rw [integral_const_mul, integral_const_mul, he]⟩

theorem SpinWeakDivergence.add {G : Type} [Fintype G] {n : ℕ}
    {μ : Measure (Config G n)} {U V : Config G n → G → Amb n} {f g : Config G n → ℝ}
    (h : SpinWeakDivergence μ U f) (h' : SpinWeakDivergence μ V g) :
    SpinWeakDivergence μ (fun q => U q + V q) (fun q => f q + g q) := by
  refine ⟨h.1.add h'.1, h.2.1.add h'.2.1, ?_, ?_⟩
  · intro q y
    simp [inner_add_right, h.2.2.1 q y, h'.2.2.1 q y]
  · intro F hF
    obtain ⟨hd, ht, he⟩ := h.2.2.2 F hF
    obtain ⟨hd', ht', he'⟩ := h'.2.2.2 F hF
    simp only [map_add, add_mul]
    exact ⟨hd.add hd', ht.add ht', by rw [integral_add hd hd', integral_add ht ht', he, he']⟩

theorem SpinWeakDivergence.sum {G I : Type} [Fintype G] {n : ℕ}
    {μ : Measure (Config G n)} {U : I → Config G n → G → Amb n} {f : I → Config G n → ℝ}
    (s : Finset I) (h : ∀ i ∈ s, SpinWeakDivergence μ (U i) (f i)) :
    SpinWeakDivergence μ (fun q => ∑ i ∈ s, U i q) (fun q => ∑ i ∈ s, f i q) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨stronglyMeasurable_const, integrable_zero _ _ _, by simp, ?_⟩
    intro F _
    simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end SigmaModel
