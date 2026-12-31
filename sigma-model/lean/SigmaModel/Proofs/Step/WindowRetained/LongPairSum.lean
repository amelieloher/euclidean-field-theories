module

public import SigmaModel.Proofs.Step.WindowRetained.CovarianceJets
public import SigmaModel.Proofs.Step.LowExpansion.FormalSizes
public import SigmaModel.Proofs.Step.Contraction.JetSums

/-! A connected pair of far origins contains a long label. Only its absolute
charge is needed in the finite pair sum, LowWindowRetainedBound, L2050–L2060. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset LowExpansionAux

variable {G I : Type} [AddCommGroup G] {n r : ℕ}
  {T : Periods G} {u : ℝ} {o : G} {E : Finset (EdgeOf G)}

theorem connected_long_sum (S U : Finset I) (long₁ long₂ : I → Prop)
    (w : I → ℝ) (hW : ∀ i, 0 ≤ w i) (D : ℝ) (hD : 0 ≤ D)
    (f : I → I → Config G n → ℝ) (hu : 0 < u)
    (h : ∀ i ∈ S, ∀ j ∈ U, T.SmoothLe r u o E (f i j) (D*w i*w j))
    (hzero : ∀ i ∈ S, ∀ j ∈ U, ¬ long₁ i → ¬ long₂ j →
      ∀ V, (∀ e ∈ E, ‖T.diff V e‖ < 4*u) → f i j V = 0) :
    T.SmoothLe r u o E (fun V => ∑ i ∈ S, ∑ j ∈ U, f i j V)
      (D*(∑ i ∈ S.filter long₁, w i)*(∑ j ∈ U, w j) +
        D*(∑ i ∈ S, w i)*(∑ j ∈ U.filter long₂, w j)) := by
  let S₁ := S.filter long₁
  let S₂ := S.filter (fun i => ¬ long₁ i)
  let U₁ := U.filter long₂
  have h₁ := smoothLe_sum_real S₁ (fun i V => ∑ j ∈ U, f i j V)
    (fun i => ∑ j ∈ U, D*w i*w j)
    (fun i hi => smoothLe_sum_real U (f i) _ (h i (mem_filter.mp hi).1))
  have h₂ := smoothLe_sum_real S₂ (fun i V => ∑ j ∈ U₁, f i j V)
    (fun i => ∑ j ∈ U₁, D*w i*w j)
    (fun i hi => smoothLe_sum_real U₁ (f i) _
      (fun j hj => h i (mem_filter.mp hi).1 j (mem_filter.mp hj).1))
  have H := h₁.add h₂
  have he (V : Config G n) (hV : ∀ e ∈ E, ‖T.diff V e‖ < 4*u) :
      (∑ i ∈ S₁, ∑ j ∈ U, f i j V)+(∑ i ∈ S₂, ∑ j ∈ U₁, f i j V) =
        ∑ i ∈ S, ∑ j ∈ U, f i j V := by
    simp only [S₁,S₂,U₁,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    by_cases hl : long₁ i
    · simp [hl]
    · simp only [hl,ite_false,not_false_eq_true,ite_true,zero_add]
      apply sum_congr rfl
      intro j hj
      by_cases hlong : long₂ j
      · simp [hlong]
      · simp [hlong,hzero i hi j hj hl hlong V hV]
  apply smoothLe_mono_real (Tools.smoothLe_congr_test hu H he)
  simp_rw [← mul_sum]
  rw [← sum_mul,← sum_mul,← mul_sum,← mul_sum]
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun i _ _ => hW i)) hD) (sum_nonneg fun j _ => hW j)

end SigmaModel.WindowRetained
