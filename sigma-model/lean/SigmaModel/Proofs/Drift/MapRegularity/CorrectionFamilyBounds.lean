module

public import SigmaModel.Proofs.Drift.MapRegularity.ActionFamilyEstimates

/-!
# The finite correction jet bound from the three shape families.

L2343–2348. The two moment sums and the joined variance sum satisfy
one common graph estimate, and their linear combination inherits it.
-/

public section

open Finset

namespace SigmaModel.DriftMapRegularity

theorem diagram_family_smooth {m n : ℕ} {α : Type*} [Fintype α] {X : Type} [Fintype X]
    (S : α → DiagramShape m)
    (K : (s : α) → Fin (S s).edges → ℝ → (Fin (S s).internal ⊕ Fin m → X) → ℝ)
    (I : Fin m → X) (u : ℝ)
    (hs : ∀ s e x, ContDiffAt ℝ n (fun t => K s e t x) u) :
    ContDiffAt ℝ n (fun t => ∑ s, (S s).sumValue I (K s) t) u := by
  apply ContDiffAt.sum
  intro s _
  unfold DiagramShape.sumValue
  exact ContDiffAt.sum fun z _ => contDiffAt_prod fun e _ => hs s e _

theorem correction_family_combination {m n N : ℕ} {X : Type} [AddCommGroup X] [Fintype X]
    {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (P : Periods X) (I : Fin (m+1) → X)
    (S₁ : α → DiagramShape (m+1)) (S₂ : β → DiagramShape (m+1))
    (S₃ : γ → DiagramShape (m+1))
    (hN₁ : ∀ s, (S₁ s).internal + (m+1) ≤ N)
    (hN₂ : ∀ s, (S₂ s).internal + (m+1) ≤ N)
    (hN₃ : ∀ s, (S₃ s).internal + (m+1) ≤ N)
    (K₁ : (s : α) → Fin (S₁ s).edges → ℝ → (Fin (S₁ s).internal ⊕ Fin (m+1) → X) → ℝ)
    (K₂ : (s : β) → Fin (S₂ s).edges → ℝ → (Fin (S₂ s).internal ⊕ Fin (m+1) → X) → ℝ)
    (K₃ : (s : γ) → Fin (S₃ s).edges → ℝ → (Fin (S₃ s).internal ⊕ Fin (m+1) → X) → ℝ)
    (B₁ : (s : α) → Fin (S₁ s).edges → ℝ)
    (B₂ : (s : β) → Fin (S₂ s).edges → ℝ)
    (B₃ : (s : γ) → Fin (S₃ s).edges → ℝ)
    (u a δ : ℝ) (ha : 0 < a) (hδ : 0 ≤ δ)
    (h₁ : (∀ s e, 0 ≤ B₁ s e) ∧ (∀ s e x, ContDiffAt ℝ n (fun t => K₁ s e t x) u) ∧
      (∀ s e x j, j ≤ n → |iteratedDeriv j (fun t => K₁ s e t x) u| ≤ B₁ s e *
        Real.exp (-a * P.dist (x ((S₁ s).source e)) (x ((S₁ s).target e))) * δ^j))
    (h₂ : (∀ s e, 0 ≤ B₂ s e) ∧ (∀ s e x, ContDiffAt ℝ n (fun t => K₂ s e t x) u) ∧
      (∀ s e x j, j ≤ n → |iteratedDeriv j (fun t => K₂ s e t x) u| ≤ B₂ s e *
        Real.exp (-a * P.dist (x ((S₂ s).source e)) (x ((S₂ s).target e))) * δ^j))
    (h₃ : (∀ s e, 0 ≤ B₃ s e) ∧ (∀ s e x, ContDiffAt ℝ n (fun t => K₃ s e t x) u) ∧
      (∀ s e x j, j ≤ n → |iteratedDeriv j (fun t => K₃ s e t x) u| ≤ B₃ s e *
        Real.exp (-a * P.dist (x ((S₃ s).source e)) (x ((S₃ s).target e))) * δ^j))
    (p : Fin 2) :
    let b := a / N / 2
    let E := Real.exp (b * ⨆ i : Fin (m+1), ⨆ l : Fin (m+1), P.dist (I i) (I l))
    let M := 1 + (∑ s, diagramConstant (S₁ s) n b (B₁ s)) +
      (∑ s, diagramConstant (S₂ s) n b (B₂ s)) +
      (∑ s, diagramConstant (S₃ s) n b (B₃ s))
    let F (t : ℝ) := if p = 0 then ∑ s, (S₁ s).sumValue I (K₁ s) t else
      (∑ s, (S₂ s).sumValue I (K₂ s) t) - (∑ s, (S₃ s).sumValue I (K₃ s) t)/2
    ContDiffAt ℝ n F u ∧
      ∀ j ≤ n, E * |iteratedDeriv j F u| ≤ M * δ^j := by
  intro b E M F
  let M₁ := ∑ s, diagramConstant (S₁ s) n b (B₁ s)
  let M₂ := ∑ s, diagramConstant (S₂ s) n b (B₂ s)
  let M₃ := ∑ s, diagramConstant (S₃ s) n b (B₃ s)
  have hM₁ : 0 ≤ M₁ := sum_nonneg fun s _ => diagramConstant_nonneg _ _ _ _ (h₁.1 s)
  have hM₂ : 0 ≤ M₂ := sum_nonneg fun s _ => diagramConstant_nonneg _ _ _ _ (h₂.1 s)
  have hM₃ : 0 ≤ M₃ := sum_nonneg fun s _ => diagramConstant_nonneg _ _ _ _ (h₃.1 s)
  have hE : 0 ≤ E := Real.exp_nonneg _
  let f₁ (t : ℝ) := ∑ s, (S₁ s).sumValue I (K₁ s) t
  let f₂ (t : ℝ) := ∑ s, (S₂ s).sumValue I (K₂ s) t
  let f₃ (t : ℝ) := ∑ s, (S₃ s).sumValue I (K₃ s) t
  have hs₁ : ContDiffAt ℝ n f₁ u := diagram_family_smooth S₁ K₁ I u h₁.2.1
  have hs₂ : ContDiffAt ℝ n f₂ u := diagram_family_smooth S₂ K₂ I u h₂.2.1
  have hs₃ : ContDiffAt ℝ n f₃ u := diagram_family_smooth S₃ K₃ I u h₃.2.1
  by_cases hp : p = 0
  · have he : F = f₁ := funext fun t => ite_eq_left hp
    rw [he]
    refine ⟨hs₁, fun j hj => ?_⟩
    exact (diagram_family_entry_bound S₁ hN₁ P I K₁ u a δ ha hδ B₁ h₁.1 h₁.2.1
      h₁.2.2 j hj).trans (mul_le_mul_of_nonneg_right (by
        change M₁ ≤ 1 + M₁ + M₂ + M₃
        linarith) (pow_nonneg hδ _))
  · have he : F = fun t => f₂ t - f₃ t / 2 := funext fun t => ite_eq_right hp
    rw [he]
    refine ⟨hs₂.sub (hs₃.div_const 2), fun j hj => ?_⟩
    rw [iteratedDeriv_fun_sub (hs₂.of_le (by exact_mod_cast hj))
      ((hs₃.div_const 2).of_le (by exact_mod_cast hj)), iteratedDeriv_div_const]
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hE).trans ?_
    rw [mul_add, abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ)), ← mul_div_assoc]
    have h₂' := diagram_family_entry_bound S₂ hN₂ P I K₂ u a δ ha hδ B₂ h₂.1 h₂.2.1
      h₂.2.2 j hj
    have h₃' := diagram_family_entry_bound S₃ hN₃ P I K₃ u a δ ha hδ B₃ h₃.1 h₃.2.1
      h₃.2.2 j hj
    change E * |iteratedDeriv j f₂ u| ≤ M₂ * δ^j at h₂'
    change E * |iteratedDeriv j f₃ u| ≤ M₃ * δ^j at h₃'
    calc
      _ ≤ M₂ * δ^j + M₃ * δ^j / 2 := add_le_add h₂' (div_le_div_of_nonneg_right h₃' (by norm_num))
      _ ≤ M * δ^j := by
        change _ ≤ (1 + M₁ + M₂ + M₃) * δ^j
        nlinarith [mul_nonneg hM₁ (pow_nonneg hδ j), mul_nonneg hM₃ (pow_nonneg hδ j),
          pow_nonneg hδ j]

end SigmaModel.DriftMapRegularity

