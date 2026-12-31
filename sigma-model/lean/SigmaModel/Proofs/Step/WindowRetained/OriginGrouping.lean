module

public import SigmaModel.Proofs.Step.WindowRetained.GatherIntegral
public import SigmaModel.Statements.Step.LowMomentsAssembly

/-! The retained exponent lists at individual origins, L2012 and L2036. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G')

/-- The unmasked first-power sum over the supports admitted by a fixed gather region. -/
@[expose] noncomputable def restrictedExpo (s : StepState n G G') (j : Fin 2) (P : Finset G')
    (o : G') : 𝕜 :=
  ∑ R ∈ P.powerset.filter (fun R => wide X.g X.T' X.M 20 (insert o R) ⊆ P),
    ((if j = 0 then X.expo s .loc o R else 0) +
      X.expo s (.mat j.castSucc) o R + X.expo s (.poly j) o R)

/-- Every retained order-two exponent has exactly one of three kinds. -/
theorem order_two_kind_iff (k : TermKind) :
    k.order = 2 ↔ k = .loc ∨ k = .mat 0 ∨ k = .poly 0 := by
  cases k with
  | mat j => fin_cases j <;> decide
  | poly j => fin_cases j <;> decide
  | _ => decide

/-- The order-four exponents after deleting the moved smooth term. -/
theorem order_four_kind_iff (k : TermKind) :
    k.order = 4 ∧ k ≠ .smooth ↔ k = .mat 1 ∨ k = .poly 1 := by
  cases k with
  | mat j => fin_cases j <;> decide
  | poly j => fin_cases j <;> decide
  | _ => decide

/-- The placement used by every ordinary first power contains its origin. -/
theorem ordinary_origin_mem_supp (k : TermKind) (o : G') (R : Finset G') :
    o ∈ X.supp (.term k o R 0) := by
  unfold StepOn.supp wide
  refine mem_biUnion.mpr ⟨o, by simp [StepOn.place], mem_image.mpr
    ⟨X.T'.lift o, ?_, X.T'.proj_lift o⟩⟩
  unfold planeBall
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · intro i
    simp
  · intro i
    simp
  · rw [sub_self]
    simp [euclNorm]
    positivity

/-- The anchor weights of a retained ordinary list sum to one over the gather region. -/
theorem anchor_sum_on_region (P : Finset G') (a : StepLabel G G')
    (ha : IsOrdinaryFirst a) (hs : X.supp a ⊆ P) :
    (∑ o ∈ P, (X.anchor a o : 𝕜)) = 1 := by
  obtain ⟨k,o,R,rfl,_⟩ := ha
  have ho := hs (ordinary_origin_mem_supp X k o R)
  rw [sum_eq_single o]
  · simp [StepOn.anchor]
  · intro b _ hb
    simp [StepOn.anchor, Ne.symm hb]
  · exact fun h => (h ho).elim

theorem totalFactor_eq_anchor_sum (P : Finset G') (A : Finset (StepLabel G G'))
    (ha : ∀ a ∈ A, IsOrdinaryFirst a ∧ X.supp a ⊆ P) (s : StepState n G G') :
    totalFactor X A s = ∑ o ∈ P, anchoredFactor X A o s := by
  unfold totalFactor anchoredFactor
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha'
  rw [← sum_mul, anchor_sum_on_region X P a (ha a ha').1 (ha a ha').2, one_mul]

end SigmaModel.WindowRetained
