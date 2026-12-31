module

public import SigmaModel.Statements.Exp.Terms
public import SigmaModel.Proofs.Exp.SmoothTerms.JetValue
public import SigmaModel.Proofs.Exp.SmoothTerms.AnchorBudget

/-! SmoothTerms, L1648–L1652: value bounds for the masked incoming smooth errors. -/

public section

namespace SigmaModel


namespace ExpSmoothTerms

open Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

private theorem mask_bounds (s : StepState n G G') (E : Finset (EdgeOf G)) :
    0 ≤ X.graphMask s E ∧ X.graphMask s E ≤ 1 := by
  unfold StepOn.graphMask
  split_ifs
  · constructor
    · apply Finset.prod_nonneg
      intro e _
      unfold Bg.descendingCutoff
      exact sub_nonneg.mpr (Real.smoothTransition.le_one _)
    · apply Finset.prod_le_one₀
      · intro e _
        unfold Bg.descendingCutoff
        exact sub_nonneg.mpr (Real.smoothTransition.le_one _)
      · intro e _
        unfold Bg.descendingCutoff
        exact sub_le_self _ (Real.smoothTransition.nonneg _)
  · norm_num
  · norm_num

private theorem mask_short (s : StepState n G G') (E : Finset (EdgeOf G))
    (hu : 0 < X.u) (hm : X.graphMask s E ≠ 0) : X.T.Short X.u E s.q := by
  unfold StepOn.graphMask at hm
  split_ifs at hm with h h'
  · intro e he
    by_contra! ht
    apply hm
    apply Finset.prod_eq_zero he
    unfold Bg.descendingCutoff
    rw [Real.smoothTransition.one_of_one_le, sub_self]
    have hd : 0 < X.u ^ 2 - (X.u / 2) ^ 2 := by nlinarith
    apply (le_div_iff₀ hd).mpr
    nlinarith [sq_nonneg (‖X.T.diff s.q e‖ - X.u)]
  · exact h'
  · exact False.elim (hm rfl)

/-- Finite fiber of the smooth exponent, omitting identically zero functions. -/
noncomputable def inputs (o : G') (P : Finset G') : Finset (InputKey G) :=
  (X.sites {o} ×ˢ ((X.sites P).powerset.filter
    (fun Q => blocksOf X.g X.T X.T' Q = P) ×ˢ (X.edges P).powerset)).filter
      (fun k => X.F k.1 k.2.1 k.2.2 ≠ 0)

@[expose] noncomputable def envelope (N : G → Finset G → Finset (EdgeOf G) → ℝ)
    (o : G') (P : Finset G') : ℝ :=
  ∑ k ∈ inputs X o P, N k.1 k.2.1 k.2.2

theorem input_data {o : G'} {P : Finset G'} {k : InputKey G} (hk : k ∈ inputs X o P) :
    k.1 ∈ X.sites {o} ∧ blocksOf X.g X.T X.T' k.2.1 = P ∧
      X.F k.1 k.2.1 k.2.2 ≠ 0 := by
  obtain ⟨hk, hf⟩ := Finset.mem_filter.mp hk
  obtain ⟨hx, hk⟩ := Finset.mem_product.mp hk
  obtain ⟨hQ, _⟩ := Finset.mem_product.mp hk
  exact ⟨hx, (Finset.mem_filter.mp hQ).2, hf⟩

theorem envelope_nonneg (N : G → Finset G → Finset (EdgeOf G) → ℝ)
    (hN : ∀ x Q E, 0 ≤ N x Q E) (o : G') (P : Finset G') :
    0 ≤ envelope X N o P :=
  Finset.sum_nonneg fun k _ => hN k.1 k.2.1 k.2.2

theorem value_bound {r : ℕ} (N : G → Finset G → Finset (EdgeOf G) → ℝ)
    (hu : 0 < X.u) (hN : ∀ x Q E, 0 ≤ N x Q E)
    (hj : ∀ x Q E, X.T.JetLe r X.u x E (X.F x Q E) (N x Q E))
    (s : StepState n G G') (o : G') (P : Finset G') :
    ‖X.expo s .smooth o P‖ ≤ envelope X N o P := by
  let f (k : InputKey G) := (X.graphMask s k.2.2 : 𝕜) * X.F k.1 k.2.1 k.2.2 s.q
  have he : X.expo s .smooth o P = -∑ k ∈ inputs X o P, f k := by
    change X.smoothExp s o P = _
    unfold StepOn.smoothExp inputs
    rw [Finset.sum_filter, Finset.sum_product]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro Q hQ
    apply Finset.sum_congr rfl
    intro E hE
    by_cases h : X.F x Q E = 0 <;> simp [f, h]
  rw [he, norm_neg]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  by_cases hm : X.graphMask s k.2.2 = 0
  · simp [f, hm, hN]
  have hb := mask_bounds X s k.2.2
  have hv := (hj k.1 k.2.1 k.2.2).norm_le_of_short hu s.q
    (mask_short X s k.2.2 hu hm)
  dsimp [f]
  rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hb.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hb.2).trans hv

theorem jet_bound {r : ℕ} (s : StepState n G G') (o : G') (P : Finset G')
    {B : ℝ} (hB : 0 ≤ B) (hv : ‖X.expo s .smooth o P‖ ≤ B) :
    JetAt r X.u' (fun V => X.expo {s with V := V} .smooth o P) s.V B := by
  have he (V : Config G' n) : X.expo {s with V := V} .smooth o P = X.expo s .smooth o P := rfl
  constructor
  · intro m A
    simp_rw [he]
    exact contDiffAt_const
  · intro m _ A _
    simp_rw [he]
    by_cases hm : m = 0
    · subst m
      rwa [iteratedFDeriv_zero_apply]
    · rw [iteratedFDeriv_const_of_ne hm]
      simpa using hB

end ExpSmoothTerms

end SigmaModel
