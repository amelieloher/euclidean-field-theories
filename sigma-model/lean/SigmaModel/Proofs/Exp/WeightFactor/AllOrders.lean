module

public import SigmaModel.Proofs.Exp.WeightFactor.IntegrandActual

/-! # One modulus for all selection tests through the eighth derivative (L7073–L7092). -/

public section

namespace SigmaModel.WeightFactor.PairParameters

open Classical IntegralBase
open scoped Matrix

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (p : PairParameters n G G')

/-- The eight derivative orders and the value estimate use one linear modulus. -/
theorem integrandAllOrders (hn : 1 ≤ n) (h : p.Angles) {K D Dw : ℝ} (hK : p.Budget K)
    (hW : p.WalkBudget Dw K) (hDw : 0 ≤ Dw)
    (hRef : p.referenceBudget ≤ K) (hWin : p.windowBudget ≤ K) (hSmall : p.Kc*p.u ≤ 1/4)
    (C : Finset (StepLabel G G')) :
    ∃ L ≥ 0, ∃ τ > 0, ∀ {𝕜 : Type} [RCLike 𝕜] (b : PairFactors p C D Dw 𝕜)
      (V : Config G' n) (q : Config G n) (choice : G' → Option Lattice),
      b.data.t ≤ τ → b.Y.GoodOutput C V →
      (∀ y k, choice y = some k → k ∈ b.Y.g.block) →
      ∀ j ≤ 8, (¬hasOutput p.marks ∨ j = 0) →
      ∀ A : Fin j → G' → Skew n,
      (∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ p.w*‖v‖) →
      let s : StepState n G G' := ⟨p.region,p.marks,V,q⟩
      let t := fun z =>
        {s with V := rotateSpins A z V, q := b.Y.moveInput (heldSites b.Y s C) A z q}
      LiftFlatScore.JetAt j
        (fun z => b.X.integrand p.region C (t z).V choice (t z).q -
          b.Y.integrand p.region C (t z).V choice (t z).q) 0 (L*b.data.t) := by
  have H (j : Fin 9) : ∃ L ≥ 0, ∃ τ > 0, ∀ {𝕜 : Type} [RCLike 𝕜]
      (b : PairFactors p C D Dw 𝕜) (V : Config G' n) (q : Config G n)
      (choice : G' → Option Lattice),
      b.data.t ≤ τ → b.Y.GoodOutput C V →
      (∀ y k, choice y = some k → k ∈ b.Y.g.block) →
      (¬hasOutput p.marks ∨ j.val = 0) →
      ∀ A : Fin j.val → G' → Skew n,
      (∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ p.w*‖v‖) →
      let s : StepState n G G' := ⟨p.region,p.marks,V,q⟩
      let t := fun z =>
        {s with V := rotateSpins A z V, q := b.Y.moveInput (heldSites b.Y s C) A z q}
      LiftFlatScore.JetAt j.val
        (fun z => b.X.integrand p.region C (t z).V choice (t z).q -
          b.Y.integrand p.region C (t z).V choice (t z).q) 0 (L*b.data.t) := by
    by_cases hno : ¬hasOutput p.marks ∨ j.val = 0
    · have hj : j.val ≤ 8 := by omega
      have hno' : ¬hasOutput p.marks ∨ (j.val = 0 ∧ j.val = 0) :=
        hno.imp id (fun h => ⟨h,h⟩)
      obtain ⟨L,hL,τ,hτ,H⟩ := p.integrandActual hn h hK hW hDw hRef hWin hSmall
        j.val j.val hj hj hno' C
      exact ⟨L,hL,τ,hτ,fun {𝕜} [RCLike 𝕜] b V q choice ht hV hc _ A hA =>
        H b V q A choice ht hV hA hc⟩
    · exact ⟨0,le_rfl,1,zero_lt_one,
        fun {𝕜} [RCLike 𝕜] b V q choice ht hV hc hn A hA => (hno hn).elim⟩
  choose L hL τ hτ H' using H
  let L' := ∑ j : Fin 9, L j
  let τ' := Finset.univ.inf' Finset.univ_nonempty τ
  refine ⟨L',Finset.sum_nonneg fun j _ => hL j,τ',
    (Finset.lt_inf'_iff _).2 (fun j _ => hτ j),?_⟩
  intro 𝕜 _ b V q choice ht hV hc j hj hn A hA
  let i : Fin 9 := ⟨j,by omega⟩
  have hτ' : τ' ≤ τ i := Finset.inf'_le _ (Finset.mem_univ i)
  have H := H' i b V q choice (ht.trans hτ') hV hc hn A hA
  exact H.mono (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ => hL i) (Finset.mem_univ i)) b.data.nonneg)

end SigmaModel.WeightFactor.PairParameters


