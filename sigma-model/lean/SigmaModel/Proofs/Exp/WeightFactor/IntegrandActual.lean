module

public import SigmaModel.Proofs.Exp.WeightFactor.MovingMarked
public import SigmaModel.Proofs.Exp.WeightFactor.MarkedProduct

/-! # A common modulus for the selection integrand on each finite chart (L7073–L7092). -/

public section

namespace SigmaModel.WeightFactor.PairParameters

open Classical IntegralBase
open scoped Matrix

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (p : PairParameters n G G')

/-- Uniform comparison of the whole moving integrand. All constants precede the nearby pair. -/
theorem integrandActual (hn : 1 ≤ n) (h : p.Angles) {K D Dw : ℝ} (hK : p.Budget K)
    (hW : p.WalkBudget Dw K) (hDw : 0 ≤ Dw)
    (hRef : p.referenceBudget ≤ K) (hWin : p.windowBudget ≤ K) (hSmall : p.Kc*p.u ≤ 1/4)
    (r j : ℕ) (hr : r ≤ 8) (hj : j ≤ 8)
    (hno : ¬hasOutput p.marks ∨ (r = 0 ∧ j = 0)) (C : Finset (StepLabel G G')) :
    ∃ L ≥ 0, ∃ τ > 0, ∀ {𝕜 : Type} [RCLike 𝕜] (b : PairFactors p C D Dw 𝕜)
      (V : Config G' n) (q : Config G n) (A : Fin j → G' → Skew n)
      (choice : G' → Option Lattice),
      b.data.t ≤ τ → b.Y.GoodOutput C V →
      (∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ p.w*‖v‖) →
      (∀ y k, choice y = some k → k ∈ b.Y.g.block) →
      let s : StepState n G G' := ⟨p.region,p.marks,V,q⟩
      let t := fun z =>
        {s with V := rotateSpins A z V, q := b.Y.moveInput (heldSites b.Y s C) A z q}
      LiftFlatScore.JetAt r
        (fun z => b.X.integrand p.region C (t z).V choice (t z).q -
          b.Y.integrand p.region C (t z).V choice (t z).q) 0 (L*b.data.t) := by
  obtain ⟨M,hM,H⟩ := moving_bound_uniform p C D Dw r j hr hno
  obtain ⟨N,hN,Lm,hLm,τ,hτ,Hm⟩ := p.markedMoving hn h hK hRef hWin hSmall r j hr hj hno C
  choose L hL Hd using fun l : C => p.movingDifference h hK hW hDw r j hr hj hno C l l.property
  let L' := ∑ l : C, L l
  have hL' : 0 ≤ L' := Finset.sum_nonneg fun l _ => hL l
  let B := ((2:ℝ)^r*M)^C.card
  let F := (C.card:ℝ)*B*L'
  let Ltotal := (2:ℝ)^r*(Lm*B+N*F)
  have h2 : 0 ≤ (2:ℝ)^r := pow_nonneg (by norm_num) _
  have hB : 0 ≤ B := pow_nonneg (mul_nonneg h2 (zero_le_one.trans hM)) _
  have hF₀ : 0 ≤ F := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB) hL'
  have hLT : 0 ≤ Ltotal := mul_nonneg h2
    (add_nonneg (mul_nonneg hLm hB) (mul_nonneg (zero_le_one.trans hN) hF₀))
  refine ⟨Ltotal,hLT,τ,hτ,?_⟩
  intro 𝕜 _ b V q A choice hτ' hV hA hc s t
  have ht := b.data.nonneg
  have hF := finite_product_jet_difference C
    (fun l z => b.X.factor (t z) l) (fun l z => b.Y.factor (t z) l) hM
    (mul_nonneg hL' ht) (fun l hl => (H b V q A hV hA l hl).1)
    (fun l hl => (H b V q A hV hA l hl).2)
    (fun l hl => (Hd ⟨l,hl⟩ b V q A hV hA).mono
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => hL i)
        (Finset.mem_univ (⟨l,hl⟩ : C))) ht))
  let act := (b.Y.edges p.region).filter fun e => StepLabel.fineMark e true ∈ C
  obtain ⟨hmX,hmY,hmD⟩ := Hm b V q A act choice hτ' hV hA hc
  have HH := marked_product_difference hmD hmY hF.1 hF.2.2
  have he : (fun z => b.X.integrand p.region C (t z).V choice (t z).q -
        b.Y.integrand p.region C (t z).V choice (t z).q) =
      fun z => (b.X.marked (t z) act choice : 𝕜) * (∏ l ∈ C, b.X.factor (t z) l) -
        (b.Y.marked (t z) act choice : 𝕜) * (∏ l ∈ C, b.Y.factor (t z) l) := by
    funext z
    simp only [StepOn.integrand,t,s,← b.marks,b.common.edges,act]
  rw [he]
  have hcoeff : (2:ℝ)^r*(Lm*b.data.t*B+N*((C.card:ℝ)*B*(L'*b.data.t))) =
      Ltotal*b.data.t := by dsimp [Ltotal,F]; ring
  rw [← hcoeff]
  exact HH

end SigmaModel.WeightFactor.PairParameters

