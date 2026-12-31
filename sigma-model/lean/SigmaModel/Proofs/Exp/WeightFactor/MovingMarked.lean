module

public import SigmaModel.Proofs.Exp.WeightFactor.MovingFactors

/-! # The compulsory factor after the common sampling motion (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor.PairParameters

open Classical IntegralBase
open scoped Matrix

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (p : PairParameters n G G')

/-- Uniform compulsory comparison in absolute values and in the unmarked rotation jets. -/
theorem markedMoving (hn : 1 ≤ n) (h : p.Angles) {K D Dw : ℝ} (hK : p.Budget K)
    (hRef : p.referenceBudget ≤ K) (hWin : p.windowBudget ≤ K) (hSmall : p.Kc*p.u ≤ 1/4)
    (r j : ℕ) (hr : r ≤ 8) (hj : j ≤ 8)
    (hno : ¬hasOutput p.marks ∨ (r = 0 ∧ j = 0)) (C : Finset (StepLabel G G')) :
    ∃ M ≥ 1, ∃ L ≥ 0, ∃ τ > 0, ∀ {𝕜 : Type} [RCLike 𝕜] (b : PairFactors p C D Dw 𝕜)
      (V : Config G' n) (q : Config G n) (A : Fin j → G' → Skew n)
      (act : Finset (EdgeOf G)) (choice : G' → Option Lattice),
      b.data.t ≤ τ → b.Y.GoodOutput C V →
      (∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ p.w*‖v‖) →
      (∀ y k, choice y = some k → k ∈ b.Y.g.block) →
      let s : StepState n G G' := ⟨p.region,p.marks,V,q⟩
      let t := fun z =>
        {s with V := rotateSpins A z V, q := b.Y.moveInput (heldSites b.Y s C) A z q}
      LiftFlatScore.JetAt r (fun z => b.X.marked (t z) act choice) 0 M ∧
      LiftFlatScore.JetAt r (fun z => b.Y.marked (t z) act choice) 0 M ∧
      LiftFlatScore.JetAt r (fun z => b.X.marked (t z) act choice-b.Y.marked (t z) act choice)
        0 (L*b.data.t) := by
  obtain ⟨M₀,hM₀,hvalue⟩ := p.marked_actual_value hn h hK hSmall
  let M := max M₀ ((max 1 (j:ℝ))^r)
  have hM : 1 ≤ M := (one_le_pow₀ (le_max_left _ _)).trans (le_max_right _ _)
  obtain ⟨L,hL,H⟩ := p.markedLogActual h hK hRef hWin r j hr hj hno
  obtain ⟨C',hC',H'⟩ := marked_difference_jet (E := Fin j → ℝ) (𝕜 := ℝ)
    (n := n) (G := G) (G' := G') r
  let τ := (L+1)⁻¹
  refine ⟨M,hM,C'*M*L,by positivity,τ,by dsimp [τ]; positivity,?_⟩
  intro 𝕜 _ b V q A act choice ht hV hA hc s t
  let f := fun z => {s with V := rotateSpins A z V}
  have hcX : ∀ y k, choice y = some k → k ∈ b.X.g.block := by rw [b.common.same] at hc; exact hc
  have hcData : ∀ y k, choice y = some k → k ∈ b.data.X.g.block := by
    rw [← b.realX]
    exact hcX
  have hAX : UnitDirections b.X A := by rw [UnitDirections,b.angleX]; exact hA
  have hAY : UnitDirections b.Y A := by rw [UnitDirections,b.angleY]; exact hA
  have hx : LiftFlatScore.JetAt r (fun z => b.X.marked (f z) act choice) 0 M := by
    rcases hno with hm|⟨rfl,rfl⟩
    · have H := b.markedX V q act choice hV hm hcX
      have H' : SigmaModel.JetAt r b.X.u' (fun W => b.X.marked ⟨p.region,p.marks,W,q⟩ act choice)
          V 1 := ⟨fun m R => (H.1 m R).of_le (by exact_mod_cast hr),
            fun m hm R hR => H.2 m (hm.trans hr) R hR⟩
      exact (rotation_op_jet H' A hAX zero_le_one).mono (by rw [one_mul]; exact le_max_right _ _)
    · apply singleton_jet
      rw [Real.norm_eq_abs]
      have H := (hvalue b.data V q act choice hcData b.planeX b.planeY).1
      rw [← b.realX,realStep_marked] at H
      exact (by simpa only [f,s,rotate_zero] using H : _ ≤ M₀).trans (le_max_left _ _)
  have hy : LiftFlatScore.JetAt r (fun z => b.Y.marked (f z) act choice) 0 M := by
    rcases hno with hm|⟨rfl,rfl⟩
    · have H := b.markedY V q act choice hV hm hc
      have H' : SigmaModel.JetAt r b.Y.u' (fun W => b.Y.marked ⟨p.region,p.marks,W,q⟩ act choice)
          V 1 := ⟨fun m R => (H.1 m R).of_le (by exact_mod_cast hr),
            fun m hm R hR => H.2 m (hm.trans hr) R hR⟩
      exact (rotation_op_jet H' A hAY zero_le_one).mono (by rw [one_mul]; exact le_max_right _ _)
    · apply singleton_jet
      rw [Real.norm_eq_abs]
      have H := (hvalue b.data V q act choice hcData b.planeX b.planeY).2
      rw [← b.realY,realStep_marked] at H
      exact (by simpa only [f,s,rotate_zero] using H : _ ≤ M₀).trans (le_max_left _ _)
  have hsmall : L*b.data.t ≤ 1 := by
    calc
      _ ≤ L*τ := mul_le_mul_of_nonneg_left ht hL
      _ ≤ (L+1)*τ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (inv_nonneg.mpr (by linarith))
      _ = 1 := mul_inv_cancel₀ (by linarith)
  have hlog := H b.data V q choice A hA b.planeX b.planeY
  have hy' : LiftFlatScore.JetAt r (fun z => b.data.Y.marked (f z) act choice) 0 M := by
    simpa only [← b.realY,realStep_marked] using hy
  have hd := H' b.data.X b.data.Y f act choice 0 (L*b.data.t) M
    (mul_nonneg hL b.data.nonneg) hsmall b.data.common hlog hy'
  have hd' : LiftFlatScore.JetAt r (fun z => b.X.marked (f z) act choice-
      b.Y.marked (f z) act choice) 0 (C'*M*L*b.data.t) := by
    simpa only [← b.realX,← b.realY,realStep_marked,mul_assoc] using hd
  have hmoveX (z : Fin j → ℝ) : b.X.marked (t z) act choice = b.X.marked (f z) act choice := by
    have H := marked_movement b.X s C b.boundsX.grid b.boundsX.coarse b.boundsX.avg
      b.boundsX.size b.boundsX.radius b.boundsX.angle b.boundsX.mask b.marks b.supportX
      act choice hcX A z
    simpa only [t,f,b.common.heldSites,b.common.moveInput] using H
  have hmoveY (z : Fin j → ℝ) : b.Y.marked (t z) act choice = b.Y.marked (f z) act choice :=
    marked_movement b.Y s C b.boundsY.grid b.boundsY.coarse b.boundsY.avg
      b.boundsY.size b.boundsY.radius b.boundsY.angle b.boundsY.mask b.marks b.supportY
      act choice hc A z
  simp only [hmoveX,hmoveY]
  exact ⟨hx,hy,hd'⟩

end SigmaModel.WeightFactor.PairParameters

