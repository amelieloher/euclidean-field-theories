module

public import SigmaModel.Proofs.Exp.WeightFactor.OptionalActual

/-! # Optional factor comparison along the common sampling motion (L7080–L7092). -/

public section

namespace SigmaModel.WeightFactor

open Classical IntegralBase
open scoped Matrix

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- The stepwise bound for moving factors is uniform over all scalar fields. -/
theorem moving_bound_uniform (p : PairParameters n G G') (C : Finset (StepLabel G G'))
    (D Dw : ℝ) (r j : ℕ) (hr : r ≤ 8) (hno : ¬hasOutput p.marks ∨ (r = 0 ∧ j = 0)) :
    ∃ M ≥ 1, ∀ {𝕜 : Type} [RCLike 𝕜] (b : PairFactors p C D Dw 𝕜)
      (V : Config G' n) (q : Config G n) (A : Fin j → G' → Skew n),
      b.Y.GoodOutput C V → (∀ i y v, ‖Matrix.toEuclideanLin
        (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ p.w*‖v‖) →
      ∀ l ∈ C, let s : StepState n G G' := ⟨p.region,p.marks,V,q⟩
      let t := fun z =>
        {s with V := rotateSpins A z V, q := b.Y.moveInput (heldSites b.Y s C) A z q}
      LiftFlatScore.JetAt r (fun z => b.X.factor (t z) l) 0 M ∧
      LiftFlatScore.JetAt r (fun z => b.Y.factor (t z) l) 0 M := by
  obtain ⟨C₀,hC₀,hpow⟩ := power_part_uniform
  let M := C₀*(max 1 ((D+4)*(j+1 : ℝ)*(p.freeCount+1)))^8
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le hC₀ (one_le_pow₀ (le_max_left _ _))
  refine ⟨M,hM,fun {𝕜} [RCLike 𝕜] b V q A hV hA l hl => ?_⟩
  intro s t
  have hAX : UnitDirections b.X A := by rw [UnitDirections,b.angleX]; exact hA
  have hAY : UnitDirections b.Y A := by rw [UnitDirections,b.angleY]; exact hA
  rcases hno with hno|⟨rfl,rfl⟩
  · have hx := moving_factor_jets b.X s C b.boundsX.grid b.boundsX.coarse b.boundsX.avg
      b.boundsX.size b.boundsX.radius b.boundsX.angle b.boundsX.mask b.marks b.supportX
      b.boundsX.sym b.boundsX.smooth b.boundsX.cover (b.boundsX.cut s) b.boundsX.kind hno
      b.boundsX.Kc le_rfl hC₀ (hpow 8 le_rfl) b.boundsX.one b.boundsX.Nnonneg
      b.boundsX.Nbound b.boundsX.W l hl (b.goodX V q hV l hl) A hAX
    have hy := moving_factor_jets b.Y s C b.boundsY.grid b.boundsY.coarse b.boundsY.avg
      b.boundsY.size b.boundsY.radius b.boundsY.angle b.boundsY.mask b.marks b.supportY
      b.boundsY.sym b.boundsY.smooth b.boundsY.cover (b.boundsY.cut s) b.boundsY.kind hno
      b.boundsY.Kc le_rfl hC₀ (hpow 8 le_rfl) b.boundsY.one b.boundsY.Nnonneg
      b.boundsY.Nbound b.boundsY.W l hl (b.goodY V q hV l hl) A hAY
    have hD := (b.boundsY.cut s).one_le
    have hJ : 0 ≤ (D+4)*(j+1 : ℝ)*(p.freeCount+1) := by
      have hN : 0 ≤ p.freeCount := by unfold PairParameters.freeCount; positivity
      positivity
    have hpow' (k : ℕ) (hk : k ≤ r) :
        ((D+4)*(j+1 : ℝ)*(p.freeCount+1))^k ≤
          (max 1 ((D+4)*(j+1 : ℝ)*(p.freeCount+1)))^8 :=
      (pow_le_pow_left₀ hJ (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) (hk.trans hr))
    have hX : LiftFlatScore.JetAt r (fun z => b.X.factor (t z) l) 0 M := by
      have he (z : Fin j → ℝ) : b.X.moveInput (heldSites b.X s C) A z q =
          b.Y.moveInput (heldSites b.Y s C) A z q := by
        rw [b.common.heldSites,b.common.moveInput]
      refine ⟨?_,?_⟩
      · simpa only [t,s,he] using hx.1.of_le (by exact_mod_cast hr)
      · intro k hk
        have H := hx.2 k (hk.trans hr)
        simp only [s,he,b.geomX.free] at H
        rw [show (↑(p.ref.free p.region p.marks).card : ℝ) = p.freeCount from rfl] at H
        exact H.trans (mul_le_mul (b.boundsX.envelope_le s C₀ hC₀ l) (hpow' k hk)
          (by positivity) (zero_le_one.trans hC₀))
    have hY : LiftFlatScore.JetAt r (fun z => b.Y.factor (t z) l) 0 M := by
      refine ⟨hy.1.of_le (by exact_mod_cast hr),fun k hk => ?_⟩
      have H := hy.2 k (hk.trans hr)
      simp only [s,b.geomY.free] at H
      rw [show (↑(p.ref.free p.region p.marks).card : ℝ) = p.freeCount from rfl] at H
      exact H.trans (mul_le_mul (b.boundsY.envelope_le s C₀ hC₀ l) (hpow' k hk)
        (by positivity) (zero_le_one.trans hC₀))
    exact ⟨hX,hY⟩
  · have hp (i : Fin 3) (v : 𝕜) (hv : ‖v‖ ≤ 1) : ‖StepOn.powerPart i v‖ ≤ C₀ := by
      have H := hpow 0 (by omega) (fun _ : ℝ => v) 0 i 1 1 zero_le_one le_rfl zero_le_one
        contDiffAt_const (fun k hk => by
          have hk' : k = 0 := by omega
          subst k
          simpa only [norm_iteratedFDeriv_zero,pow_zero,mul_one] using hv)
      simpa only [norm_iteratedFDeriv_zero,Function.comp_apply,one_pow,mul_one,pow_zero] using
        H.2 0 le_rfl
    have hX := b.boundsX.value_bound s C₀ hC₀ hp l (b.supportX l hl) (b.goodX V q hV l hl)
    have hY := b.boundsY.value_bound s C₀ hC₀ hp l (b.supportY l hl) (b.goodY V q hV l hl)
    have ht : t 0 = s := by
      simp only [t,rotate_zero]
      congr 1
      funext x
      simp only [StepOn.moveInput,rotate_zero,ite_self]
    have hc : C₀ ≤ M := le_mul_of_one_le_right (zero_le_one.trans hC₀)
      (one_le_pow₀ (le_max_left _ _))
    exact ⟨singleton_jet _ (by rw [ht]; exact hX.trans hc),
      singleton_jet _ (by rw [ht]; exact hY.trans hc)⟩

namespace PairParameters

variable (p : PairParameters n G G')

/-- The optional factor difference is unchanged by the common motion of chart-only spins. -/
theorem movingDifference (h : p.Angles) {K D Dw : ℝ} (hK : p.Budget K)
    (hW : p.WalkBudget Dw K) (hDw : 0 ≤ Dw) (r j : ℕ) (hr : r ≤ 8) (hj : j ≤ 8)
    (hno : ¬hasOutput p.marks ∨ (r = 0 ∧ j = 0)) (C : Finset (StepLabel G G'))
    (l : StepLabel G G') (hl : l ∈ C) :
    ∃ L ≥ 0, ∀ {𝕜 : Type} [RCLike 𝕜] (b : PairFactors p C D Dw 𝕜)
      (V : Config G' n) (q : Config G n) (A : Fin j → G' → Skew n),
      b.Y.GoodOutput C V → (∀ i y v, ‖Matrix.toEuclideanLin
        (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ p.w*‖v‖) →
      let s : StepState n G G' := ⟨p.region,p.marks,V,q⟩
      let t := fun z =>
        {s with V := rotateSpins A z V, q := b.Y.moveInput (heldSites b.Y s C) A z q}
      LiftFlatScore.JetAt r (fun z => b.X.factor (t z) l-b.Y.factor (t z) l) 0 (L*b.data.t) := by
  by_cases ht : ∃ k o P i, l = .term k o P i
  · obtain ⟨k,o,P,i,rfl⟩ := ht
    obtain ⟨L,hL,H⟩ := p.termActual h hK hW hDw r j hr hj hno C k o P i hl
    refine ⟨L,hL,fun {𝕜} [RCLike 𝕜] b V q A hV hA => ?_⟩
    intro s t
    have hx := factor_movement b.X s C b.boundsX.grid b.boundsX.coarse b.boundsX.avg
      b.boundsX.size b.boundsX.radius b.boundsX.angle b.boundsX.mask b.marks b.supportX
      b.boundsX.sym b.boundsX.smooth b.boundsX.cover (.term k o P i) hl (by simp) A
    have hy := factor_movement b.Y s C b.boundsY.grid b.boundsY.coarse b.boundsY.avg
      b.boundsY.size b.boundsY.radius b.boundsY.angle b.boundsY.mask b.marks b.supportY
      b.boundsY.sym b.boundsY.smooth b.boundsY.cover (.term k o P i) hl (by simp) A
    apply (H b V q A hV hA).congr
    apply Filter.Eventually.of_forall
    intro z
    simpa only [t,s,b.common.heldSites,b.common.moveInput] using congrArg₂ (·-·) (hx z) (hy z)
  · refine ⟨0,le_rfl,fun {𝕜} [RCLike 𝕜] b V q A hV hA => ?_⟩
    intro s t
    rw [zero_mul]
    have hz : (fun z => b.X.factor (t z) l-b.Y.factor (t z) l) = fun _ => 0 := by
      funext z
      cases l with
      | term k o P i => exact False.elim (ht ⟨k,o,P,i,rfl⟩)
      | old P J => rw [b.common.old_factor,sub_self]
      | prof a => rw [b.common.prof_factor,sub_self]
      | chart o => rw [b.common.chart_factor,sub_self]
      | fineMark | blockMark | outMark => simp only [StepOn.factor,sub_self]
    rw [hz]
    simpa only [norm_zero] using LiftFlatScore.JetAt.const r (0:𝕜) (0:Fin j → ℝ)

end PairParameters
end SigmaModel.WeightFactor


