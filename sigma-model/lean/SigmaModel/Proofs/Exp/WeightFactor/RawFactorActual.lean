module

public import SigmaModel.Proofs.Exp.WeightFactor.PairFactors

/-! # Exponent jets for the optional changing factors (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

open Classical

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

theorem expo_real_cast {𝕜 : Type} [RCLike 𝕜] (X : StepOn 𝕜 n G G')
    (s : StepState n G G') (k : TermKind) (o : G') (P : Finset G') (h : k ≠ .smooth) :
    X.expo s k o P = ((realStep X).expo s k o P : 𝕜) := by
  cases k with
  | smooth => exact absurd rfl h
  | loc => simp only [StepOn.expo,realStep_locExp]; split <;> simp
  | mat i => rfl
  | res => rfl
  | tail => rfl
  | poly i => rfl

theorem real_jet_of_cast {𝕜 : Type} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {r : ℕ} {B : ℝ}
    (h : LiftFlatScore.JetAt r (fun z => (f z : 𝕜)) 0 B) :
    LiftFlatScore.JetAt r f 0 B := by
  have H := h.map (RCLike.reCLM : 𝕜 →L[ℝ] ℝ)
  have he : (RCLike.reCLM : 𝕜 →L[ℝ] ℝ) ∘ (fun z => (f z : 𝕜)) = f := by
    funext z
    exact RCLike.ofReal_re _
  simpa only [he,RCLike.reCLM_norm,one_mul] using H

namespace PairParameters

variable (p : PairParameters n G G')

/-- The finite exponents all have a common linear modulus on their individual rotation charts. -/
theorem exponentActual (h : p.Angles) {K D Dw : ℝ} (hK : p.Budget K)
    (hW : p.WalkBudget Dw K) (hDw : 0 ≤ Dw) (r j : ℕ) (hr : r ≤ 8) (hj : j ≤ 8)
    (hno : ¬ hasOutput p.marks ∨ (r = 0 ∧ j = 0)) (C : Finset (StepLabel G G'))
    (k : TermKind) (o : G') (P : Finset G') (i : Fin 3) (hk : k ≠ .smooth)
    (hl : StepLabel.term k o P i ∈ C) :
    ∃ L ≥ 0, ∀ {𝕜 : Type} [RCLike 𝕜] (b : PairFactors p C D Dw 𝕜)
      (V : Config G' n) (q : Config G n) (A : Fin j → G' → Skew n),
      b.Y.GoodOutput C V →
      (∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ p.w*‖v‖) →
      LiftFlatScore.JetAt r
        (fun z => b.data.X.expo ⟨p.region,p.marks,rotateSpins A z V,q⟩ k o P -
          b.data.Y.expo ⟨p.region,p.marks,rotateSpins A z V,q⟩ k o P) 0 (L*b.data.t) := by
  cases k with
  | loc =>
    by_cases hP : P = ∅
    · obtain ⟨L,hL,H⟩ := p.localActual h hK r j hr hj o
      exact ⟨L,hL,fun {𝕜} [RCLike 𝕜] b V q A _ hA => by
        simpa only [StepOn.expo,hP,ite_true,RCLike.ofReal_real_eq_id,id_eq]
          using H b.data V q A hA⟩
    · refine ⟨0,le_rfl,fun {𝕜} [RCLike 𝕜] b V q A _ hA => ?_⟩
      simpa only [StepOn.expo,hP,ite_false,sub_self,zero_mul,norm_zero] using
        LiftFlatScore.JetAt.const r (0:ℝ) (0:Fin j → ℝ)
  | mat a =>
    obtain ⟨L,hL,H⟩ := p.matrixActual h hK hW hDw r j hr hj a o P
    exact ⟨L,hL,fun {𝕜} [RCLike 𝕜] b V q A hV hA => H b.data V q A hA
      (b.walkX V q hV (.mat a) o P i (Or.inr ⟨a,rfl⟩) hl)
      (b.walkY V q hV (.mat a) o P i (Or.inr ⟨a,rfl⟩) hl)⟩
  | res =>
    obtain ⟨L,hL,H⟩ := p.residualActual h hK hW hDw r j hr hj o P
    exact ⟨L,hL,fun {𝕜} [RCLike 𝕜] b V q A hV hA => H b.data V q A hA
      (b.walkX V q hV .res o P i (Or.inl rfl) hl)
      (b.walkY V q hV .res o P i (Or.inl rfl) hl)⟩
  | tail =>
    obtain ⟨L,hL,H⟩ := p.tail_difference r j hr hj hno o P
    exact ⟨L,hL,fun {𝕜} [RCLike 𝕜] b V q A _ hA => H b.data V q A hA⟩
  | poly a =>
    obtain ⟨L,hL,H⟩ := p.polyActual r j (a+1) o P
    exact ⟨L,hL,fun {𝕜} [RCLike 𝕜] b V q A _ _ => H b.data V q A⟩
  | smooth => exact absurd rfl hk

end PairParameters
end SigmaModel.WeightFactor

