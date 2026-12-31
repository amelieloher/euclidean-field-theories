module

public import SigmaModel.Proofs.Exp.WeightFactor.FactorComparison
public import SigmaModel.Proofs.Exp.WeightFactor.ProductUniform
public import SigmaModel.Proofs.Exp.IntegralBase.PowerUniform
public import SigmaModel.Proofs.Exp.IntegralBase.MotionLocal

/-! # Uniform optional-factor bounds in values and output charts (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

open Classical IntegralBase
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- The stepwise geometric and incoming family hypotheses for local rotation tests. -/
structure FactorBounds (X : StepOn 𝕜 n G G') (D : ℝ) where
  grid : X.g.IsLawful
  coarse : X.T.IsCoarse X.g X.T'
  avg : X.O.avg = X.g.avg
  size : 2*(cutRange X.M : ℝ)+X.g.side+1 ≤ X.M
  radius : 0 < X.S.rStar
  angle : 0 < X.u
  mask : X.S.rStar*Real.log (2/X.u)+1 ≤ X.M
  sym : X.sym = Finset.univ ∨ X.sym = turnCodes
  δ : ℝ
  κ : ℝ
  smooth : X.F.IsRegular X.T 8 X.M X.u 32 δ
  cover : X.K.IsRegular X.T X.M X.u 32 κ
  cut : ∀ s, CutoffJets X s D
  Kc : 0 < X.Kc
  W : 0 < X.W
  w : TermKind → G' → Finset G' → ℝ
  kind : ∀ k, X.KindBound 8 k (w k)
  one : ∀ k o P, w k o P ≤ 1
  N : Finset G → Finset (EdgeOf G) → ℝ
  Nnonneg : ∀ P J, 0 ≤ N P J
  Nbound : ∀ P J q, ‖X.K P J q‖ ≤ N P J
  None : ∀ P J, N P J ≤ 1

namespace FactorBounds

variable {X : StepOn 𝕜 n G G'} {D : ℝ} (h : FactorBounds X D)

include h

theorem att_range (s : StepState n G G') (P : Finset G') :
    0 ≤ X.att s P ∧ X.att s P ≤ 1 := by
  unfold StepOn.att
  refine ⟨Finset.prod_nonneg ?_,Finset.prod_le_one₀ ?_ ?_⟩
  all_goals intro x hx
  · simpa only [rotate_zero] using ((h.cut s).cutB (fun i : Fin 0 => Fin.elim0 i) x).2.1 0 |>.1
  · simpa only [rotate_zero] using ((h.cut s).cutB (fun i : Fin 0 => Fin.elim0 i) x).2.1 0 |>.1
  · simpa only [rotate_zero] using ((h.cut s).cutB (fun i : Fin 0 => Fin.elim0 i) x).2.1 0 |>.2

/-- A bare optional factor is bounded by a common constant even on marked outputs. -/
theorem value_bound (s : StepState n G G') (C₀ : ℝ) (hC : 1 ≤ C₀)
    (hpow : ∀ p : Fin 3, ∀ v : 𝕜, ‖v‖ ≤ 1 → ‖StepOn.powerPart p v‖ ≤ C₀)
    (l : StepLabel G G') (hB : X.supp l ⊆ s.B) (hgood : X.IsGood s (X.supp l)) :
    ‖X.factor s l‖ ≤ C₀ := by
  have hcutA (x : G) : 0 ≤ X.cutA (X.turnSq s.V s.q x) ∧
      X.cutA (X.turnSq s.V s.q x) ≤ 1 := by
    simpa only [rotate_zero] using ((h.cut s).cutA (fun i : Fin 0 => Fin.elim0 i) x).2.1 0
  have hprofile (a : EdgeOf G ⊕ G') : 0 ≤ X.profile s.q s.V (X.chosen (fun _ => none) s.q) a ∧
      X.profile s.q s.V (X.chosen (fun _ => none) s.q) a ≤ 1 := by
    simpa only [rotate_zero] using ((h.cut s).profile (fun i : Fin 0 => Fin.elim0 i) a).2.1 0
  cases l with
  | fineMark | blockMark | outMark => simpa only [StepOn.factor,norm_one] using hC
  | old P J =>
    simp only [StepOn.factor,norm_mul,RCLike.norm_ofReal]
    rw [abs_of_nonneg (h.att_range s _).1]
    exact (mul_le_mul (h.att_range s _).2 ((h.Nbound P J s.q).trans (h.None P J))
      (norm_nonneg _) zero_le_one).trans (by simpa using hC)
  | chart o =>
    have h₁ : 0 ≤ ∏ x ∈ (X.free s.B s.m).filter (fun x => X.T.blockOf X.g X.T' x = o ∧
        ¬ X.Near s.m 14 (X.T.sitePlace x)), X.cutA (X.turnSq s.V s.q x) :=
      Finset.prod_nonneg fun x _ => (hcutA x).1
    have h₂ : (∏ x ∈ (X.free s.B s.m).filter (fun x => X.T.blockOf X.g X.T' x = o ∧
        ¬ X.Near s.m 14 (X.T.sitePlace x)), X.cutA (X.turnSq s.V s.q x)) ≤ 1 :=
      Finset.prod_le_one₀ (fun x _ => (hcutA x).1) (fun x _ => (hcutA x).2)
    simp only [StepOn.factor,RCLike.norm_ofReal]
    rw [abs_of_nonpos (sub_nonpos.mpr h₂)]
    linarith
  | prof a =>
    simp only [StepOn.factor,RCLike.norm_ofReal,StepOn.beyond]
    split
    · simp; linarith
    · rw [abs_mul,abs_of_nonneg (h.att_range s _).1]
      have hp : |X.profile s.q s.V (X.chosen (fun _ => none) s.q) a-1| ≤ 1 :=
        abs_le.mpr ⟨by linarith [(hprofile a).1],by linarith [(hprofile a).2]⟩
      exact (mul_le_mul (h.att_range s _).2 hp (abs_nonneg _) zero_le_one).trans
        (by simpa using hC)
  | term k o P i =>
    simp only [StepOn.factor,norm_mul,RCLike.norm_ofReal]
    by_cases hs : X.IsSmall s (wide X.g X.T' X.M 10 (X.place (.term k o P 0)))
    · have he := (h.kind k).value s o P hB hgood hs
      rw [abs_of_nonneg (h.att_range s _).1]
      exact (mul_le_mul (h.att_range s _).2 (hpow i _ (he.trans (h.one k o P)))
        (norm_nonneg _) zero_le_one).trans (by simpa only [one_mul] using (le_rfl : C₀ ≤ C₀))
    · have hgerm := att_zero_germ X s (fun i : Fin 0 => Fin.elim0 i)
        (X.place (.term k o P 0)) h.angle h.Kc hs
      have hz := hgerm.eq_of_nhds
      simp only [rotate_zero] at hz
      have he : X.att s (X.place (.term k o P i)) = 0 := hz
      rw [he,abs_zero,zero_mul]; linarith

theorem envelope_le (s : StepState n G G') (C₀ : ℝ) (hC : 1 ≤ C₀) (l : StepLabel G G') :
    factorEnvelope X s C₀ h.w h.N l ≤ C₀ := by
  cases l with
  | fineMark | blockMark | outMark => exact hC
  | old P J => exact (h.None P J).trans hC
  | chart o =>
    change (if X.Fails s (.chart o) then (1:ℝ) else 0) ≤ C₀
    split <;> linarith
  | prof a =>
    change (if X.Fails s (.prof a) then (1:ℝ) else 0) ≤ C₀
    split <;> linarith
  | term k o P i =>
    simp only [factorEnvelope]
    exact mul_le_of_le_one_right (zero_le_one.trans hC)
      (pow_le_one₀ ((h.kind k).nonneg o P) (h.one k o P))

end FactorBounds
end SigmaModel.WeightFactor

