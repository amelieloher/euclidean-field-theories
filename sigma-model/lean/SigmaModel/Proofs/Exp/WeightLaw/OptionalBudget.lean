module

public import SigmaModel.Proofs.Exp.WeightLaw.TestBounds

/-! # Pointwise optional-factor bounds on the marked and unmarked output domains
(L7080–L7092). -/

public section

namespace SigmaModel.WeightLaw

open IntegralBase Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

private theorem cutoff_range (a b s : ℝ) :
    0 ≤ Bg.descendingCutoff a b s ∧ Bg.descendingCutoff a b s ≤ 1 := by
  unfold Bg.descendingCutoff
  exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),by
    linarith [Real.smoothTransition.nonneg ((s-a)/(b-a))]⟩

/-- The optional factors are uniformly bounded on the walk domain, including marked
output configurations. This uses the value estimates of the kinds. -/
theorem optional_factor_bound (s : StepState n G G') (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hu : 0 < X.u) (hK : 0 < X.Kc)
    (w : TermKind → G' → Finset G' → ℝ)
    (hw : ∀ k, X.KindBound 8 k (w k)) (hw' : ∀ k o P, w k o P ≤ 1)
    (hN : ∀ P J q, ‖X.K P J q‖ ≤ 1)
    (hpow : ∀ (p : Fin 3) (z : 𝕜), ‖z‖ ≤ 1 → ‖StepOn.powerPart p z‖ ≤ C₀)
    (l : StepLabel G G') (hB : X.supp l ⊆ s.B) (hgood : X.IsGood s (X.supp l)) :
    ‖X.factor s l‖ ≤ C₀ := by
  have h₁ : ∀ x, 0 ≤ X.cutB (X.turnSq s.V s.q x) ∧
      X.cutB (X.turnSq s.V s.q x) ≤ 1 := fun x => cutoff_range _ _ _
  have h₂ : ∀ x, 0 ≤ X.cutA (X.turnSq s.V s.q x) ∧
      X.cutA (X.turnSq s.V s.q x) ≤ 1 := fun x => cutoff_range _ _ _
  have hatt (P : Finset G') : 0 ≤ X.att s P ∧ X.att s P ≤ 1 := by
    unfold StepOn.att
    exact ⟨Finset.prod_nonneg fun x _ => (h₁ x).1,
      Finset.prod_le_one₀ (fun x _ => (h₁ x).1) (fun x _ => (h₁ x).2)⟩
  have hattN (P : Finset G') : ‖(X.att s P : 𝕜)‖ ≤ 1 := by
    rw [RCLike.norm_ofReal,abs_of_nonneg (hatt P).1]
    exact (hatt P).2
  have hprof (a : EdgeOf G ⊕ G') :
      0 ≤ X.profile s.q s.V (X.chosen (fun _ => none) s.q) a ∧
      X.profile s.q s.V (X.chosen (fun _ => none) s.q) a ≤ 1 := by
    cases a <;> exact cutoff_range _ _ _
  cases l with
  | old P J =>
    unfold StepOn.factor
    rw [norm_mul]
    exact (mul_le_mul (hattN _) (hN P J s.q) (norm_nonneg _) zero_le_one).trans
      (by simpa using hC₀)
  | term k o P p =>
    by_cases hsmall : X.IsSmall s (wide X.g X.T' X.M 10 (X.place (.term k o P 0)))
    · have he := ((hw k).value s o P hB hgood hsmall).trans (hw' k o P)
      unfold StepOn.factor
      rw [norm_mul]
      exact (mul_le_mul (hattN _) (hpow p _ he) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    · let D : Fin 0 → G' → Skew n := fun i => Fin.elim0 i
      have he := (att_zero_germ X s D (X.place (.term k o P 0)) hu hK hsmall).self_of_nhds
      have hzero : X.att s (X.place (.term k o P 0)) = 0 := by
        simpa only [rotate_zero] using he
      change X.att s (X.place (.term k o P p)) = 0 at hzero
      simp [StepOn.factor,hzero,zero_le_one.trans hC₀]
  | prof a =>
    simp only [StepOn.factor,StepOn.beyond]
    split
    · simp [zero_le_one.trans hC₀]
    · rw [RCLike.norm_ofReal,abs_mul,abs_of_nonneg (hatt _).1]
      have hh := abs_le.mpr (show -1 ≤
        X.profile s.q s.V (X.chosen (fun _ => none) s.q) a-1 ∧
        X.profile s.q s.V (X.chosen (fun _ => none) s.q) a-1 ≤ 1 from
        ⟨by linarith [(hprof a).1],by linarith [(hprof a).2]⟩)
      exact (mul_le_mul (hatt _).2 hh (abs_nonneg _) zero_le_one).trans (by simpa using hC₀)
  | chart o =>
    unfold StepOn.factor
    rw [RCLike.norm_ofReal]
    have hprod : 0 ≤ ∏ x ∈ (X.free s.B s.m).filter
        (fun x => X.T.blockOf X.g X.T' x = o ∧ ¬ X.Near s.m 14 (X.T.sitePlace x)),
        X.cutA (X.turnSq s.V s.q x) := Finset.prod_nonneg fun x _ => (h₂ x).1
    have hprod' : (∏ x ∈ (X.free s.B s.m).filter
        (fun x => X.T.blockOf X.g X.T' x = o ∧ ¬ X.Near s.m 14 (X.T.sitePlace x)),
        X.cutA (X.turnSq s.V s.q x)) ≤ 1 :=
      Finset.prod_le_one₀ (fun x _ => (h₂ x).1) (fun x _ => (h₂ x).2)
    exact (abs_le.mpr ⟨by linarith,by linarith⟩ : |(_ : ℝ)-1| ≤ 1).trans hC₀
  | fineMark | blockMark | outMark => simpa [StepOn.factor] using hC₀

end SigmaModel.WeightLaw
