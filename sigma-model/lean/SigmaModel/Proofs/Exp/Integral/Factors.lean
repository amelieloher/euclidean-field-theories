module

public import SigmaModel.Proofs.Exp.Integral.Powers

/-! Optional factors and their failure supports, L1583–L1590 and L1655–L1662. -/

public section

namespace SigmaModel.ExpIntegral

open Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']
variable (X : StepOn 𝕜 n G G') (s : StepState n G G')

private theorem cutoff_range (a b v : ℝ) :
    0 ≤ Bg.descendingCutoff a b v ∧ Bg.descendingCutoff a b v ≤ 1 := by
  unfold Bg.descendingCutoff
  constructor <;> linarith [Real.smoothTransition.nonneg ((v-a)/(b-a)),
    Real.smoothTransition.le_one ((v-a)/(b-a))]

private theorem cutoff_one {a b v : ℝ} (hab : a < b) (hv : v ≤ a) :
    Bg.descendingCutoff a b v = 1 := by
  unfold Bg.descendingCutoff
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hv) (sub_nonneg.mpr hab.le))]
  ring

private theorem cutoff_zero {a b v : ℝ} (hab : a < b) (hv : b ≤ v) :
    Bg.descendingCutoff a b v = 0 := by
  unfold Bg.descendingCutoff
  rw [Real.smoothTransition.one_of_one_le]
  · ring
  · exact (le_div_iff₀ (sub_pos.mpr hab)).2 (by linarith)

private theorem att_range (P : Finset G') : 0 ≤ X.att s P ∧ X.att s P ≤ 1 := by
  unfold StepOn.att
  exact ⟨Finset.prod_nonneg fun _ _ => (cutoff_range _ _ _).1,
    Finset.prod_le_one₀ (fun _ _ => (cutoff_range _ _ _).1)
      (fun _ _ => (cutoff_range _ _ _).2)⟩

private theorem att_small (hK : 0 < X.Kc * X.u) {P : Finset G'} (h : X.att s P ≠ 0) :
    X.IsSmall s (wide X.g X.T' X.M 10 P) := by
  intro x hx hblock
  by_contra! hh
  apply h
  unfold StepOn.att
  apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨hx, hblock⟩)
  exact cutoff_zero (by
    apply (sq_lt_sq₀ (by linarith) (by linarith)).2
    linarith) hh.le

/-- The labels whose bounds are obtained by an event probability. -/
@[expose] def isFailure : StepLabel G G' → Prop
  | .prof _ | .chart _ => True
  | _ => False

@[expose] noncomputable def failures (C : Finset (StepLabel G G')) : Finset (StepLabel G G') :=
  C.filter isFailure

/-- The bound on a factor before extracting the mark and failure decay. -/
@[expose] noncomputable def amplitude (w : TermKind → G' → Finset G' → ℝ)
    (N : Finset G → Finset (EdgeOf G) → ℝ) : StepLabel G G' → ℝ
  | .old P J => N P J
  | .term κ o P r => Real.exp 1 * w κ o P ^ (r.val + 1)
  | _ => 1

omit [AddCommGroup G] [AddCommGroup G'] in
theorem amplitude_nonneg {w : TermKind → G' → Finset G' → ℝ}
    {N : Finset G → Finset (EdgeOf G) → ℝ} (hw : ∀ κ o P, 0 ≤ w κ o P)
    (hN : ∀ P J, 0 ≤ N P J) (l : StepLabel G G') : 0 ≤ amplitude w N l := by
  cases l <;> simp [amplitude, hN, mul_nonneg (Real.exp_nonneg _) (pow_nonneg (hw ..) _)]

private theorem profile_range (a : EdgeOf G ⊕ G') :
    0 ≤ X.profile s.q s.V (X.chosen (fun _ => none) s.q) a ∧
    X.profile s.q s.V (X.chosen (fun _ => none) s.q) a ≤ 1 := by
  cases a <;> exact cutoff_range _ _ _

private theorem profile_factor_le (a : EdgeOf G ⊕ G') :
    ‖X.factor s (.prof a)‖ ≤ 1 := by
  simp only [StepOn.factor, RCLike.norm_ofReal, StepOn.beyond]
  split
  · simp
  · rw [abs_mul, abs_of_nonneg (att_range X s _).1]
    have h := profile_range X s a
    have hh : |X.profile s.q s.V (X.chosen (fun _ => none) s.q) a - 1| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    exact (mul_le_mul (att_range X s _).2 hh (abs_nonneg _) zero_le_one).trans_eq (by ring)

private theorem chart_product_range (o : G') :
    let P := (X.free s.B s.m).filter fun x => X.T.blockOf X.g X.T' x = o ∧
      ¬ X.Near s.m 14 (X.T.sitePlace x)
    0 ≤ (∏ x ∈ P, X.cutA (X.turnSq s.V s.q x)) ∧
      (∏ x ∈ P, X.cutA (X.turnSq s.V s.q x)) ≤ 1 := by
  intro P
  exact ⟨Finset.prod_nonneg fun _ _ => (cutoff_range _ _ _).1,
    Finset.prod_le_one₀ (fun _ _ => (cutoff_range _ _ _).1)
      (fun _ _ => (cutoff_range _ _ _).2)⟩

private theorem chart_factor_le (o : G') : ‖X.factor s (.chart o)‖ ≤ 1 := by
  simp only [StepOn.factor, RCLike.norm_ofReal, abs_le]
  have h := chart_product_range X s o
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Each optional factor is bounded, and the rare ones vanish off their failure event. -/
theorem failure_factor_zero (hu : 0 < X.u) (hW : 0 < X.W) (hK : 0 < X.Kc)
    (l : StepLabel G G') (hl : isFailure l) (h : ¬ X.Fails s l) :
    X.factor s l = 0 := by
  cases l with
  | prof a =>
    simp only [StepOn.factor, StepOn.beyond]
    split
    · simp
    · rename_i hnear
      have hp : X.profile s.q s.V (X.chosen (fun _ => none) s.q) a = 1 := by
        rcases a with e | Y
        · change Bg.descendingCutoff ((X.u / 4)^2) ((X.u / 2)^2)
            (‖X.T.diff s.q e‖^2) = 1
          apply cutoff_one (by nlinarith)
          have ht : ‖X.T.diff s.q e‖ < X.u / 4 :=
            lt_of_not_ge fun hh => h ⟨hnear, hh⟩
          exact pow_le_pow_left₀ (norm_nonneg _) ht.le _
        · change Bg.descendingCutoff ((X.W * X.u)^2) ((2 * X.W * X.u)^2)
            (‖(s.V Y : Amb n) - X.chosen (fun _ => none) s.q Y‖^2) = 1
          have hWu := mul_pos hW hu
          apply cutoff_one (by nlinarith [sq_pos_of_pos hWu])
          have ht : ‖(s.V Y : Amb n) - X.chosen (fun _ => none) s.q Y‖ < X.W * X.u :=
            lt_of_not_ge fun hh => h ⟨hnear, hh⟩
          exact pow_le_pow_left₀ (norm_nonneg _) ht.le _
      simp [hp]
  | chart o =>
    have hc : (∏ x ∈ (X.free s.B s.m).filter (fun x =>
        X.T.blockOf X.g X.T' x = o ∧ ¬ X.Near s.m 14 (X.T.sitePlace x)),
        X.cutA (X.turnSq s.V s.q x)) = 1 := by
      apply Finset.prod_eq_one
      intro x hx
      obtain ⟨hx, hb, hn⟩ := Finset.mem_filter.mp hx
      have ht : X.turnSq s.V s.q x < (X.Kc * X.u)^2 :=
        lt_of_not_ge fun hh => h ⟨x, hx, hb, hn, hh⟩
      have hKu := mul_pos hK hu
      exact cutoff_one (by nlinarith [sq_pos_of_pos hKu]) ht.le
    simp [StepOn.factor, hc]
  | _ => simp [isFailure] at hl

theorem factor_le {r : ℕ} {w : TermKind → G' → Finset G' → ℝ}
    {N : Finset G → Finset (EdgeOf G) → ℝ}
    (hw : ∀ κ, X.KindBound r κ (w κ)) (hw₁ : ∀ κ o P, w κ o P ≤ 1)
    (hN : ∀ P J q, ‖X.K P J q‖ ≤ N P J) (hK : 0 < X.Kc * X.u)
    (l : StepLabel G G') (hsub : X.supp l ⊆ s.B) (hgood : X.IsGood s (X.supp l)) :
    ‖X.factor s l‖ ≤ amplitude w N l := by
  cases l with
  | old P J =>
    simp only [StepOn.factor, norm_mul, RCLike.norm_ofReal, amplitude]
    rw [abs_of_nonneg (att_range X s _).1]
    exact (mul_le_mul (att_range X s _).2 (hN P J s.q) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  | term κ o P p =>
    simp only [StepOn.factor, amplitude, norm_mul, RCLike.norm_ofReal]
    by_cases ha : X.att s (X.place (.term κ o P p)) = 0
    · simp [ha, mul_nonneg (Real.exp_nonneg _) (pow_nonneg ((hw κ).nonneg o P) _)]
    · have hs := att_small X s hK ha
      have hv := (hw κ).value s o P hsub hgood hs
      rw [abs_of_nonneg (att_range X s _).1]
      have hp := powerPart_norm_le p (X.expo s κ o P) (hv.trans (hw₁ κ o P))
      exact (mul_le_mul (att_range X s _).2 hp (norm_nonneg _) zero_le_one).trans (by
        rw [one_mul]
        gcongr)
  | prof a => exact profile_factor_le X s a
  | chart o => exact chart_factor_le X s o
  | fineMark | blockMark | outMark => simp [StepOn.factor, amplitude]

end SigmaModel.ExpIntegral
