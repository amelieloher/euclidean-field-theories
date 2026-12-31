module

public import SigmaModel.Proofs.Step.Tail.CutoffPath
public import SigmaModel.Proofs.Step.Tail.RegionBudget

/-! Polynomial derivative cost of the three cutoff products (L1818–L1823). -/

public section

namespace SigmaModel.StepTail

open LiftFlatScore OrbitDomination

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

private theorem squared_path_jet {n : ℕ} (w : D → Amb n) (a : D) (B : ℝ)
    (hw : LiftFlatScore.JetAt 8 w a B) :
    LiftFlatScore.JetAt 8 (fun z => ‖w z‖ ^ 2) a (2 ^ 10 * B ^ 2) := by
  have h := hw.inner hw
  simp only [real_inner_self_eq_norm_sq] at h
  refine h.mono ?_
  nlinarith [sq_nonneg B]

private theorem squared_difference_jet {n : ℕ} (v w : D → Amb n) (a : D) (B : ℝ)
    (hv : LiftFlatScore.JetAt 8 v a B)
    (hw : LiftFlatScore.JetAt 8 w a B) :
    LiftFlatScore.JetAt 8 (fun z => ‖v z - w z‖ ^ 2) a (2 ^ 10 * B ^ 2) := by
  have h := (hv.sub hw).inner (hv.sub hw)
  simp only [real_inner_self_eq_norm_sq] at h
  exact h.mono (by ring_nf; rfl)

private theorem cutoff_comp_budget (C : ℝ)
    (hcut : ∀ t a b v : ℝ, 0 < t → t ≤ 1 → t ≤ b - a →
      LiftFlatScore.JetAt 8 (Bg.descendingCutoff a b) v (C * t⁻¹ ^ 8))
    (t a b : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) (htgap : t ≤ b - a)
    (x : D) (B : ℝ) (hB : 1 ≤ B) (f : D → ℝ) (hf : LiftFlatScore.JetAt 8 f x B) :
    LiftFlatScore.JetAt 8 (fun z => Bg.descendingCutoff a b (f z)) x
      ((8 : ℕ).factorial * C * t⁻¹ ^ 8 * B ^ 8) ∧
    ‖Bg.descendingCutoff a b (f x)‖ ≤ 1 := by
  have h := hf.comp (hcut t a b (f x) ht ht₁ htgap)
  refine ⟨h.mono ?_, ?_⟩
  · rw [max_eq_right hB]
    ring_nf
    rfl
  · have h := IntegrandBounded.cutoff_range a b (f x)
    rw [Real.norm_of_nonneg h.1]
    exact h.2

/-- Polynomial bound for the radial, attachment and short-graph cutoff
products in a common chart. -/
theorem masks_budget : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {𝕜 G G' D : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
      [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
      (X : StepOn 𝕜 n G G') (x : G) (Q : Finset G) (E : Finset (EdgeOf G))
      (V : D → Config G' n) (w : D → angleSites X x Q → Amb n)
      (q : D → Config G n) (a : D) (B t : ℝ),
      X.T.sites E ⊆ angleSites X x Q →
      1 ≤ B → 0 < t → t ≤ 7 / 144 →
      t ≤ (3 * X.Kc * X.u) ^ 2 - (2 * X.Kc * X.u) ^ 2 →
      t ≤ X.u ^ 2 - (X.u / 2) ^ 2 →
      (∀ y : angleSites X x Q,
        LiftFlatScore.JetAt 8 (fun z => w z y) a B ∧
        LiftFlatScore.JetAt 8 (fun z => (X.parent (V z) y : Amb n)) a B ∧
        LiftFlatScore.JetAt 8 (fun z => (q z y : Amb n)) a B) →
      let S := 1 + ((angleSites X x Q).card : ℝ) + E.card
      LiftFlatScore.JetAt 8 (fun z =>
        radialMask X x Q (w z) *
          X.att ⟨X.regionOf x Q, ∅, V z, q z⟩ (X.placeOf x Q) *
          X.graphMask ⟨X.regionOf x Q, ∅, V z, q z⟩ E) a
        (C * S ^ 24 * t⁻¹ ^ 192 * B ^ 384) := by
  obtain ⟨C₀, hC₀, hcut⟩ := cutoff_outer_budget
  let C₁ := ((8 : ℕ).factorial : ℝ) * C₀ * (2 : ℝ) ^ 80
  have hC₁ : 1 ≤ C₁ := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hC₀) (by norm_num)
  refine ⟨2 ^ 16 * C₁ ^ 24, one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ hC₁), ?_⟩
  intro 𝕜 G G' D _ _ _ _ _ n X x Q E V w q a B t hE hB ht htr hta htg hpath S
  classical
  have ht₁ : t ≤ 1 := by linarith
  let A := C₁ * t⁻¹ ^ 8 * B ^ 16
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ ((one_le_inv₀ ht).mpr ht₁)))
    (one_le_pow₀ hB)
  have h₀ (a' b' : ℝ) (hab : t ≤ b' - a') (f : D → ℝ)
      (hf : LiftFlatScore.JetAt 8 f a (2 ^ 10 * B ^ 2)) :
      LiftFlatScore.JetAt 8 (fun z => Bg.descendingCutoff a' b' (f z)) a A ∧
      ‖Bg.descendingCutoff a' b' (f a)‖ ≤ 1 := by
    obtain ⟨hj, hv⟩ := cutoff_comp_budget C₀ hcut t a' b' ht ht₁ hab a
      (2 ^ 10 * B ^ 2) (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hB)) f hf
    refine ⟨hj.mono ?_, hv⟩
    dsimp [A, C₁]
    rw [mul_pow, ← pow_mul]
    ring_nf
    rfl
  have hr := cutoff_product_budget (Finset.univ : Finset (angleSites X x Q)) a A hA
    (fun y z => Bg.descendingCutoff (1 / 16) (1 / 9) (‖w z y‖ ^ 2))
    (fun y _ => h₀ _ _ (by linarith) _ (squared_path_jet _ _ _ (hpath y).1))
  have hat := cutoff_product_budget (angleSites X x Q) a A hA
    (fun y z => X.cutB (X.turnSq (V z) (q z) y)) (fun y hy => by
      change LiftFlatScore.JetAt 8 (fun z =>
        Bg.descendingCutoff ((2 * X.Kc * X.u) ^ 2) ((3 * X.Kc * X.u) ^ 2)
          (‖(q z y : Amb n) - X.parent (V z) y‖ ^ 2)) a A ∧ _
      exact h₀ _ _ hta _ (squared_difference_jet _ _ _ _
        (hpath ⟨y, hy⟩).2.2 (hpath ⟨y, hy⟩).2.1))
  have hgr := cutoff_product_budget E a A hA
    (fun e z => Bg.descendingCutoff ((X.u / 2) ^ 2) (X.u ^ 2) (‖X.T.diff (q z) e‖ ^ 2))
    (fun e he => h₀ _ _ htg _ (squared_difference_jet _ _ _ _
      (hpath ⟨X.T.tip e, hE (Finset.mem_union_right _
        (Finset.mem_image_of_mem X.T.tip he))⟩).2.2
      (hpath ⟨e.1, hE (Finset.mem_union_left _
        (Finset.mem_image_of_mem Prod.fst he))⟩).2.2))
  have hr' : LiftFlatScore.JetAt 8 (fun z => radialMask X x Q (w z)) a ((S * A) ^ 8) := by
    refine hr.mono ?_
    simp only [Finset.card_univ, Fintype.card_coe]
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_right (by dsimp [S]; linarith [Nat.cast_nonneg (α := ℝ) E.card])
      (zero_le_one.trans hA)
  have hat' : LiftFlatScore.JetAt 8
      (fun z => X.att ⟨X.regionOf x Q, ∅, V z, q z⟩ (X.placeOf x Q)) a ((S * A) ^ 8) := by
    refine hat.mono ?_
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_right (by dsimp [S]; linarith [Nat.cast_nonneg (α := ℝ) E.card])
      (zero_le_one.trans hA)
  have hgr' : LiftFlatScore.JetAt 8
      (fun z => X.graphMask ⟨X.regionOf x Q, ∅, V z, q z⟩ E) a ((S * A) ^ 8) := by
    simp only [graphMask_empty]
    refine hgr.mono ?_
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_right
      (by dsimp [S]; linarith [Nat.cast_nonneg (α := ℝ) (angleSites X x Q).card])
      (zero_le_one.trans hA)
  refine ((hr'.mul hat').mul hgr').mono ?_
  dsimp only [A]
  simp only [mul_pow, ← pow_mul]
  ring_nf
  rfl

end SigmaModel.StepTail

