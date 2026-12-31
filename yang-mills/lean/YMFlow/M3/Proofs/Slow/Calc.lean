module

public import YMFlow.M3.Proofs.Slow.Base
public import YMFlow.Lib.Resolvent.XT1

/-!
# l.slow, helper: the calculus of the classes `RB` and `Lin`

`RB` is closed under sums and products (`mul0`); an `RB` kernel maps fields of linear growth to fields of linear
growth, and `app (mul0 F G) f = app F (app G f)` (absolute convergence of the double sums).
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Elementwise

namespace YMFlow.M3.Proofs.Slow

open YMFlow

variable {N : ℕ} {S S' S'' : Type}

/-- Double sums of nonnegative reals: summable on the product, and the order of summation does not matter. -/
theorem dbl_sum {α β : Type} (g : α → β → ℝ) (hg : ∀ x y, 0 ≤ g x y) (h1 : ∀ x, Summable (g x))
    (h2 : Summable fun x => ∑' y, g x y) :
    Summable (Function.uncurry g) ∧ (∀ y, Summable fun x => g x y) ∧ Summable (fun y => ∑' x, g x y) ∧
      ∑' y, ∑' x, g x y = ∑' x, ∑' y, g x y := by
  have hu : Summable (Function.uncurry g) :=
    (summable_prod_of_nonneg (f := Function.uncurry g) fun p => hg p.1 p.2).2 ⟨h1, h2⟩
  have hs : Summable (fun p : β × α => g p.2 p.1) := hu.comp_injective (Equiv.prodComm β α).injective
  refine ⟨hu, fun y => hs.prod_factor y, hs.prod, ?_⟩
  exact hu.tsum_comm' h1 fun y => hs.prod_factor y

theorem RB.norm_le {p : S → Dir → ℝ} {p' : S' → Dir → ℝ} {F : S → S' → LieEnd N} (hF : Lib.Resolvent.RB p p' F) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s s', ‖F s s'‖ ≤ B := by
  obtain ⟨B, hB0, hB⟩ := hF.le 0
  exact ⟨B, hB0, fun s s' => by simpa using (hB s).2.2 s'⟩

theorem app_lin {p : S → Dir → ℝ} {p' : S' → Dir → ℝ} {F : S → S' → LieEnd N} (hF : Lib.Resolvent.RB p p' F)
    {f : S' → Lie N} (hf : Lib.Resolvent.Lin p' f) : Lib.Resolvent.Lin p (Lib.Resolvent.app F f) := by
  obtain ⟨C, hC0, hC⟩ := Lib.Resolvent.app_bound hF hf
  refine ⟨Lib.Resolvent.cN N * C, mul_nonneg cN_nonneg hC0, fun s => ?_⟩
  have hs : Summable (fun s' => Lib.Resolvent.cN N * (‖F s s'‖ * ‖f s'‖)) := (hC s).1.mul_left _
  have hle : ∀ s', ‖matAct (F s s') (f s')‖ ≤ Lib.Resolvent.cN N * (‖F s s'‖ * ‖f s'‖) := fun s' => by
    rw [← mul_assoc]; exact Lib.Resolvent.norm_matAct_le _ _
  have hn : Summable (fun s' => ‖matAct (F s s') (f s')‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hs
  calc ‖Lib.Resolvent.app F f s‖ ≤ ∑' s', ‖matAct (F s s') (f s')‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' s', Lib.Resolvent.cN N * (‖F s s'‖ * ‖f s'‖) := hn.tsum_le_tsum hle hs
    _ = Lib.Resolvent.cN N * ∑' s', ‖F s s'‖ * ‖f s'‖ := tsum_mul_left
    _ ≤ Lib.Resolvent.cN N * (C * (1 + ‖p s‖)) := mul_le_mul_of_nonneg_left (hC s).2 cN_nonneg
    _ = _ := by ring

/-- The double sum of `‖F s s'‖ ‖G s' s''‖ w`, for the product and its action. -/
theorem mul_dbl {p : S → Dir → ℝ} {p' : S' → Dir → ℝ} {p'' : S'' → Dir → ℝ} {F : S → S' → LieEnd N}
    {G : S' → S'' → LieEnd N} (hF : Lib.Resolvent.RB p p' F) (hG : Lib.Resolvent.RB p' p'' G) (M : ℕ) :
    ∃ B : ℝ, ∀ s, Summable (fun s' => ∑' s'', ‖F s s'‖ * ‖G s' s''‖ * (1 + ‖p s - p'' s''‖) ^ M) ∧
      (∀ s', Summable (fun s'' => ‖F s s'‖ * ‖G s' s''‖ * (1 + ‖p s - p'' s''‖) ^ M)) ∧
      ∑' s', ∑' s'', ‖F s s'‖ * ‖G s' s''‖ * (1 + ‖p s - p'' s''‖) ^ M ≤ B := by
  obtain ⟨BF, hBF0, hBF⟩ := hF.le M
  obtain ⟨BG, hBG0, hBG⟩ := hG.le M
  refine ⟨BF * BG, fun s => ?_⟩
  have hw : ∀ s' s'', (1 + ‖p s - p'' s''‖) ^ M ≤ (1 + ‖p s - p' s'‖) ^ M * (1 + ‖p' s' - p'' s''‖) ^ M := by
    intro s' s''
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (Lib.Resolvent.one_add_norm_sub_le _ _ _) M
  have hle : ∀ s' s'', ‖F s s'‖ * ‖G s' s''‖ * (1 + ‖p s - p'' s''‖) ^ M ≤
      (‖F s s'‖ * (1 + ‖p s - p' s'‖) ^ M) * (‖G s' s''‖ * (1 + ‖p' s' - p'' s''‖) ^ M) := by
    intro s' s''
    calc ‖F s s'‖ * ‖G s' s''‖ * (1 + ‖p s - p'' s''‖) ^ M ≤
        ‖F s s'‖ * ‖G s' s''‖ * ((1 + ‖p s - p' s'‖) ^ M * (1 + ‖p' s' - p'' s''‖) ^ M) :=
          mul_le_mul_of_nonneg_left (hw s' s'') (by positivity)
      _ = _ := by ring
  have h1 : ∀ s', Summable (fun s'' => ‖F s s'‖ * ‖G s' s''‖ * (1 + ‖p s - p'' s''‖) ^ M) := fun s' =>
    Summable.of_nonneg_of_le (fun _ => by positivity) (hle s') ((hBG s').1.mul_left _)
  have hin : ∀ s', ∑' s'', ‖F s s'‖ * ‖G s' s''‖ * (1 + ‖p s - p'' s''‖) ^ M ≤
      (‖F s s'‖ * (1 + ‖p s - p' s'‖) ^ M) * BG := fun s' =>
    ((h1 s').tsum_le_tsum (hle s') ((hBG s').1.mul_left _)).trans
      (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (hBG s').2.1 (by positivity))
  have h2 : Summable (fun s' => ∑' s'', ‖F s s'‖ * ‖G s' s''‖ * (1 + ‖p s - p'' s''‖) ^ M) :=
    Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by positivity) hin ((hBF s).1.mul_right _)
  refine ⟨h2, h1, ?_⟩
  calc ∑' s', ∑' s'', ‖F s s'‖ * ‖G s' s''‖ * (1 + ‖p s - p'' s''‖) ^ M ≤
      ∑' s', (‖F s s'‖ * (1 + ‖p s - p' s'‖) ^ M) * BG := h2.tsum_le_tsum hin ((hBF s).1.mul_right _)
    _ = (∑' s', ‖F s s'‖ * (1 + ‖p s - p' s'‖) ^ M) * BG := tsum_mul_right
    _ ≤ BF * BG := mul_le_mul_of_nonneg_right (hBF s).2.1 hBG0

/-- The largest entry of a product of two matrices. -/
theorem norm_mul_le_card (M M' : LieEnd N) : ‖M * M'‖ ≤ Fintype.card (LieIdx N) * (‖M‖ * ‖M'‖) := by
  refine (Matrix.norm_le_iff (by positivity)).2 fun α β => ?_
  rw [Matrix.mul_apply, ← nsmul_eq_mul]
  refine (norm_sum_le_of_le _ fun γ _ => ?_).trans_eq (by rw [Finset.sum_const, Finset.card_univ])
  exact (norm_mul_le _ _).trans (mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm M)
    (Matrix.norm_entry_le_entrywise_sup_norm M') (norm_nonneg _) (norm_nonneg _))

theorem mul0_summable {p : S → Dir → ℝ} {p' : S' → Dir → ℝ} {p'' : S'' → Dir → ℝ} {F : S → S' → LieEnd N}
    {G : S' → S'' → LieEnd N} (hF : Lib.Resolvent.RB p p' F) (hG : Lib.Resolvent.RB p' p'' G) (s : S) (s'' : S'') :
    Summable (fun s' => F s s' * G s' s'') := by
  obtain ⟨BG, -, hBG⟩ := (RB.norm_le hG)
  obtain ⟨_, -, hBF⟩ := hF.le 0
  refine Summable.of_norm_bounded (((hBF s).1.mul_right BG).mul_left (Fintype.card (LieIdx N) : ℝ)) fun s' => ?_
  refine (norm_mul_le_card _ _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  simpa using mul_le_mul_of_nonneg_left (hBG s' s'') (norm_nonneg (F s s'))

theorem RB_mul {p : S → Dir → ℝ} {p' : S' → Dir → ℝ} {p'' : S'' → Dir → ℝ} {F : S → S' → LieEnd N}
    {G : S' → S'' → LieEnd N} (hF : Lib.Resolvent.RB p p' F) (hG : Lib.Resolvent.RB p' p'' G) : Lib.Resolvent.RB p p'' (Lib.Resolvent.pp F G) := by
  intro M
  obtain ⟨B, hB⟩ := mul_dbl hF hG M
  refine ⟨Fintype.card (LieIdx N) * B, fun s => ?_⟩
  obtain ⟨h2, h1, hle⟩ := hB s
  obtain ⟨-, hc, hcs, hcomm⟩ := dbl_sum (fun s' s'' => ‖F s s'‖ * ‖G s' s''‖ * (1 + ‖p s - p'' s''‖) ^ M)
    (fun _ _ => by positivity) h1 h2
  have hpt : ∀ s'', ‖Lib.Resolvent.pp F G s s''‖ * (1 + ‖p s - p'' s''‖) ^ M ≤
      Fintype.card (LieIdx N) * ∑' s', ‖F s s'‖ * ‖G s' s''‖ * (1 + ‖p s - p'' s''‖) ^ M := by
    intro s''
    rw [tsum_mul_right, ← mul_assoc, ← tsum_mul_left]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hs : Summable (fun s' => ‖F s s'‖ * ‖G s' s''‖) := by
      have := hc s''
      by_cases hM : (1 + ‖p s - p'' s''‖) ^ M = 0
      · exact absurd hM (by positivity)
      · simpa [mul_comm, mul_left_comm, mul_assoc, hM] using this.mul_right ((1 + ‖p s - p'' s''‖) ^ M)⁻¹
    have hs' := hs.mul_left (Fintype.card (LieIdx N) : ℝ)
    have hn : Summable (fun s' => ‖F s s' * G s' s''‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun s' => norm_mul_le_card _ _) hs'
    exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum (fun s' => norm_mul_le_card _ _) hs')
  have hcs' := hcs.mul_left (Fintype.card (LieIdx N) : ℝ)
  have hsum : Summable (fun s'' => ‖Lib.Resolvent.pp F G s s''‖ * (1 + ‖p s - p'' s''‖) ^ M) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hpt hcs'
  refine ⟨hsum, (hsum.tsum_le_tsum hpt hcs').trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (hcomm ▸ hle) (Nat.cast_nonneg _)

end YMFlow.M3.Proofs.Slow
