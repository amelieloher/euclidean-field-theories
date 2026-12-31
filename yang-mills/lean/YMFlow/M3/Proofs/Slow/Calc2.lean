module

public import YMFlow.M3.Proofs.Slow.Calc
public import YMFlow.Lib.Ward.RL1

/-!
# l.slow, helper: associativity of the action, linearity, the identity

`app (mul0 F G) f = app F (app G f)` for `RB` kernels and fields of linear growth; `app` is additive in both
arguments; the identity kernel `one0`; `RB` and `Lin` are closed under sums.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Elementwise

namespace YMFlow.M3.Proofs.Slow

open YMFlow

variable {N : ℕ} {S S' S'' : Type}

/-- Exchange of a double sum dominated by a summable double sum of nonnegative reals. -/
theorem tsum_swap_of_le {α β E : Type} [NormedAddCommGroup E] [CompleteSpace E] (h : α → β → E)
    (g : α → β → ℝ) (hg0 : ∀ a b, 0 ≤ g a b) (hhg : ∀ a b, ‖h a b‖ ≤ g a b) (hg1 : ∀ a, Summable (g a))
    (hg2 : Summable fun a => ∑' b, g a b) : ∑' b, ∑' a, h a b = ∑' a, ∑' b, h a b := by
  obtain ⟨hgu, -, -, -⟩ := dbl_sum g hg0 hg1 hg2
  have hu : Summable (Function.uncurry h) := Summable.of_norm_bounded hgu fun q => hhg q.1 q.2
  have hsym : Summable (fun q : β × α => h q.2 q.1) := hu.comp_injective (Equiv.prodComm β α).injective
  exact hu.tsum_comm' (fun a => hu.prod_factor a) fun b => hsym.prod_factor b

theorem app_mul_at {p : S → Dir → ℝ} {p' : S' → Dir → ℝ} {p'' : S'' → Dir → ℝ} {F : S → S' → LieEnd N}
    {G : S' → S'' → LieEnd N} (hF : Lib.Resolvent.RB p p' F) (hG : Lib.Resolvent.RB p' p'' G) {f : S'' → Lie N} (hf : Lib.Resolvent.Lin p'' f) (s : S) :
    ∑' s'', ∑' s', matAct (F s s') (matAct (G s' s'') (f s'')) =
      ∑' s', ∑' s'', matAct (F s s') (matAct (G s' s'') (f s'')) := by
  obtain ⟨C, hC0, hC⟩ := Lib.Resolvent.app_bound hG hf
  obtain ⟨B, -, hB⟩ := hF.le 1
  have h0 := cN_nonneg (N := N)
  refine tsum_swap_of_le _ (fun s' s'' => Lib.Resolvent.cN N * Lib.Resolvent.cN N * (‖F s s'‖ * (‖G s' s''‖ * ‖f s''‖)))
    (fun _ _ => by positivity) (fun s' s'' => ?_) (fun s' => ((hC s').1.mul_left (‖F s s'‖)).mul_left _) ?_
  · refine (Lib.Resolvent.norm_matAct_le _ _).trans ?_
    have := Lib.Resolvent.norm_matAct_le (G s' s'') (f s'')
    calc Lib.Resolvent.cN N * ‖F s s'‖ * ‖matAct (G s' s'') (f s'')‖ ≤ Lib.Resolvent.cN N * ‖F s s'‖ * (Lib.Resolvent.cN N * ‖G s' s''‖ * ‖f s''‖) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  · have hle : ∀ s', ∑' s'', Lib.Resolvent.cN N * Lib.Resolvent.cN N * (‖F s s'‖ * (‖G s' s''‖ * ‖f s''‖)) ≤
        Lib.Resolvent.cN N * Lib.Resolvent.cN N * C * (1 + ‖p s‖) * (‖F s s'‖ * (1 + ‖p s - p' s'‖) ^ 1) := by
      intro s'
      rw [tsum_mul_left, tsum_mul_left, pow_one]
      have h1 := (hC s').2
      have h2 := Lib.Resolvent.one_add_norm_le (p s) (p' s')
      calc Lib.Resolvent.cN N * Lib.Resolvent.cN N * (‖F s s'‖ * ∑' s'', ‖G s' s''‖ * ‖f s''‖) ≤
          Lib.Resolvent.cN N * Lib.Resolvent.cN N * (‖F s s'‖ * (C * ((1 + ‖p s‖) * (1 + ‖p s - p' s'‖)))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (by positivity)
            exact h1.trans (mul_le_mul_of_nonneg_left h2 hC0)
        _ = _ := by ring
    exact Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by positivity) hle ((hB s).1.mul_left _)

theorem app_mul {p : S → Dir → ℝ} {p' : S' → Dir → ℝ} {p'' : S'' → Dir → ℝ} {F : S → S' → LieEnd N}
    {G : S' → S'' → LieEnd N} (hF : Lib.Resolvent.RB p p' F) (hG : Lib.Resolvent.RB p' p'' G) {f : S'' → Lie N} (hf : Lib.Resolvent.Lin p'' f) :
    Lib.Resolvent.app (Lib.Resolvent.pp F G) f = Lib.Resolvent.app F (Lib.Resolvent.app G f) := by
  funext s
  have e1 : Lib.Resolvent.app (Lib.Resolvent.pp F G) f s = ∑' s'', ∑' s', matAct (F s s') (matAct (G s' s'') (f s'')) := by
    simp only [Lib.Resolvent.app, Lib.Resolvent.pp]
    refine tsum_congr fun s'' => ?_
    rw [matAct_tsum_left (mul0_summable hF hG s s'')]
    exact tsum_congr fun s' => YMFlow.Lib.SUChart.matAct_mul _ _ _
  have e2 : Lib.Resolvent.app F (Lib.Resolvent.app G f) s = ∑' s', ∑' s'', matAct (F s s') (matAct (G s' s'') (f s'')) := by
    simp only [Lib.Resolvent.app]
    refine tsum_congr fun s' => ?_
    exact matAct_tsum_right _ (Lib.Resolvent.app_summable hG hf s')
  rw [e1, e2]
  exact app_mul_at hF hG hf s

/-! ## Linearity -/

theorem app_add_ker {p : S → Dir → ℝ} {p' : S' → Dir → ℝ} {F G : S → S' → LieEnd N} (hF : Lib.Resolvent.RB p p' F)
    (hG : Lib.Resolvent.RB p p' G) {f : S' → Lie N} (hf : Lib.Resolvent.Lin p' f) : Lib.Resolvent.app (F + G) f = Lib.Resolvent.app F f + Lib.Resolvent.app G f := by
  funext s
  simp only [Lib.Resolvent.app, Pi.add_apply, Lib.SUChart.matAct_add_left]
  exact (Lib.Resolvent.app_summable hF hf s).tsum_add (Lib.Resolvent.app_summable hG hf s)

theorem app_sub_ker {p : S → Dir → ℝ} {p' : S' → Dir → ℝ} {F G : S → S' → LieEnd N} (hF : Lib.Resolvent.RB p p' F)
    (hG : Lib.Resolvent.RB p p' G) {f : S' → Lie N} (hf : Lib.Resolvent.Lin p' f) : Lib.Resolvent.app (F - G) f = Lib.Resolvent.app F f - Lib.Resolvent.app G f := by
  funext s
  simp only [Lib.Resolvent.app, Pi.sub_apply, Lib.Ward.matAct_sub_left]
  exact (Lib.Resolvent.app_summable hF hf s).tsum_sub (Lib.Resolvent.app_summable hG hf s)

theorem app_sub_fld {p : S → Dir → ℝ} {p' : S' → Dir → ℝ} {F : S → S' → LieEnd N} (hF : Lib.Resolvent.RB p p' F)
    {f g : S' → Lie N} (hf : Lib.Resolvent.Lin p' f) (hg : Lib.Resolvent.Lin p' g) : Lib.Resolvent.app F (f - g) = Lib.Resolvent.app F f - Lib.Resolvent.app F g := by
  funext s
  simp only [Lib.Resolvent.app, Pi.sub_apply, matAct_sub_right]
  exact (Lib.Resolvent.app_summable hF hf s).tsum_sub (Lib.Resolvent.app_summable hF hg s)

theorem app_zero_fld (F : S → S' → LieEnd N) : Lib.Resolvent.app F (0 : S' → Lie N) = 0 := by
  funext s
  simp [Lib.Resolvent.app, Lib.Misc.matAct_zero]

theorem Lin.sub {p : S → Dir → ℝ} {f g : S → Lie N} (hf : Lib.Resolvent.Lin p f) (hg : Lib.Resolvent.Lin p g) : Lib.Resolvent.Lin p (f - g) := by
  obtain ⟨A, hA0, hA⟩ := hf
  obtain ⟨B, hB0, hB⟩ := hg
  exact ⟨A + B, add_nonneg hA0 hB0, fun s => (norm_sub_le (f s) (g s)).trans (by
    have := hA s; have := hB s; nlinarith)⟩

/-! ## The identity -/

/-- The identity kernel at the order `t⁰`. -/
def one0 [DecidableEq S] : S → S → LieEnd N := fun s s' => if s = s' then 1 else 0

theorem one_zero_eq [DecidableEq S] : (TKer.one : TKer N S S) 0 = one0 := by
  funext s s'
  simp [TKer.one, one0]

theorem app_one [DecidableEq S] (f : S → Lie N) : Lib.Resolvent.app (one0 : S → S → LieEnd N) f = f := by
  funext s
  simp only [Lib.Resolvent.app, one0]
  rw [tsum_eq_single s fun s' hs' => by rw [if_neg (Ne.symm hs'), Lib.Ward.zero_matAct]]
  rw [if_pos rfl, Lib.SUChart.matAct_one]

theorem RB_one [DecidableEq S] (p : S → Dir → ℝ) : Lib.Resolvent.RB p p (one0 : S → S → LieEnd N) := by
  intro M
  refine ⟨‖(1 : LieEnd N)‖, fun s => ?_⟩
  have h : ∀ s', ‖(one0 : S → S → LieEnd N) s s'‖ * (1 + ‖p s - p s'‖) ^ M =
      if s' = s then ‖(1 : LieEnd N)‖ else 0 := by
    intro s'
    by_cases hs : s' = s
    · subst hs; simp [one0]
    · simp [one0, Ne.symm hs, hs]
  simp only [h]
  exact ⟨summable_of_ne_finset_zero (s := {s}) fun s' hs' => by simp_all,
    le_of_eq (tsum_ite_eq s _)⟩

theorem RB.add {p : S → Dir → ℝ} {p' : S' → Dir → ℝ} {F G : S → S' → LieEnd N} (hF : Lib.Resolvent.RB p p' F)
    (hG : Lib.Resolvent.RB p p' G) : Lib.Resolvent.RB p p' (F + G) := by
  intro M
  obtain ⟨A, -, hA⟩ := hF.le M
  obtain ⟨B, -, hB⟩ := hG.le M
  refine ⟨A + B, fun s => ?_⟩
  have hle : ∀ s', ‖(F + G) s s'‖ * (1 + ‖p s - p' s'‖) ^ M ≤
      ‖F s s'‖ * (1 + ‖p s - p' s'‖) ^ M + ‖G s s'‖ * (1 + ‖p s - p' s'‖) ^ M := fun s' => by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
  have hs := (hA s).1.add (hB s).1
  have hs' := Summable.of_nonneg_of_le (fun _ => by positivity) hle hs
  exact ⟨hs', (hs'.tsum_le_tsum hle hs).trans (by rw [(hA s).1.tsum_add (hB s).1]; linarith [(hA s).2.1, (hB s).2.1])⟩

theorem RB.neg {p : S → Dir → ℝ} {p' : S' → Dir → ℝ} {F : S → S' → LieEnd N} (hF : Lib.Resolvent.RB p p' F) :
    Lib.Resolvent.RB p p' (-F) := by
  intro M
  obtain ⟨A, hA⟩ := hF M
  exact ⟨A, fun s => by simpa using hA s⟩

theorem RB.sub {p : S → Dir → ℝ} {p' : S' → Dir → ℝ} {F G : S → S' → LieEnd N} (hF : Lib.Resolvent.RB p p' F)
    (hG : Lib.Resolvent.RB p p' G) : Lib.Resolvent.RB p p' (F - G) := by
  rw [sub_eq_add_neg]; exact (RB.add hF) (RB.neg hG)

end YMFlow.M3.Proofs.Slow
