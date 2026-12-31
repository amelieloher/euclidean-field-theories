module

public import YMFlow.M1.Proofs.PolyZero.Assemble
import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Graphs.Graphs06
import YMFlow.Lib.Misc.XU3
import YMFlow.Lib.OneStep.OneStep04

/-!
# PolyZero, helper: near rows (Statement 6.10) and far rows (pointwise)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.PolyZero

open MeasureTheory YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)}
  {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}
  {G : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ}
  {Fb : Link (Torus (F.side m)) → ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

/-- The near rows: Statement 6.10 for the real function `f^{ea}`. -/
theorem near_row (hL : LogRadius N c₁) (hχ : CutoffSpec χ₀) (hβ : 3 ≤ F.βs m)
    (hP : ∀ V, IsProbabilityMeasure (F.condLaw m hm1 V)) (h : RowGood F m hm1 D G Fb)
    {e : Link (Torus (F.side m))} (he : ¬ inTreeT K.b e) (a : LieIdx N) {B' : ℝ}
    (hbyp : ∀ (f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
      (Fb : ℝ), _root_.YMFlow.Byparts.FunHyp S f Fb →
        S.norm1U (_root_.YMFlow.Byparts.lhs S f e) ≤ ENNReal.ofReal (Fb * B')) :
    S.norm1U (fun V => S.avg (hRow F m hm1 G e a) V) ≤ ENNReal.ofReal (Fb e * B') := by
  have hlog : 0 < Real.log (F.βs m) := by linarith [Lib.Misc.one_lt_log hβ]
  have h1 := hbyp (rowFn F m hm1 G e a) (Fb e) (h.funHyp S he hlog a)
  have h2 : (fun V => S.avg (hRow F m hm1 G e a) V) = fun V =>
      inner ℝ (lieBasis N a) (_root_.YMFlow.Byparts.lhs S (rowFn F m hm1 G e a) e V) := by
    funext V; exact (inner_lhs S hL hχ hβ h he a V (hP V)).symm
  rw [h2]
  have := norm1U_mono S (fun V => inner ℝ (lieBasis N a)
    (_root_.YMFlow.Byparts.lhs S (rowFn F m hm1 G e a) e V))
    (_root_.YMFlow.Byparts.lhs S (rowFn F m hm1 G e a) e) 1
    (fun V _ => by rw [one_mul]; exact norm_inner_basis_le a _)
  simpa using this.trans (by simpa using h1)

theorem abs_avg_le_at (hL : LogRadius N c₁) (hχ : CutoffSpec χ₀) (hβ : 3 ≤ F.βs m)
    (V : Field (Torus (F.side (m + 1))) (SU N)) (hP : IsProbabilityMeasure (F.condLaw m hm1 V))
    (g : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
    (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ A, (∀ e, inTreeT K.b e → A e = 0) →
      (∀ e, ‖A e‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7)) → |g A (S.Bfld V)| ≤ M) :
    |S.avg g V| ≤ M := by
  have hlog : 0 < Real.log (F.βs m) := by linarith [Lib.Misc.one_lt_log hβ]
  unfold EventSetting.avg
  have := norm_integral_le_of_norm_le_const (μ := F.condLaw m hm1 V)
    (f := fun p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) =>
      S.chi p.1 V • g (S.Afld p.1 V) (S.Bfld V)) (C := M)
    (Filter.Eventually.of_forall fun p => by
      rw [smul_eq_mul, Real.norm_eq_abs]
      by_cases h0 : S.chi p.1 V = 0
      · simp [h0, hM0]
      · rw [abs_mul, abs_of_nonneg (Lib.OneStep.chi_nonneg S hχ _ _)]
        have h1 := hM (S.Afld p.1 V)
          (fun e he => Lib.Graphs.Afld_tree S hL (by have := K.two_le_N; omega) p.1 V e he)
          (fun e => (Lib.Graphs.norm_Afld_lt S hχ hlog p.1 V h0 e).le)
        calc S.chi p.1 V * |g (S.Afld p.1 V) (S.Bfld V)| ≤ 1 * M :=
            mul_le_mul (Lib.OneStep.chi_le_one S hχ _ _) h1 (abs_nonneg _) zero_le_one
          _ = M := one_mul M)
  simpa [Real.norm_eq_abs] using this

/-- The far rows: `|⟨h^{ea}⟩| ≤ F_e ((2 (log α)^{2D+7} + C₁ (log α)^D) + C₁)`. -/
theorem far_row (hL : LogRadius N c₁) (hχ : CutoffSpec χ₀) (hβ : 3 ≤ F.βs m)
    (V : Field (Torus (F.side (m + 1))) (SU N)) (hP : IsProbabilityMeasure (F.condLaw m hm1 V))
    (h : RowGood F m hm1 D G Fb) {e : Link (Torus (F.side m))} (he : ¬ inTreeT K.b e)
    (a : LieIdx N) {C₁ : ℝ}
    (hΓ : ∑ e' : FreeT K.b (F.side m), |F.GammaL m hm1 e e'.1| ≤ C₁)
    (hJ : ∑ f : Link (Torus (F.side (m + 1))),
      |jmapT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) e f| ≤ C₁) :
    |S.avg (hRow F m hm1 G e a) V| ≤
      Fb e * (2 * Real.log (F.βs m) ^ (2 * D + 7) + C₁ * Real.log (F.βs m) ^ D) + C₁ * Fb e := by
  have hlog : 0 < Real.log (F.βs m) := by linarith [Lib.Misc.one_lt_log hβ]
  have hF0 := h.fb_nonneg he hlog
  have hρ : 0 ≤ Real.log (F.βs m) ^ D := Real.rpow_nonneg hlog.le _
  have hr : 0 ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7) :=
    mul_nonneg zero_le_two (Real.rpow_nonneg hlog.le _)
  have hC₁ : 0 ≤ C₁ := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hΓ
  have hJB : ‖F.JL m hm1 (S.Bfld V) e‖ ≤ C₁ * Real.log (F.βs m) ^ D :=
    (norm_JL_le e _ _ (norm_Bfld_le S hβ V)).trans (mul_le_mul_of_nonneg_right hJ hρ)
  refine abs_avg_le_at S hL hχ hβ V hP _ _ (by positivity) ?_
  intro A hA0 hA
  exact h.abs_hRow_le he hlog a _ _ hΓ A _ hA0 hA (norm_Bfld_le_r S hβ V) hJB

end YMFlow.M1.PolyZero
