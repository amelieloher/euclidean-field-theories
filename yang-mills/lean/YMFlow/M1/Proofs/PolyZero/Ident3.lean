module

public import YMFlow.M1.Proofs.PolyZero.Ident2
import YMFlow.Lib.Misc.XU3

/-!
# PolyZero, helper: the integrand `hRow` is Borel and bounded on the ball
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.PolyZero

open MeasureTheory YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)}
  {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}
  {G : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ}
  {Fb : Link (Torus (F.side m)) → ℝ}

theorem measurable_JL (e : Link (Torus (F.side m))) :
    Measurable (fun B : Field (Torus (F.side (m + 1))) (Lie N) => F.JL m hm1 B e) := by
  unfold Flow.JL
  refine Finset.measurable_sum _ fun f _ => ?_
  exact (measurable_pi_apply f).const_smul
    (jmapT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) e f)

theorem RowGood.measurable_fderiv_rowFn (h : RowGood F m hm1 D G Fb) {e : Link (Torus (F.side m))}
    (he : ¬ inTreeT K.b e) (a : LieIdx N) (v : Field (Torus (F.side m)) (Lie N)) :
    Measurable (fun p : Field (Torus (F.side m)) (Lie N) × Field (Torus (F.side (m + 1))) (Lie N) =>
      fderiv ℝ (fun A' => rowFn F m hm1 G e a A' p.2) p.1 v) := by
  exact measurable_fderiv_apply (L := F.side m)
    (fun p : Field (Torus (F.side m)) (Lie N) × Field (Torus (F.side (m + 1))) (Lie N) =>
      rowFn F m hm1 G e a p.1 p.2) (h.measurable he a)
    (fun B => (h.contDiff he a B).differentiable (by simp)) v

theorem RowGood.measurable_hRow (h : RowGood F m hm1 D G Fb) {e : Link (Torus (F.side m))}
    (he : ¬ inTreeT K.b e) (a : LieIdx N) :
    Measurable (fun p : Field (Torus (F.side m)) (Lie N) × Field (Torus (F.side (m + 1))) (Lie N) =>
      hRow F m hm1 G e a p.1 p.2) := by
  unfold hRow
  refine ((h.measurable he a).mul ?_).sub ?_
  · refine (innerSL ℝ (lieBasis N a)).continuous.measurable.comp ?_
    exact ((measurable_pi_apply e).comp measurable_fst).sub ((measurable_JL (hm1 := hm1) e).comp measurable_snd)
  · exact Finset.measurable_sum _ fun e' _ =>
      measurable_const.mul (h.measurable_fderiv_rowFn he a _)

theorem RowGood.abs_fderiv_rowFn_le (h : RowGood F m hm1 D G Fb) {e e' : Link (Torus (F.side m))}
    (he : ¬ inTreeT K.b e) (he' : ¬ inTreeT K.b e') (a : LieIdx N)
    (A : Field (Torus (F.side m)) (Lie N)) (B : Field (Torus (F.side (m + 1))) (Lie N))
    (hA0 : ∀ e'', inTreeT K.b e'' → A e'' = 0)
    (hA : ∀ e'', ‖A e''‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7))
    (hB : ∀ f', ‖B f'‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7)) :
    |fderiv ℝ (fun A' => rowFn F m hm1 G e a A' B) A (atLink e' (lieBasis N a))| ≤ Fb e := by
  rw [← inner_coordGrad_eq _ _ _ (h.differentiable he a B A), ← Real.norm_eq_abs]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [OrthonormalBasis.norm_eq_one, mul_one]
  exact h.norm_coordGrad_le he a A B hA0 hA hB he'

theorem RowGood.abs_hRow_le (h : RowGood F m hm1 D G Fb) {e : Link (Torus (F.side m))}
    (he : ¬ inTreeT K.b e) (hlog : 0 < Real.log (F.βs m)) (a : LieIdx N) (J₀ Cg : ℝ)
    (hΓ : ∑ e' : FreeT K.b (F.side m), |F.GammaL m hm1 e e'.1| ≤ Cg)
    (A : Field (Torus (F.side m)) (Lie N)) (B : Field (Torus (F.side (m + 1))) (Lie N))
    (hA0 : ∀ e'', inTreeT K.b e'' → A e'' = 0)
    (hA : ∀ e'', ‖A e''‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7))
    (hB : ∀ f', ‖B f'‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7))
    (hJ : ‖F.JL m hm1 B e‖ ≤ J₀) :
    |hRow F m hm1 G e a A B| ≤
      Fb e * (2 * Real.log (F.βs m) ^ (2 * D + 7) + J₀) + Cg * Fb e := by
  have hF0 := h.fb_nonneg he hlog
  unfold hRow
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    refine mul_le_mul (h.norm_rowFn_le he a A B hA0 hA hB) ?_ (abs_nonneg _) hF0
    rw [← Real.norm_eq_abs]
    refine (norm_inner_basis_le a _).trans ?_
    exact (norm_sub_le _ _).trans (add_le_add (hA e) hJ)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ e' : FreeT K.b (F.side m), |F.GammaL m hm1 e e'.1 *
          fderiv ℝ (fun A' => rowFn F m hm1 G e a A' B) A (atLink e'.1 (lieBasis N a))|
        ≤ ∑ e' : FreeT K.b (F.side m), |F.GammaL m hm1 e e'.1| * Fb e := by
          refine Finset.sum_le_sum fun e' _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (h.abs_fderiv_rowFn_le he e'.2 a A B hA0 hA hB)
            (abs_nonneg _)
      _ = (∑ e' : FreeT K.b (F.side m), |F.GammaL m hm1 e e'.1|) * Fb e := by rw [Finset.sum_mul]
      _ ≤ Cg * Fb e := mul_le_mul_of_nonneg_right hΓ hF0

variable (S : EventSetting F m hm1 c₁ χ₀ D)

/-- A Borel function of `(A, B)`, bounded on the ball, is integrable against `χ P̃_V`. -/
theorem integrable_chi_g (hL : LogRadius N c₁) (hχ : CutoffSpec χ₀) (hβ : 3 ≤ F.βs m)
    (V : Field (Torus (F.side (m + 1))) (SU N))
    (μ : Measure (Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)))) [IsFiniteMeasure μ]
    (g : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
    (hg : Measurable (fun p : Field (Torus (F.side m)) (Lie N) ×
      Field (Torus (F.side (m + 1))) (Lie N) => g p.1 p.2)) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ A B, (∀ e, inTreeT K.b e → A e = 0) →
      (∀ e, ‖A e‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7)) →
      (∀ f', ‖B f'‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7)) → |g A B| ≤ M) :
    Integrable (fun p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) =>
      S.chi p.1 V • g (S.Afld p.1 V) (S.Bfld V)) μ :=
  integrable_chi_smul S hL hχ hβ V μ (fun A => g A (S.Bfld V))
    (hg.comp (measurable_id.prodMk measurable_const)) M hM0
    fun A hA0 hA => by
      rw [Real.norm_eq_abs]; exact hM A _ hA0 hA (norm_Bfld_le_r S hβ V)

theorem RowGood.exists_bound_hRow (h : RowGood F m hm1 D G Fb) {e : Link (Torus (F.side m))}
    (he : ¬ inTreeT K.b e) (hlog : 0 < Real.log (F.βs m)) (a : LieIdx N) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ A B, (∀ e, inTreeT K.b e → A e = 0) →
      (∀ e, ‖A e‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7)) →
      (∀ f', ‖B f'‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7)) → |hRow F m hm1 G e a A B| ≤ M := by
  have hr : 0 ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7) :=
    mul_nonneg zero_le_two (Real.rpow_nonneg hlog.le _)
  have hJ0 : 0 ≤ ∑ f, |jmapT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) e f| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hΓ0 : 0 ≤ ∑ e' : FreeT K.b (F.side m), |F.GammaL m hm1 e e'.1| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hF0 := h.fb_nonneg he hlog
  refine ⟨Fb e * (2 * Real.log (F.βs m) ^ (2 * D + 7) +
      (∑ f, |jmapT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) e f|) *
        (2 * Real.log (F.βs m) ^ (2 * D + 7))) +
      (∑ e' : FreeT K.b (F.side m), |F.GammaL m hm1 e e'.1|) * Fb e, by positivity, ?_⟩
  intro A B hA0 hA hB
  exact h.abs_hRow_le he hlog a _ _ le_rfl A B hA0 hA hB (norm_JL_le e _ B hB)

theorem RowGood.measurable_avg_hRow (hL : LogRadius N c₁) (hχ : CutoffSpec χ₀) (hβ : 3 ≤ F.βs m)
    (hA : CondLaw.PartA N ε K) (h : RowGood F m hm1 D G Fb) {e : Link (Torus (F.side m))}
    (he : ¬ inTreeT K.b e) (a : LieIdx N) :
    Measurable (fun V => S.avg (hRow F m hm1 G e a) V) := by
  have hlog : 0 < Real.log (F.βs m) := by linarith [Lib.Misc.one_lt_log hβ]
  obtain ⟨M, hM0, hM⟩ := h.exists_bound_hRow he hlog a
  exact measurable_avg S hL hχ hβ hA _ (h.measurable_hRow he a) M hM0 hM

end YMFlow.M1.PolyZero
