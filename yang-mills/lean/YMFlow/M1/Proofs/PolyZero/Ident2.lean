module

public import YMFlow.M1.Proofs.PolyZero.Ident1
public import YMFlow.M1.Proofs.PolyZero.Row
import YMFlow.Lib.Misc.XU3

/-!
# PolyZero, helper: the row terms `⟨X_a, lhs(f^{ea})⟩ = ⟨hRow⟩`

For a function `f^{ea}` with the properties of Statement 6.13, the vector `lhs` of Statement 6.10 has
the components `⟨X_a, lhs S f^{ea} e V⟩ = ⟨h^{ea}⟩(V)`, with `h^{ea}` the real function `hRow`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.PolyZero

open MeasureTheory YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)}
  {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

theorem norm_JL_le (e : Link (Torus (F.side m))) (r : ℝ) (B : Field (Torus (F.side (m + 1))) (Lie N))
    (hB : ∀ f, ‖B f‖ ≤ r) :
    ‖F.JL m hm1 B e‖ ≤ (∑ f, |jmapT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) e f|) * r := by
  unfold Flow.JL
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun f _ => ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hB f) (abs_nonneg _)

variable {G : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ}
  {Fb : Link (Torus (F.side m)) → ℝ}

/-- The Lie-valued function of `A` whose `χ`-weighted integral is the first term of `lhs`. -/
theorem integrable_u1 (hL : LogRadius N c₁) (hχ : CutoffSpec χ₀) (hβ : 3 ≤ F.βs m)
    (h : RowGood F m hm1 D G Fb) {e : Link (Torus (F.side m))} (he : ¬ inTreeT K.b e) (a : LieIdx N)
    (V : Field (Torus (F.side (m + 1))) (SU N))
    (μ : Measure (Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)))) [IsFiniteMeasure μ] :
    Integrable (fun p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) =>
      S.chi p.1 V • (rowFn F m hm1 G e a (S.Afld p.1 V) (S.Bfld V) •
        (S.Afld p.1 V e - F.JL m hm1 (S.Bfld V) e))) μ := by
  have hlog : 0 < Real.log (F.βs m) := by linarith [Lib.Misc.one_lt_log hβ]
  have hcont : Continuous (fun A => rowFn F m hm1 G e a A (S.Bfld V)) :=
    (h.contDiff he a _).continuous
  refine integrable_chi_smul S hL hχ hβ V μ
    (fun A => rowFn F m hm1 G e a A (S.Bfld V) • (A e - F.JL m hm1 (S.Bfld V) e))
    (hcont.measurable.smul ((measurable_pi_apply e).sub_const _))
    (Fb e * (2 * Real.log (F.βs m) ^ (2 * D + 7) +
      (∑ f, |jmapT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) e f|) *
        (2 * Real.log (F.βs m) ^ (2 * D + 7)))) ?_ ?_
  · have := h.fb_nonneg he hlog
    have h2 : 0 ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7) :=
      mul_nonneg zero_le_two (Real.rpow_nonneg hlog.le _)
    have : 0 ≤ ∑ f, |jmapT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) e f| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    positivity
  · intro A hA0 hA
    rw [norm_smul]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (h.fb_nonneg he hlog)
    · have := h.norm_rowFn_le he a A (S.Bfld V) hA0 hA (norm_Bfld_le_r S hβ V)
      rwa [Real.norm_eq_abs]
    · refine (norm_sub_le _ _).trans (add_le_add (hA e) ?_)
      exact norm_JL_le e _ _ (norm_Bfld_le_r S hβ V)

theorem integrable_u2 (hL : LogRadius N c₁) (hχ : CutoffSpec χ₀) (hβ : 3 ≤ F.βs m)
    (h : RowGood F m hm1 D G Fb) {e e' : Link (Torus (F.side m))} (he : ¬ inTreeT K.b e)
    (he' : ¬ inTreeT K.b e') (a : LieIdx N) (V : Field (Torus (F.side (m + 1))) (SU N))
    (μ : Measure (Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)))) [IsFiniteMeasure μ] :
    Integrable (fun p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) =>
      S.chi p.1 V • coordGrad (fun A' => rowFn F m hm1 G e a A' (S.Bfld V)) (S.Afld p.1 V) e') μ := by
  have hlog : 0 < Real.log (F.βs m) := by linarith [Lib.Misc.one_lt_log hβ]
  have hc1 : ContDiff ℝ 1 (fun A' => rowFn F m hm1 G e a A' (S.Bfld V)) :=
    (h.contDiff he a _).of_le (by norm_cast : (1 : WithTop ℕ∞) ≤ _)
  refine integrable_chi_smul S hL hχ hβ V μ
    (fun A => coordGrad (fun A' => rowFn F m hm1 G e a A' (S.Bfld V)) A e')
    (continuous_coordGrad _ hc1 e').measurable (Fb e) (h.fb_nonneg he hlog) ?_
  intro A hA0 hA
  exact h.norm_coordGrad_le he a A (S.Bfld V) hA0 hA (norm_Bfld_le_r S hβ V) he'

/-- `⟨X_a, lhs S f^{ea} e V⟩ = ⟨h^{ea}⟩(V)`. -/
theorem inner_lhs (hL : LogRadius N c₁) (hχ : CutoffSpec χ₀) (hβ : 3 ≤ F.βs m)
    (h : RowGood F m hm1 D G Fb) {e : Link (Torus (F.side m))} (he : ¬ inTreeT K.b e) (a : LieIdx N)
    (V : Field (Torus (F.side (m + 1))) (SU N)) (hP : IsProbabilityMeasure (F.condLaw m hm1 V)) :
    inner ℝ (lieBasis N a) (_root_.YMFlow.Byparts.lhs S (rowFn F m hm1 G e a) e V) =
      S.avg (hRow F m hm1 G e a) V := by
  unfold _root_.YMFlow.Byparts.lhs EventSetting.avg
  beta_reduce
  set μ := F.condLaw m hm1 V
  haveI : IsFiniteMeasure μ := inferInstance
  have hi1 := integrable_u1 S hL hχ hβ h he a V μ
  have hi2 : ∀ e' : FreeT K.b (F.side m), Integrable (fun p : Field (Torus (F.side m)) (SU N) ×
      Ω (F.side (m + 1)) => S.chi p.1 V • coordGrad (fun A' => rowFn F m hm1 G e a A' (S.Bfld V))
        (S.Afld p.1 V) e'.1) μ := fun e' => integrable_u2 S hL hχ hβ h he e'.2 a V μ
  set X := lieBasis N a
  have pt1 : ∀ p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)),
      inner ℝ X (S.chi p.1 V • (rowFn F m hm1 G e a (S.Afld p.1 V) (S.Bfld V) •
        (S.Afld p.1 V e - F.JL m hm1 (S.Bfld V) e))) =
      S.chi p.1 V * (rowFn F m hm1 G e a (S.Afld p.1 V) (S.Bfld V) *
        inner ℝ X (S.Afld p.1 V e - F.JL m hm1 (S.Bfld V) e)) := by
    intro p; simp only [inner_smul_right]
  have pt2 : ∀ (e' : FreeT K.b (F.side m)) (p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1))),
      inner ℝ X (S.chi p.1 V • coordGrad (fun A' => rowFn F m hm1 G e a A' (S.Bfld V))
        (S.Afld p.1 V) e'.1) =
      S.chi p.1 V * fderiv ℝ (fun A' => rowFn F m hm1 G e a A' (S.Bfld V)) (S.Afld p.1 V)
        (atLink e'.1 X) := by
    intro e' p
    rw [inner_smul_right, real_inner_comm, inner_coordGrad_eq _ _ _ (h.differentiable he a _ _)]
  have hr1 := (innerSL ℝ X).integrable_comp hi1
  have hr2 := fun e' => (innerSL ℝ X).integrable_comp (hi2 e')
  simp only [innerSL_apply_apply, pt1, pt2] at hr1 hr2
  rw [inner_sub_right, ← integral_inner hi1, inner_sum]
  simp only [inner_smul_right]
  simp_rw [← integral_inner (hi2 _)]
  simp only [pt2]
  have hrhs : ∀ p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)),
      S.chi p.1 V • hRow F m hm1 G e a (S.Afld p.1 V) (S.Bfld V) =
      S.chi p.1 V * (rowFn F m hm1 G e a (S.Afld p.1 V) (S.Bfld V) *
        inner ℝ X (S.Afld p.1 V e - F.JL m hm1 (S.Bfld V) e)) -
      ∑ e' : FreeT K.b (F.side m), F.GammaL m hm1 e e'.1 * (S.chi p.1 V *
        fderiv ℝ (fun A' => rowFn F m hm1 G e a A' (S.Bfld V)) (S.Afld p.1 V) (atLink e'.1 X)) := by
    intro p
    unfold hRow
    simp only [smul_eq_mul, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hrhs]
  rw [integral_sub hr1 (integrable_finsetSum _ fun e' _ => (hr2 e').const_mul _),
    integral_finsetSum _ fun e' _ => (hr2 e').const_mul _]
  simp_rw [integral_const_mul]

end YMFlow.M1.PolyZero
