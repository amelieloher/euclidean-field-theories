module

public import YMFlow.M1.Proofs.Hessian.Hess
public import YMFlow.M1.Statements.Step
public import YMFlow.Lib.Haar.PJ2

/-!
# Hessian, helper: the integrand of the slice is an `Eng`

The weight `w`, its integrability, and the identification of `exp(-h)` with `κ Λ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix.Norms.Frobenius ENNReal

namespace YMFlow.M1.Hessian

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)}
  {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}

instance (F : Flow K) (m : ℕ) : IsProbabilityMeasure (Lib.Haar.muM F m) := by
  haveI := isProbabilityMeasure_haarField N (F.side m)
  unfold Lib.Haar.muM
  infer_instance

theorem measurable_wt (S : EventSetting F m hm1 c₁ χ₀ D) (V : Field (Torus (F.side (m + 1))) (SU N)) :
    Measurable (wt S V) := by
  unfold wt
  refine Real.measurable_exp.comp (Measurable.sub ?_ ?_)
  · exact ((F.adm m hm1.prev).continuous.measurable.comp measurable_fst).neg
  · exact (((continuous_cc S V).measurable.comp (measurable_Qp F hm1)).const_mul _)

theorem wt_pos (S : EventSetting F m hm1 c₁ χ₀ D) (V : Field (Torus (F.side (m + 1))) (SU N)) (p) :
    0 < wt S V p := Real.exp_pos _

theorem wt_bdd (S : EventSetting F m hm1 c₁ χ₀ D) (V : Field (Torus (F.side (m + 1))) (SU N)) :
    ∃ C, ∀ p, wt S V p ≤ C := by
  obtain ⟨a, ha⟩ := (isCompact_range (F.adm m hm1.prev).continuous).bddBelow
  refine ⟨Real.exp (-a + |F.βs m| * (2 * Fintype.card (Link (Torus (F.side (m + 1)))))), fun p => ?_⟩
  unfold wt
  refine Real.exp_le_exp.2 ?_
  have h1 : a ≤ F.energyAt m hm1.prev p.1 := ha ⟨p.1, rfl⟩
  have h2 := abs_cc_le S V (Qp F hm1 p)
  have h3 : F.βs m * cc S V (Qp F hm1 p) ≥ -(|F.βs m| * (2 * Fintype.card (Link (Torus (F.side (m + 1)))))) := by
    have := abs_mul (F.βs m) (cc S V (Qp F hm1 p))
    have h4 : |F.βs m * cc S V (Qp F hm1 p)| ≤ |F.βs m| * (2 * Fintype.card (Link (Torus (F.side (m + 1))))) := by
      rw [this]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    linarith [neg_abs_le (F.βs m * cc S V (Qp F hm1 p))]
  linarith

theorem integrable_wt (S : EventSetting F m hm1 c₁ χ₀ D) (V : Field (Torus (F.side (m + 1))) (SU N)) :
    Integrable (wt S V) (Lib.Haar.muM F m) := by
  obtain ⟨C, hC⟩ := wt_bdd S V
  refine Integrable.of_bound (measurable_wt S V).aestronglyMeasurable C (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (wt_pos S V p)]
  exact hC p

section Slice

variable (S : EventSetting F m hm1 c₁ χ₀ D) (V : Field (Torus (F.side (m + 1))) (SU N))
  (e : Fin 2 → Link (Torus (F.side (m + 1)))) (X : Fin 2 → Lie N)

theorem eng_slice (hE : YMFlow.Facts.Calc.ExpBoundsStmt N) (hα : 0 < F.βs m)
    (hX : ∀ i, ‖X i‖ ≤ 1) :
    Eng (Lib.Haar.muM F m) (wt S V) (F.βs m) (Rt S V e X) (Mb N S.s) :=
  eng_of (tBounds_of hE (s_pos S hα)) (s_pos S hα).le (Qp F hm1) (measurable_Qp F hm1) (S.Bfld V) e X hX
    (fun p => (wt_pos S V p).le) (measurable_wt S V) (integrable_wt S V) hα.le

theorem Lam_pos (hE : YMFlow.Facts.Calc.ExpBoundsStmt N) (hα : 0 < F.βs m)
    (hX : ∀ i, ‖X i‖ ≤ 1) (t : Fin 2 → ℝ) :
    0 < Eng.Lam (Lib.Haar.muM F m) (wt S V) (F.βs m) (Rt S V e X) t := by
  have h := eng_slice S V e X hE hα hX
  unfold Eng.Lam
  refine (integral_pos_iff_support_of_nonneg (fun p => h.psi_nonneg t p) (h.psi_int t)).2 ?_
  have : Function.support (psi (wt S V) (F.βs m) (Rt S V e X) t) = Set.univ := by
    ext p
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (mul_pos (wt_pos S V p) (Real.exp_pos _)).ne'
  rw [this]
  simp

end Slice

end YMFlow.M1.Hessian
