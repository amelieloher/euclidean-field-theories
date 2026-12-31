module

public import SigmaModel.Proofs.Step.WindowTail.Coefficients
import SigmaModel.Proofs.Tools.GramNorm.Evaluation
import SigmaModel.Proofs.Step.LowExpansion.EvalAlgebra

/-!
# Evaluation on a retained leg window, L2231–L2240

Zero extension of the retained vectors realizes restriction of the
formal series. Its error is controlled by the weighted coefficient
norm, uniformly for bounded vectors.
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical LowExpansionAux FormalBoundsEstimates StepEvaluation

variable {X Y : Type} {n : ℕ}

private theorem letterEval_cut {φ : Leg X Y → Amb n} (J : Finset (Leg X Y))
    (s : Sym2 (Leg X Y)) :
    letterEval (fun a => if a ∈ J then φ a else 0) s =
      if ∀ a ∈ s, a ∈ J then letterEval φ s else 0 := by
  induction s using Sym2.ind with
  | _ a b =>
    by_cases ha : a ∈ J <;> by_cases hb : b ∈ J <;>
      simp [letterEval,ha,hb]

/-- A formal Gram series evaluated on the zero extension of a window
equals its retained series evaluated on the original field. -/
theorem window_eval (F : Gram X Y) (J : Finset (Leg X Y)) (φ : Leg X Y → Amb n) :
    (F.inWindow J).eval φ = F.eval (fun a => if a ∈ J then φ a else 0) := by
  unfold Gram.eval
  apply tsum_congr
  intro m
  change (if ∀ s ∈ m.support, ∀ a ∈ s, a ∈ J then MvPowerSeries.coeff m F else 0) *
    m.prod (fun s k => letterEval φ s ^ k) =
    MvPowerSeries.coeff m F *
      m.prod (fun s k => letterEval (fun a => if a ∈ J then φ a else 0) s ^ k)
  by_cases h : ∀ s ∈ m.support, ∀ a ∈ s, a ∈ J
  · rw [ite_eq_left h]
    congr 1
    unfold Finsupp.prod
    apply Finset.prod_congr rfl
    intro s hs
    change letterEval φ s ^ m s = letterEval (fun a => if a ∈ J then φ a else 0) s ^ m s
    rw [letterEval_cut (φ := φ) J, ite_eq_left (h s hs)]
  · rw [ite_eq_right h, zero_mul]
    symm
    apply mul_eq_zero_of_right
    push Not at h
    obtain ⟨s,hs,a,ha,hJ⟩ := h
    unfold Finsupp.prod
    apply Finset.prod_eq_zero hs
    change letterEval (fun a => if a ∈ J then φ a else 0) s ^ m s = 0
    rw [letterEval_cut (φ := φ) J, ite_eq_right (fun h => hJ (h a ha)), zero_pow]
    exact Finsupp.mem_support_iff.mp hs

/-- Two fields agreeing on the window give identical retained evaluations. -/
theorem window_eval_congr (F : Gram X Y) (J : Finset (Leg X Y))
    (φ ψ : Leg X Y → Amb n) (h : ∀ a ∈ J, φ a = ψ a) :
    (F.inWindow J).eval φ = (F.inWindow J).eval ψ := by
  rw [window_eval, window_eval]
  congr 1
  funext a
  by_cases ha : a ∈ J <;> simp [ha,h]

variable [AddCommGroup X] [AddCommGroup Y]

/-- The omitted-leg error in a bounded-degree series is exponentially small
in the window radius, with explicit polynomial dependence on vector norms. -/
theorem window_eval_error (I : FormalInput X Y) (y : Y) {q R N M : ℝ} {D : ℕ}
    (hq : 0 ≤ q) (hM : 1 ≤ M) {F : Gram X Y}
    (hF : F.NormLe (anchorWeight I.grid I.fine I.coarse q y) N)
    (hD : LetterDegree D F) (J : Finset (Leg X Y))
    (hJ : ∀ a ∉ J, R ≤ legDistance I y a)
    (φ : Leg X Y → Amb n) (hφ : ∀ a, ‖φ a‖ ≤ M) :
    |F.eval φ - (F.inWindow J).eval φ| ≤ Real.exp (-(q/2)*R) * N * M^(2*D) := by
  have hE := WindowTail.window_error_norm I y hq hF J hJ
  have hdeg : LetterDegree D (F.inWindow J) := by
    intro m hm
    change (if ∀ s ∈ m.support, ∀ a ∈ s, a ∈ J then MvPowerSeries.coeff m F else 0) = 0
    simp [hD m hm]
  have hdiff : LetterDegree D (F - F.inWindow J) := hD.sub hdeg
  have hbound (r : ℝ) (hr : 0 ≤ r) (a : Leg X Y) :
      ‖φ a‖ ≤ M * anchorWeight I.grid I.fine I.coarse r y a :=
    (hφ a).trans (le_mul_of_one_le_right (by linarith)
      (FormalBoundsEstimates.anchorWeight_one_le I.grid I.fine I.coarse hr y a))
  have hval := Tools.normLe_eval_of_degree hE hM φ (hbound (q/2) (by positivity))
    (fun m hm => le_of_not_gt (fun hl => hm (hdiff m hl)))
  have hWval := Tools.normLe_eval_of_degree (WindowTail.norm_inWindow hF J) hM φ
    (hbound q hq) (fun m hm => le_of_not_gt (fun hl => hm (hdeg m hl)))
  have he := (hasEval_add hval.1 hWval.1).2
  rw [sub_add_cancel] at he
  rw [show F.eval φ - (F.inWindow J).eval φ = (F - F.inWindow J).eval φ by linarith]
  exact hval.2

/-- A retained term is bounded by the original weighted coefficient sum
times the common field-size budget. -/
theorem window_value_bound (I : FormalInput X Y) (y : Y) {q N M : ℝ} {D : ℕ}
    (hq : 0 ≤ q) (hM : 1 ≤ M) {F : Gram X Y}
    (hF : F.NormLe (anchorWeight I.grid I.fine I.coarse q y) N)
    (hD : LetterDegree D F) (J : Finset (Leg X Y))
    (φ : Leg X Y → Amb n) (hφ : ∀ a, ‖φ a‖ ≤ M) :
    |(F.inWindow J).eval φ| ≤ N*M^(2*D) := by
  have hdeg : LetterDegree D (F.inWindow J) := by
    intro m hm
    change (if ∀ s ∈ m.support, ∀ a ∈ s, a ∈ J then MvPowerSeries.coeff m F else 0) = 0
    simp [hD m hm]
  have hbound (a : Leg X Y) :
      ‖φ a‖ ≤ M * anchorWeight I.grid I.fine I.coarse q y a :=
    (hφ a).trans (le_mul_of_one_le_right (by linarith)
      (anchorWeight_one_le I.grid I.fine I.coarse hq y a))
  exact (Tools.normLe_eval_of_degree (WindowTail.norm_inWindow hF J) hM φ hbound
    (fun m hm => le_of_not_gt (fun hl => hm (hdeg m hl)))).2

omit [AddCommGroup X] [AddCommGroup Y] in
/-- A coefficient-norm difference controls the evaluated difference. -/
theorem eval_difference_bound {F G : Gram X Y} {ω η : Leg X Y → ℝ} {B E : ℝ}
    (hF : F.NormLe ω B) (hΔ : (F-G).NormLe η E) (φ : Leg X Y → Amb n)
    (hω : ∀ a, ‖φ a‖ ≤ ω a) (hη : ∀ a, ‖φ a‖ ≤ η a) :
    |F.eval φ - G.eval φ| ≤ E := by
  have hF' := Tools.normLe_eval hF φ hω
  have hΔ' := Tools.normLe_eval hΔ φ hη
  have hneg := hasEval_smul (-1 : ℝ) hΔ'.1
  have hadd := hasEval_add hF'.1 hneg.1
  have hEq : F + (-1 : ℝ) • (F-G) = G := by simp
  rw [hEq,hneg.2] at hadd
  rw [show F.eval φ - G.eval φ = (F-G).eval φ by linarith [hadd.2]]
  exact (Tools.abs_gramEval_le hΔ'.1).trans hΔ'.2

end SigmaModel.DriftTorusMatch
