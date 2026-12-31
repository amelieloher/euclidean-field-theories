module

public import SigmaModel.Statements.Prob.Kernels
public import SigmaModel.Proofs.Prob.Kernels.ExponentialComparison

/-! Proof of ProbDensityRatioOscillation, P2:L5780–5785. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

theorem ProbDensityRatioOscillation.proof : ProbDensityRatioOscillation.Stmt := by
  intro X _ μ _ W V M ε _ _ hW hV hb hosc Z Z' p q
  have hint : ∀ (F : X → ℝ), Measurable F → (∀ x, |F x| ≤ M) →
      Integrable (fun x => Real.exp (-F x)) μ := by
    intro F hF hbound
    refine Integrable.of_bound hF.neg.exp.aestronglyMeasurable (Real.exp M)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hbound x)).1])
  have iW := hint W hW (fun x => (hb x).1)
  have iV := hint V hV (fun x => (hb x).2)
  have hZ : 0 < Z := integral_exp_pos iW
  have hZ' : 0 < Z' := integral_exp_pos iV
  have hp (x : X) : 0 < p x := div_pos (Real.exp_pos _) hZ
  have hq (x : X) : 0 < q x := div_pos (Real.exp_pos _) hZ'
  have hpq (x : X) : p x ≤ Real.exp ε * q x :=
    ProbKernels.normalized_exp_le μ W V iW iV ε x
      (fun y => (abs_le.mp (hosc y x)).2)
  have hqp (x : X) : q x ≤ Real.exp ε * p x :=
    ProbKernels.normalized_exp_le μ V W iV iW ε x
      (fun y => by linarith [(abs_le.mp (hosc x y)).2])
  refine ⟨hZ, hZ', fun x => ?_, ?_⟩
  · have h₁ := (Real.log_le_iff_le_exp (div_pos (hp x) (hq x))).2
        ((div_le_iff₀ (hq x)).2 (hpq x))
    have h₂ := (Real.log_le_iff_le_exp (div_pos (hq x) (hp x))).2
        ((div_le_iff₀ (hp x)).2 (hqp x))
    rw [Real.log_div (hp x).ne' (hq x).ne'] at h₁ ⊢
    rw [Real.log_div (hq x).ne' (hp x).ne'] at h₂
    exact abs_le.mpr ⟨by linarith, h₁⟩
  · have hqm : Measurable (fun x => ENNReal.ofReal (q x)) := by
      dsimp [q]
      fun_prop
    rw [← withDensity_smul _ hqm]
    refine withDensity_mono (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← ENNReal.ofReal_mul (Real.exp_pos ε).le]
    exact ENNReal.ofReal_le_ofReal (hpq x)

end SigmaModel
