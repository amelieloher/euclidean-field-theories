module

public import SigmaModel.Statements.Prob.Variance
public import Mathlib.Analysis.Complex.Exponential

/-!
# ProbVarianceExp, P2:L5516–5521
-/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel

private lemma exp_remainder {B z : ℝ} (hB : 0 ≤ B) (hz : |z| ≤ B) :
    Real.exp z ≤ 1 + z + (Real.exp B + B + 1) * z ^ 2 := by
  have hK : 1 ≤ Real.exp B + B + 1 := by linarith [Real.exp_pos B]
  by_cases h : |z| ≤ 1
  · have hr := (le_abs_self (Real.exp z - 1 - z)).trans
      (Real.abs_exp_sub_one_sub_id_le h)
    nlinarith [mul_nonneg (sub_nonneg.mpr hK) (sq_nonneg z)]
  · have hsq : 1 ≤ z ^ 2 := by
      have hh : 1 < |z| := lt_of_not_ge h
      nlinarith [sq_abs z]
    have he := Real.exp_le_exp.mpr ((le_abs_self z).trans hz)
    nlinarith [mul_nonneg (show 0 ≤ Real.exp B + B + 1 by linarith)
      (sub_nonneg.mpr hsq), (abs_le.mp hz).1]

private theorem varianceExp : ProbVarianceExp.Stmt := by
  intro p M hp hM
  let B := 2 * p * M
  let K := Real.exp B + B + 1
  have hB : 0 ≤ B := by positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨p * K, mul_nonneg hp.le hK, ?_⟩
  intro X _ μ _ F hF hb
  let m := ∫ x, F x ∂μ
  have hF₂ : MemLp F 2 μ :=
    MemLp.of_bound hF.aestronglyMeasurable M (.of_forall fun x => by simpa using hb x)
  have hFi := hF₂.integrable (by norm_num)
  have hm : |m| ≤ M := by
    calc
      _ ≤ ∫ x, |F x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ : X, M ∂μ := integral_mono hFi.abs (integrable_const M) hb
      _ = M := by simp
  let G : X → ℝ := fun x => F x - m
  have hG : Measurable G := hF.sub measurable_const
  have hG₂ : MemLp G 2 μ := hF₂.sub (memLp_const m)
  have hGint : (∫ x, G x ∂μ) = 0 := by
    rw [show G = fun x => F x - m from rfl, integral_sub hFi (integrable_const m)]
    simp [m]
  have hGvar : (∫ x, G x ^ 2 ∂μ) = variance F μ :=
    (variance_eq_integral hF.aemeasurable).symm
  have hGb (x : X) : |p * G x| ≤ B := by
    rw [abs_mul, abs_of_pos hp]
    have hg : |G x| ≤ 2 * M := by
      have h₁ := abs_le.mp (hb x)
      have h₂ := abs_le.mp hm
      apply abs_le.mpr
      dsimp [G]
      constructor <;> linarith
    have h := mul_le_mul_of_nonneg_left hg hp.le
    dsimp [B]
    nlinarith
  let E : X → ℝ := fun x => Real.exp (p * G x)
  have hE : Measurable E := Real.continuous_exp.measurable.comp (measurable_const.mul hG)
  have hEi : Integrable E μ := Integrable.of_bound hE.aestronglyMeasurable (Real.exp B)
    (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hGb x)))
  have hEpos : 0 < ∫ x, E x ∂μ := by
    have h := integral_mono (integrable_const (Real.exp (-B))) hEi
      (fun x => Real.exp_le_exp.mpr (abs_le.mp (hGb x)).1)
    rw [integral_const] at h
    simp at h
    exact (Real.exp_pos (-B)).trans_le h
  have hEbound : (∫ x, E x ∂μ) ≤ 1 + K * p ^ 2 * variance F μ := by
    have hi₁ : Integrable (fun x => 1 + p * G x) μ :=
      (integrable_const _).add ((hG₂.integrable (by norm_num)).const_mul p)
    have hi₂ := hG₂.integrable_sq.const_mul (K * p ^ 2)
    calc
      _ ≤ ∫ x, (1 + p * G x) + (K * p ^ 2) * G x ^ 2 ∂μ :=
        integral_mono hEi (hi₁.add hi₂) fun x => by
          have h := exp_remainder hB (hGb x)
          dsimp [E, K] at *
          convert h using 1
          ring
      _ = _ := by
        rw [integral_add hi₁ hi₂, integral_add (integrable_const _)
          ((hG₂.integrable (by norm_num)).const_mul p), integral_const_mul,
          integral_const_mul, hGint, hGvar]
        simp
  have hfactor : (∫ x, Real.exp (p * F x) ∂μ) = Real.exp (p * m) * ∫ x, E x ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun x => by
      dsimp [E, G]
      rw [← Real.exp_add]
      congr 1
      ring
  rw [hfactor, Real.log_mul (Real.exp_ne_zero _) hEpos.ne', Real.log_exp, mul_add,
    ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
  have hlog := (Real.log_le_sub_one_of_pos hEpos).trans
    (show (∫ x, E x ∂μ) - 1 ≤ K * p ^ 2 * variance F μ by linarith)
  calc
    _ ≤ m + p⁻¹ * (K * p ^ 2 * variance F μ) :=
      add_le_add (le_refl m) (mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hp.le))
    _ = _ := by
      dsimp [m]
      field_simp

theorem ProbVarianceExp.proof : ProbVarianceExp.Stmt := varianceExp

end SigmaModel
