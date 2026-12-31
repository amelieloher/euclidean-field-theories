module

public import SigmaModel.Statements.Prob.Variance
public import SigmaModel.Proofs.Prob.Schur.CauchySchwarz

/-!
# ProbTwoBlockVariance, P2:L6127–6135
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

private lemma condExp_pairing {X : Type*} [m : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {a : MeasurableSpace X} (ha : a ≤ m)
    {f : X → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, f x * condExp a μ f x ∂μ) = ∫ x, condExp a μ f x ^ 2 ∂μ := by
  have hu : MemLp (condExp a μ f) 2 μ := hf.condExp (by norm_num)
  have hp := condExp_mul_of_stronglyMeasurable_left
    (m := a) stronglyMeasurable_condExp (hu.integrable_mul hf) (hf.integrable (by norm_num))
  calc
    _ = ∫ x, condExp a μ f x * f x ∂μ := by simp_rw [mul_comm]
    _ = ∫ x, condExp a μ (condExp a μ f * f) x ∂μ := (integral_condExp ha).symm
    _ = _ := by
      simpa only [Pi.mul_apply, pow_two] using integral_congr_ae hp

private lemma centered_condExp_variance {X : Type*} [m : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {a : MeasurableSpace X} (ha : a ≤ m)
    {f : X → ℝ} (hf : MemLp f 2 μ) :
    variance (condExp a μ f) μ =
      ∫ x, condExp a μ (fun y => f y - ∫ z, f z ∂μ) x ^ 2 ∂μ := by
  let c := ∫ z, f z ∂μ
  have hu : MemLp (condExp a μ f) 2 μ := hf.condExp (by norm_num)
  rw [variance_eq_integral hu.aemeasurable, integral_condExp ha]
  have h := condExp_sub (hf.integrable (by norm_num)) (integrable_const (μ := μ) c) a
  rw [condExp_const ha] at h
  exact integral_congr_ae (h.symm.fun_comp (fun r : ℝ => r ^ 2))

private lemma projected_square_sum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f u v : X → ℝ} (hf : MemLp f 2 μ) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (hfu : (∫ x, f x * u x ∂μ) = ∫ x, u x ^ 2 ∂μ)
    (hfv : (∫ x, f x * v x ∂μ) = ∫ x, v x ^ 2 ∂μ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hcor : |∫ x, u x * v x ∂μ| ≤
      ε * Real.sqrt (∫ x, u x ^ 2 ∂μ) * Real.sqrt (∫ x, v x ^ 2 ∂μ)) :
    (∫ x, u x ^ 2 ∂μ) + (∫ x, v x ^ 2 ∂μ) ≤ (1 + ε) * ∫ x, f x ^ 2 ∂μ := by
  let U := ∫ x, u x ^ 2 ∂μ
  let V := ∫ x, v x ^ 2 ∂μ
  let F := ∫ x, f x ^ 2 ∂μ
  let T := ∫ x, (u x + v x) ^ 2 ∂μ
  have hU : 0 ≤ U := integral_nonneg fun _ => sq_nonneg _
  have hV : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have hF : 0 ≤ F := integral_nonneg fun _ => sq_nonneg _
  have hT : 0 ≤ T := integral_nonneg fun _ => sq_nonneg _
  have hcross : 2 * (∫ x, u x * v x ∂μ) ≤ ε * (U + V) := by
    have h := sq_nonneg (Real.sqrt U - Real.sqrt V)
    have h' : 2 * (Real.sqrt U * Real.sqrt V) ≤ U + V := by
      nlinarith [Real.sq_sqrt hU, Real.sq_sqrt hV]
    have hb := mul_le_mul_of_nonneg_left h' hε
    have hc := (le_abs_self _).trans hcor
    dsimp [U, V] at hb
    nlinarith
  have hsum : T ≤ (1 + ε) * (U + V) := by
    have h := hv.integrable_sq
    have h' : Integrable (fun x => u x * v x) μ := hu.integrable_mul hv
    dsimp [T]
    calc
      _ = ∫ x, (u x ^ 2 + v x ^ 2) + 2 * (u x * v x) ∂μ := by
        apply integral_congr_ae
        exact .of_forall fun _ => by ring
      _ = U + V + 2 * (∫ x, u x * v x ∂μ) := by
        have hi : Integrable (fun x => u x ^ 2 + v x ^ 2) μ := hu.integrable_sq.add h
        rw [integral_add hi (h'.const_mul 2), integral_add hu.integrable_sq h,
          integral_const_mul]
      _ ≤ _ := by linarith
  have hpair : (∫ x, f x * (u x + v x) ∂μ) = U + V := by
    simp_rw [mul_add]
    have hiu : Integrable (fun x => f x * u x) μ := hf.integrable_mul hu
    have hiv : Integrable (fun x => f x * v x) μ := hf.integrable_mul hv
    rw [integral_add hiu hiv, hfu, hfv]
  have hcs := ProbSchur.abs_integral_mul_le_sqrt hf (hu.add hv)
  change |∫ x, f x * (u x + v x) ∂μ| ≤ Real.sqrt F * Real.sqrt T at hcs
  rw [hpair, abs_of_nonneg (add_nonneg hU hV)] at hcs
  have hsq := mul_self_le_mul_self (add_nonneg hU hV) hcs
  have hsq' : (U + V) * (U + V) ≤ F * T := by
    simpa only [← pow_two, mul_pow, Real.sq_sqrt hF, Real.sq_sqrt hT] using hsq
  by_cases hz : U + V = 0
  · change U + V ≤ (1 + ε) * F
    rw [hz]
    positivity
  · have hh := hsq'.trans (mul_le_mul_of_nonneg_left hsum hF)
    rw [← mul_assoc, mul_comm F (1 + ε)] at hh
    exact le_of_mul_le_mul_right hh (lt_of_le_of_ne (add_nonneg hU hV) (Ne.symm hz))

private theorem twoBlockVariance : ProbTwoBlockVariance.Stmt := by
  intro X m μ _ a b ε ha hb hε hcor f hf
  let _ : MeasurableSpace X := m
  let c := ∫ x, f x ∂μ
  let g : X → ℝ := fun x => f x - c
  have hg : MemLp g 2 μ := hf.sub (memLp_const c)
  have hg₀ : (∫ x, g x ∂μ) = 0 := by
    rw [show g = fun x => f x - c from rfl,
      integral_sub (hf.integrable (by norm_num)) (integrable_const c)]
    simp [c]
  let u := condExp a μ g
  let v := condExp b μ g
  have hu : MemLp u 2 μ := hg.condExp (by norm_num)
  have hv : MemLp v 2 μ := hg.condExp (by norm_num)
  have hu₀ : (∫ x, u x ∂μ) = 0 := (integral_condExp ha).trans hg₀
  have hv₀ : (∫ x, v x ∂μ) = 0 := (integral_condExp hb).trans hg₀
  have hc := hcor u v stronglyMeasurable_condExp stronglyMeasurable_condExp
    hu hv hu₀ hv₀
  have hsum := projected_square_sum hg hu hv
    (condExp_pairing ha hg) (condExp_pairing hb hg) hε hc
  have hA := centered_condExp_variance ha hf
  have hB := centered_condExp_variance hb hf
  change variance (condExp a μ f) μ = ∫ x, u x ^ 2 ∂μ at hA
  change variance (condExp b μ f) μ = ∫ x, v x ^ 2 ∂μ at hB
  rw [← hA, ← hB, ← variance_eq_integral hf.aemeasurable] at hsum
  have hTa := integral_condVar_add_variance_condExp ha hf
  have hTb := integral_condVar_add_variance_condExp hb hf
  rw [integral_add integrable_condVar integrable_condVar]
  linarith

theorem ProbTwoBlockVariance.proof : ProbTwoBlockVariance.Stmt := twoBlockVariance

end SigmaModel
