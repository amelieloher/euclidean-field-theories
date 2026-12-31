module

public import SigmaModel.Statements.Tilt.Upper
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Magnetic tests of the microscopic averages, for `TiltMicroscopicUpper`

P2:L5225–5229, L5260–5280. A test with one vector coefficient at every offset is a linear
functional of the spins; for complex coefficients it is the `complexTest` of the profile.
Hölder's inequality over the offsets reduces its exponential moment to those of the single
offsets.
-/

public section

open Finset MeasureTheory
open scoped RealInnerProductSpace

namespace SigmaModel.TiltMicroscopicUpper

/-- The scalar product in coordinates. -/
private theorem inner_coord {n : ℕ} (v w : Amb n) : ⟪v, w⟫ = ∑ i, v i * w i := by
  rw [PiLp.inner_apply]
  exact sum_congr rfl fun i _ => by simp [mul_comm]

/-- The test of the profile with coefficients `α a * e i + z * w a i`. -/
theorem complexTest_eq {Ω : Type*} {R R' n : ℕ} (L j : ℕ) (A : Finset (Site 0 0))
    (X : Ω → Site R' R' → Amb n) (v w : A → Amb n) (z : ℂ) (x : Site R R) (ω : Ω) :
    Tilt.complexTest L j A X (fun k => ((v k.1 k.2 : ℝ) : ℂ) + z * (w k.1 k.2 : ℂ)) x ω =
      ((∑ a : A, ⟪v a, X ω (Tilt.placed L j x a.1)⟫ : ℝ) : ℂ) +
        z * ((∑ a : A, ⟪w a, X ω (Tilt.placed L j x a.1)⟫ : ℝ) : ℂ) := by
  unfold Tilt.complexTest Tilt.profile
  rw [Fintype.sum_prod_type, Complex.ofReal_sum, Complex.ofReal_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [inner_coord, inner_coord, Complex.ofReal_sum, Complex.ofReal_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  push_cast
  ring

/-- The real test of an admissible splitting `u = v + w` of the coefficients. -/
theorem test_eq {Ω : Type*} {R R' n : ℕ} (L j : ℕ) (A : Finset (Site 0 0))
    (X : Ω → Site R' R' → Amb n) (u : A × Fin n → ℝ) (v w : A → Amb n)
    (h : ∀ a i, u (a, i) = v a i + w a i) (x : Site R R) (ω : Ω) :
    Tilt.test L j A X u x ω =
      (∑ a : A, ⟪v a, X ω (Tilt.placed L j x a.1)⟫) +
        ∑ a : A, ⟪w a, X ω (Tilt.placed L j x a.1)⟫ := by
  unfold Tilt.test Tilt.profile
  rw [Fintype.sum_prod_type, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [inner_coord, inner_coord, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [h]
  dsimp only
  ring

/-- A linear test of sums of spins over finite sets is a linear test of the spins. -/
theorem sum_inner_smul_sum {V ι : Type*} [Fintype V] [DecidableEq V] {n : ℕ} (I : Finset ι)
    (S : ι → Finset V) (c : ℝ) (v : Amb n) (q : V → Amb n) :
    ∑ x ∈ I, ⟪v, c • ∑ y ∈ S x, q y⟫ =
      ∑ y, ⟪(∑ x ∈ I, if y ∈ S x then c else 0) • v, q y⟫ := by
  have h (x : ι) : ⟪v, c • ∑ y ∈ S x, q y⟫ =
      ∑ y, (if y ∈ S x then c else 0) * ⟪v, q y⟫ := by
    rw [inner_smul_right, inner_sum, mul_sum]
    simp only [ite_mul, zero_mul]
    rw [sum_ite_mem, univ_inter]
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [real_inner_smul_left, sum_mul]

/-- Hölder's inequality for the exponential of a finite sum, P2:L5280. -/
theorem log_integral_exp_sum_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : ι → Ω → ℝ)
    (hf : ∀ i, Integrable (fun ω => Real.exp (Fintype.card ι * f i ω)) μ)
    (hs : Integrable (fun ω => Real.exp (∑ i, f i ω)) μ) :
    Real.log (∫ ω, Real.exp (∑ i, f i ω) ∂μ) ≤
      (∑ i, Real.log (∫ ω, Real.exp (Fintype.card ι * f i ω) ∂μ)) / Fintype.card ι := by
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  have hN : 0 < N := by
    rw [hNdef]
    exact_mod_cast Fintype.card_pos
  set m : ι → ℝ := fun i => Real.log (∫ ω, Real.exp (N * f i ω) ∂μ) with hm
  have hpos (i : ι) : 0 < ∫ ω, Real.exp (N * f i ω) ∂μ := integral_exp_pos (hf i)
  have hw : ∑ _i : ι, N⁻¹ = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, ← hNdef, mul_inv_cancel₀ hN.ne']
  have hpt (ω : Ω) : Real.exp (∑ i, f i ω) * Real.exp (-((∑ i, m i) / N)) ≤
      ∑ i, N⁻¹ * (Real.exp (N * f i ω) * Real.exp (-m i)) := by
    have h := convexOn_exp.map_sum_le (t := univ) (w := fun _ : ι => N⁻¹)
      (p := fun i => N * f i ω - m i) (fun _ _ => inv_nonneg.2 hN.le) hw
      (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at h
    have he : ∑ i, N⁻¹ * (N * f i ω - m i) = (∑ i, f i ω) + -((∑ i, m i) / N) := by
      simp only [mul_sub, inv_mul_cancel_left₀ hN.ne', sum_sub_distrib, ← mul_sum]
      rw [div_eq_inv_mul, sub_eq_add_neg]
    rw [he, Real.exp_add] at h
    simpa only [sub_eq_add_neg, Real.exp_add] using h
  have hint : Integrable
      (fun ω => ∑ i, N⁻¹ * (Real.exp (N * f i ω) * Real.exp (-m i))) μ :=
    integrable_finsetSum _ fun i _ => ((hf i).mul_const _).const_mul _
  have h := integral_mono (hs.mul_const _) hint hpt
  have hr : ∫ ω, ∑ i, N⁻¹ * (Real.exp (N * f i ω) * Real.exp (-m i)) ∂μ = 1 := by
    rw [integral_finsetSum _ fun i _ => ((hf i).mul_const _).const_mul _]
    refine (sum_congr rfl fun i _ => ?_).trans hw
    rw [integral_const_mul, integral_mul_const, Real.exp_neg, hm]
    dsimp only
    rw [Real.exp_log (hpos i), mul_inv_cancel₀ (hpos i).ne', mul_one]
  rw [hr, integral_mul_const, Real.exp_neg, ← div_eq_mul_inv,
    div_le_one (Real.exp_pos _)] at h
  refine (Real.log_le_log (integral_exp_pos hs) h).trans_eq ?_
  rw [Real.log_exp]

end SigmaModel.TiltMicroscopicUpper
