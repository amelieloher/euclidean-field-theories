module

public import Phi44.Defs.S7b.JointCumulant
public import Mathlib.Data.Matrix.Mul
import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # Uniform moments of centered block averages

The two signs in Proposition 7.9(ii) bound the exponential of the absolute
value at each site. A finite sum of these exponentials dominates the
products of centered block variables required in Step 8.
-/

open Matrix MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace Phi44.Proofs

variable {X Y : Type} [Fintype X] [Fintype Y]

omit [Fintype Y] in
/-- Every finite moment of a linear combination of centered coordinates
exists under the coordinate exponential integrability assumption. -/
public theorem stepReg_centered_memLp (μ : Measure (X → ℝ)) (m : X → ℝ)
    (h : ∀ x t, Integrable (fun φ => Real.exp (t * (φ x - m x))) μ)
    (A : Matrix Y X ℝ) (y : Y) (p : ℝ≥0) :
    MemLp (fun φ : X → ℝ => (A *ᵥ (φ - m)) y) p μ := by
  simp only [mulVec, dotProduct, Pi.sub_apply]
  refine memLp_finsetSum univ fun x _ => ?_
  have hset : integrableExpSet (fun φ : X → ℝ => φ x - m x) μ = Set.univ :=
    Set.eq_univ_of_forall (h x)
  exact (memLp_of_mem_interior_integrableExpSet (by rw [hset, interior_univ]; trivial) p).const_mul (A y x)

private theorem stepReg_exp_norm_le_sum [Nonempty X] (v : X → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    Real.exp (a * ‖v‖) ≤ ∑ x, (Real.exp (a * v x) + Real.exp (-a * v x)) := by
  classical
  obtain ⟨x, _, hx⟩ := exists_max_image univ (fun x => ‖v x‖) univ_nonempty
  have hn : ‖v‖ ≤ ‖v x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun z => hx z (mem_univ z)
  refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn ha)).trans ?_
  refine le_trans ?_ (single_le_sum (f := fun z => Real.exp (a * v z) + Real.exp (-a * v z))
    (fun z _ => by positivity) (mem_univ x))
  rw [Real.norm_eq_abs]
  by_cases hv : 0 ≤ v x
  · rw [abs_of_nonneg hv]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos (le_of_not_ge hv), mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

private theorem stepReg_row_le (A : Matrix Y X ℝ) (y : Y) (v : X → ℝ) :
    ‖(A *ᵥ v) y‖ ≤ (1 + ∑ z, ∑ x, ‖A z x‖) * Real.exp ‖v‖ := by
  classical
  let D := 1 + ∑ z, ∑ x, ‖A z x‖
  have hD : 0 ≤ D :=
    add_nonneg zero_le_one (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
  calc
    ‖(A *ᵥ v) y‖ ≤ ∑ x, ‖A y x * v x‖ := norm_sum_le _ _
    _ ≤ (∑ x, ‖A y x‖) * ‖v‖ := by
      rw [sum_mul]
      exact sum_le_sum fun x _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v x) (norm_nonneg _)
    _ ≤ D * ‖v‖ := by
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_add_of_nonneg_left zero_le_one))
        (norm_nonneg _)
      exact single_le_sum (fun z _ => sum_nonneg fun x _ => norm_nonneg (A z x)) (mem_univ y)
    _ ≤ D * Real.exp ‖v‖ := mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) hD

/-- Uniform integrability and a bound on the joint moments of a centered
finite family of rows. The constant depends only on the matrix, the number
of slots and the coordinate exponential bound. -/
public theorem stepReg_centered_moment_bound [Nonempty X] (A : Matrix Y X ℝ) (k : ℕ) (C : ℝ) :
    ∃ B ≥ 0, ∀ (μ : Measure (X → ℝ)) (m : X → ℝ),
      (∀ x t, Integrable (fun φ => Real.exp (t * (φ x - m x))) μ ∧
        ∫ φ, Real.exp (t * (φ x - m x)) ∂μ ≤ Real.exp (C * t ^ 2)) →
      ∀ (ys : Fin k → Y) (Q : Finset (Fin k)),
      Integrable (fun φ => ∏ i ∈ Q, (A *ᵥ (φ - m)) (ys i)) μ ∧
        ‖∫ φ, ∏ i ∈ Q, (A *ᵥ (φ - m)) (ys i) ∂μ‖ ≤ B := by
  classical
  let D : ℝ := 1 + ∑ y, ∑ x, ‖A y x‖
  have hD : 1 ≤ D := le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
  let B := D ^ k * ((Fintype.card X : ℝ) * (Real.exp (C * (k : ℝ) ^ 2) + Real.exp (C * (k : ℝ) ^ 2)))
  refine ⟨B, by positivity, ?_⟩
  intro μ m h ys Q
  let P (φ : X → ℝ) := ∏ i ∈ Q, (A *ᵥ (φ - m)) (ys i)
  let E (x : X) (φ : X → ℝ) :=
    Real.exp ((k : ℝ) * (φ x - m x)) + Real.exp (-(k : ℝ) * (φ x - m x))
  have hE (x : X) : Integrable (E x) μ := (h x k).1.add (h x (-(k : ℝ))).1
  let W (φ : X → ℝ) := D ^ k * ∑ x, E x φ
  have hW : Integrable W μ := (integrable_finsetSum _ fun x _ => hE x).const_mul _
  have hP (φ : X → ℝ) : ‖P φ‖ ≤ W φ := by
    have hbase : 1 ≤ D * Real.exp ‖φ - m‖ :=
      one_le_mul_of_one_le_of_one_le hD (Real.one_le_exp (norm_nonneg _))
    calc
      ‖P φ‖ = ∏ i ∈ Q, ‖(A *ᵥ (φ - m)) (ys i)‖ := by simp only [P, Real.norm_eq_abs, abs_prod]
      _ ≤ ∏ _i ∈ Q, D * Real.exp ‖φ - m‖ :=
        prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => stepReg_row_le A (ys i) (φ - m)
      _ ≤ (D * Real.exp ‖φ - m‖) ^ k := by
        rw [prod_const]
        exact pow_le_pow_right₀ hbase (Q.card_le_univ.trans_eq (Fintype.card_fin k))
      _ = D ^ k * Real.exp ((k : ℝ) * ‖φ - m‖) := by
        rw [mul_pow, ← Real.exp_nat_mul]
      _ ≤ W φ := mul_le_mul_of_nonneg_left (stepReg_exp_norm_le_sum (φ - m) (Nat.cast_nonneg k))
        (pow_nonneg (zero_le_one.trans hD) _)
  have hc : Continuous P := by
    unfold P
    simp only [mulVec, dotProduct, Pi.sub_apply]
    fun_prop
  have hi : Integrable P μ := hW.mono' hc.aestronglyMeasurable (ae_of_all _ hP)
  refine ⟨hi, (norm_integral_le_integral_norm P).trans ((integral_mono hi.norm hW hP).trans ?_)⟩
  rw [show (∫ φ, W φ ∂μ) = D ^ k * ∑ x, ∫ φ, E x φ ∂μ by
    dsimp only [W]
    rw [integral_const_mul, integral_finsetSum _ (fun x _ => hE x)]]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (zero_le_one.trans hD) _)
  calc
    _ ≤ ∑ _x : X, (Real.exp (C * (k : ℝ) ^ 2) + Real.exp (C * (k : ℝ) ^ 2)) := by
      refine sum_le_sum fun x _ => ?_
      dsimp only [E]
      rw [integral_add (h x k).1 (h x (-(k : ℝ))).1]
      exact add_le_add (h x k).2 (by simpa only [neg_sq] using (h x (-(k : ℝ))).2)
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]

/-- A bound on the moments gives a bound on the partition sum defining the
joint cumulant (paper line 1345). -/
public theorem stepReg_cumulant_bound {Ω : Type} [MeasurableSpace Ω] {k : ℕ}
    (μ : Measure Ω) (F : Fin k → Ω → ℝ) {B : ℝ}
    (h : ∀ Q : Finset (Fin k), ‖∫ ω, ∏ i ∈ Q, F i ω ∂μ‖ ≤ B) :
    ‖jointCumulant μ F‖ ≤ ∑ π : Finpartition (univ : Finset (Fin k)),
      ((#π.parts - 1).factorial : ℝ) * B ^ #π.parts := by
  unfold jointCumulant
  refine (norm_sum_le _ _).trans (sum_le_sum fun π _ => ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    Nat.abs_cast, abs_prod]
  rw [← prod_const]
  exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun Q _ => h Q)
    (Nat.cast_nonneg _)

end Phi44.Proofs
