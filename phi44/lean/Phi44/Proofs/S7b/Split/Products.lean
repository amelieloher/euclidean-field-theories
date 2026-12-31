module

public import Phi44.Proofs.S7b.Split.Geometry
public import Phi44.Statements.S7b.ConditionalLawBounds
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Pi

/-!
# Products of local functions

The product rule and bounds on the value and weighted gradient of a block
of factors, for the covariance step at paper line 1349.
-/

open Finset MeasureTheory Real

namespace Phi44.Proofs.Split

variable {M l : ℕ} [NeZero M]
variable {rs N : ℝ} {x : Fin l → TorusSite M} {s : Fin l → ℝ}
variable {f : Fin l → TorusField M → ℝ}

public theorem local_size_nonneg (hf : ∀ i, IsLocalFunction rs N (x i) (s i) (f i)) :
    ∀ i, 0 ≤ s i := by
  intro i
  have hpos : 0 < localGrowth rs N (x i) 0 :=
    sum_pos (fun _ _ => exp_pos _) univ_nonempty
  have h := (hf i).2 0
  have hn : 0 ≤ ∑ v, exp (rs * torusDist v (x i)) *
      |fderiv ℝ (f i) 0 (Pi.single v 1)| :=
    sum_nonneg fun _ _ => mul_nonneg (exp_pos _).le (abs_nonneg _)
  exact nonneg_of_mul_nonneg_left ((add_nonneg (abs_nonneg _) hn).trans h) hpos

private theorem local_value_le (hf : ∀ i, IsLocalFunction rs N (x i) (s i) (f i))
    (i : Fin l) (φ : TorusField M) :
    |f i φ| ≤ s i * localGrowth rs N (x i) φ :=
  (le_add_of_nonneg_right (sum_nonneg fun _ _ => mul_nonneg (exp_pos _).le (abs_nonneg _))).trans
    ((hf i).2 φ)

private theorem local_gradient_le (hf : ∀ i, IsLocalFunction rs N (x i) (s i) (f i))
    (i : Fin l) (φ : TorusField M) :
    ∑ v, exp (rs * torusDist v (x i)) * |sitePartial v (f i) φ| ≤ s i * localGrowth rs N (x i) φ :=
  (le_add_of_nonneg_left (abs_nonneg _)).trans ((hf i).2 φ)

/-- A block product is bounded by the product of its sizes times the common
envelope to the number of factors. -/
public theorem local_product_value (hf : ∀ i, IsLocalFunction rs N (x i) (s i) (f i))
    (Q : Finset (Fin l)) (φ : TorusField M) :
    |∏ i ∈ Q, f i φ| ≤ (∏ i ∈ Q, s i) * (∑ i, localGrowth rs N (x i) φ) ^ Q.card := by
  rw [abs_prod, ← prod_const, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ =>
    (local_value_le hf i φ).trans (mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun j => localGrowth rs N (x j) φ)
        (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le) (mem_univ i)) (local_size_nonneg hf i)))

private theorem product_differentiable (hf : ∀ i, IsLocalFunction rs N (x i) (s i) (f i))
    (Q : Finset (Fin l)) : Differentiable ℝ (fun φ => ∏ i ∈ Q, f i φ) := fun φ =>
  (HasFDerivAt.finsetProd fun i _ => ((hf i).1 φ).hasFDerivAt).differentiableAt

public theorem local_product_integrable {μ : Measure (TorusField M)}
    (hf : ∀ i, IsLocalFunction rs N (x i) (s i) (f i)) (Q : Finset (Fin l))
    (hInt : Integrable (fun φ => (∑ i, localGrowth rs N (x i) φ) ^ Q.card) μ) :
    Integrable (fun φ => ∏ i ∈ Q, f i φ) μ :=
  (hInt.const_mul _).mono' (product_differentiable hf Q).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun φ => by simpa only [Real.norm_eq_abs] using local_product_value hf Q φ)

private theorem partial_prod (hf : ∀ i, IsLocalFunction rs N (x i) (s i) (f i))
    (Q : Finset (Fin l)) (φ : TorusField M) (u : TorusSite M) :
    sitePartial u (fun η => ∏ i ∈ Q, f i η) φ =
      ∑ i ∈ Q, (∏ j ∈ Q.erase i, f j φ) * sitePartial u (f i) φ := by
  unfold sitePartial
  rw [fderiv_finsetProd fun i _ => (hf i).1 φ]
  simp only [_root_.sum_apply, smul_apply, smul_eq_mul]

/-- The factor in front of the envelope comes from the sum in the product rule. -/
public theorem weighted_product_gradient (hf : ∀ i, IsLocalFunction rs N (x i) (s i) (f i))
    (Q : Finset (Fin l)) (φ : TorusField M) (ρ : TorusField M) {a : ℝ}
    (hρ₀ : ∀ v, 0 ≤ ρ v) (ha : 0 ≤ a)
    (hρ : ∀ i ∈ Q, ∀ v, ρ v ≤ a * exp (rs * torusDist v (x i))) :
    ∑ v, |ρ v * sitePartial v (fun η => ∏ i ∈ Q, f i η) φ| ≤
      (Q.card : ℝ) * a * (∏ i ∈ Q, s i) * (∑ i, localGrowth rs N (x i) φ) ^ Q.card := by
  let G := ∑ i, localGrowth rs N (x i) φ
  have hG : 0 ≤ G := sum_nonneg fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le
  let F (i : Fin l) := ∏ j ∈ Q.erase i, f j φ
  let P (v : TorusSite M) (i : Fin l) := sitePartial v (f i) φ
  have hsum (i) (hi : i ∈ Q) :
      ∑ v, ρ v * |P v i| ≤ a * (s i * G) := by
    have hu := single_le_sum (f := fun i => localGrowth rs N (x i) φ)
      (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le) (mem_univ i)
    calc
      _ ≤ ∑ v, a * exp (rs * torusDist v (x i)) * |P v i| :=
        sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hρ i hi v) (abs_nonneg _)
      _ = a * (∑ v, exp (rs * torusDist v (x i)) * |P v i|) := by simp only [mul_sum, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((local_gradient_le hf i φ).trans (mul_le_mul_of_nonneg_left hu (local_size_nonneg hf i))) ha
  have hterm (i) (hi : i ∈ Q) : |F i| * (∑ v, ρ v * |P v i|) ≤
      a * (∏ j ∈ Q, s j) * G ^ Q.card := by
    have hF := local_product_value hf (Q.erase i) φ
    calc
      _ ≤ ((∏ j ∈ Q.erase i, s j) * G ^ (Q.erase i).card) * (a * (s i * G)) :=
        mul_le_mul hF (hsum i hi) (sum_nonneg fun v _ => mul_nonneg (hρ₀ v) (abs_nonneg _))
          (mul_nonneg (prod_nonneg fun j _ => local_size_nonneg hf j) (pow_nonneg hG _))
      _ = _ := by
        have hn : Q.card = (Q.erase i).card + 1 := by
          have hpos := card_pos.mpr ⟨i, hi⟩
          rw [card_erase_of_mem hi]
          omega
        conv_rhs => rw [hn, pow_succ, ← prod_erase_mul Q s hi]
        ring
  calc
    _ ≤ ∑ v, ∑ i ∈ Q, |F i| * (ρ v * |P v i|) := by
      refine sum_le_sum fun v _ => ?_
      rw [partial_prod hf, abs_mul, abs_of_nonneg (hρ₀ v)]
      have hh := mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs (fun i => F i * P v i) Q) (hρ₀ v)
      simpa only [F, P, abs_mul, mul_sum, mul_left_comm] using hh
    _ = ∑ i ∈ Q, |F i| * ∑ v, ρ v * |P v i| := by
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ _ ∈ Q, a * (∏ j ∈ Q, s j) * G ^ Q.card := sum_le_sum hterm
    _ = _ := by simp [G, mul_assoc, nsmul_eq_mul]

private theorem norm_le_sum_partials (L : TorusField M →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ v, |L (Pi.single v 1)| := by
  refine L.opNorm_le_bound (sum_nonneg fun _ _ => abs_nonneg _) fun φ => ?_
  have h (v : TorusSite M) : Pi.single v (φ v) = φ v • (Pi.single v 1 : TorusField M) := by
    ext u
    by_cases huv : u = v
    · subst u; simp
    · simp [Pi.single_eq_of_ne huv]
  have hrep : L φ = ∑ v, φ v * L (Pi.single v 1) := by
    have hφ : ∑ v, Pi.single v (φ v) = φ := by ext u; simp
    conv_lhs => rw [← hφ]
    simp only [h, map_sum, map_smul, smul_eq_mul]
  rw [Real.norm_eq_abs, hrep, sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => by
    rw [abs_mul, mul_comm]
    have hv : |φ v| ≤ ‖φ‖ := by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm φ v)
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg _))

/-- The product rule also verifies the growth hypothesis in Proposition 7.9(i). -/
public theorem local_product_exp_gradient (hf : ∀ i, IsLocalFunction rs N (x i) (s i) (f i))
    (hrs : 0 ≤ rs) (Q : Finset (Fin l)) {D a : ℝ} (_hD : 0 ≤ D)
    (hexp : ∀ φ : TorusField M, ∑ i, localGrowth rs N (x i) φ ≤ D * exp (a * ‖φ‖)) :
    HasExpGradient (fun φ => ∏ i ∈ Q, f i φ) := by
  refine ⟨product_differentiable hf Q,
    ⟨(Q.card : ℝ) * (∏ i ∈ Q, s i) * D ^ Q.card, Q.card * a, ?_⟩⟩
  intro φ
  have h₀ : 0 ≤ ∑ i, localGrowth rs N (x i) φ :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le
  have hW : 0 ≤ ∏ i ∈ Q, s i := prod_nonneg fun i _ => local_size_nonneg hf i
  calc
    _ ≤ ∑ v, |sitePartial v (fun η => ∏ i ∈ Q, f i η) φ| := norm_le_sum_partials _
    _ ≤ (Q.card : ℝ) * (∏ i ∈ Q, s i) * (∑ i, localGrowth rs N (x i) φ) ^ Q.card := by
      simpa only [Pi.one_apply, one_mul, mul_one] using weighted_product_gradient hf Q φ 1
        (fun _ => zero_le_one) zero_le_one
        (fun i _ v => by
          simpa only [Pi.one_apply, one_mul] using (one_le_exp (mul_nonneg hrs (dist_nonneg v (x i)))))
    _ ≤ _ := by
      have hh := pow_le_pow_left₀ h₀ (hexp φ) Q.card
      rw [mul_pow, ← exp_nat_mul, ← mul_assoc (Q.card : ℝ)] at hh
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh
        (show 0 ≤ (Q.card : ℝ) * (∏ i ∈ Q, s i) from mul_nonneg (Nat.cast_nonneg _) hW)

end Phi44.Proofs.Split
