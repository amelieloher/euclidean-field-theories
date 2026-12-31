module

public import Phi44.Proofs.S1314.Cubic.FieldMoments
public import Phi44.Proofs.S1314.Cubic.TensorDifferential
public import Phi44.Proofs.S1314.Cubic.WeakGenerator
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Domain of the Wick polynomial under a Gibbs law

All functions in the weak generator calculation have polynomial
growth. Coordinate moment bounds therefore give genuine square
integrability for the terms in lines 4804–4808.
-/

open Matrix MeasureTheory Finset
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {X : Type} [Fintype X] [DecidableEq X]

@[expose] public def CubicGrowth (F : (X → ℝ) → ℝ) (n : ℕ) : Prop :=
  ∃ B ≥ (0 : ℝ), ∀ φ, |F φ| ≤ B * (1 + ‖φ‖) ^ n

omit [DecidableEq X] in
public theorem cubic_growth_const (c : ℝ) : CubicGrowth (fun _ : X → ℝ => c) 0 :=
  ⟨|c|, abs_nonneg _, fun _ => by simp⟩

omit [DecidableEq X] in
public theorem cubic_growth_coord (i : X) : CubicGrowth (fun φ => φ i) 1 :=
  ⟨1, zero_le_one, fun φ => by
    simpa only [one_mul, pow_one, ← Real.norm_eq_abs] using
      (norm_le_pi_norm φ i).trans (le_add_of_nonneg_left zero_le_one)⟩

omit [DecidableEq X] in
public theorem cubic_growth_mono {F : (X → ℝ) → ℝ} {n m : ℕ} (h : CubicGrowth F n) (hnm : n ≤ m) :
    CubicGrowth F m := by
  obtain ⟨B, hB, he⟩ := h
  exact ⟨B, hB, fun φ => (he φ).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith only [norm_nonneg φ]) hnm) hB)⟩

omit [DecidableEq X] in
public theorem cubic_growth_sub {F G : (X → ℝ) → ℝ} {n : ℕ} (hF : CubicGrowth F n) (hG : CubicGrowth G n) :
    CubicGrowth (fun φ => F φ - G φ) n := by
  obtain ⟨A, hA, hf⟩ := hF
  obtain ⟨B, hB, hg⟩ := hG
  refine ⟨A + B, add_nonneg hA hB, fun φ => (abs_sub _ _).trans ((add_le_add (hf φ) (hg φ)).trans_eq ?_)⟩
  ring

omit [DecidableEq X] in
public theorem cubic_growth_mul {F G : (X → ℝ) → ℝ} {n m : ℕ} (hF : CubicGrowth F n) (hG : CubicGrowth G m) :
    CubicGrowth (fun φ => F φ * G φ) (n + m) := by
  obtain ⟨A, hA, hf⟩ := hF
  obtain ⟨B, hB, hg⟩ := hG
  refine ⟨A * B, mul_nonneg hA hB, fun φ => ?_⟩
  rw [abs_mul]
  refine (mul_le_mul (hf φ) (hg φ) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [pow_add]
  ring

omit [DecidableEq X] in
public theorem cubic_growth_scale (c : ℝ) {F : (X → ℝ) → ℝ} {n : ℕ} (h : CubicGrowth F n) :
    CubicGrowth (fun φ => c * F φ) n := by
  simpa only [zero_add] using cubic_growth_mul (cubic_growth_const c) h

omit [DecidableEq X] in
public theorem cubic_growth_sum {Y : Type} (s : Finset Y) {F : Y → (X → ℝ) → ℝ} {n : ℕ}
    (hF : ∀ i ∈ s, CubicGrowth (F i) n) : CubicGrowth (fun φ => ∑ i ∈ s, F i φ) n := by
  classical
  have h (i : Y) : ∃ B ≥ (0 : ℝ), ∀ φ, |(if i ∈ s then F i φ else 0)| ≤ B * (1 + ‖φ‖) ^ n := by
    by_cases hi : i ∈ s
    · simpa only [CubicGrowth, hi, ite_true] using hF i hi
    · exact ⟨0, le_rfl, by simp [hi]⟩
  choose B hB hb using h
  refine ⟨∑ i ∈ s, B i, sum_nonneg fun i _ => hB i, fun φ => ?_⟩
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  exact sum_le_sum fun i hi => by simpa only [hi, ite_true] using hb i φ

omit [DecidableEq X] in
public theorem cubic_growth_wickTensor (C : Matrix X X ℝ) (K : X × X × X → ℝ) :
    CubicGrowth (cubicWickTensor C K) 3 := by
  unfold cubicWickTensor
  apply cubic_growth_sum
  intro p _
  let i := p.1
  let j := p.2.1
  let k := p.2.2
  have he : (fun φ => K p * wickProduct (fun x y => C x y) 3 ![i, j, k] φ) =
      fun φ => K p * (φ i * φ j * φ k - C i j * φ k - C i k * φ j - C j k * φ i) := by
    funext φ
    exact congrArg (K p * ·) (cubic_wick_three C i j k φ)
  change CubicGrowth (fun φ => K p * wickProduct (fun x y => C x y) 3 ![i, j, k] φ) 3
  rw [he]
  exact cubic_growth_mul (cubic_growth_const (K p))
    (cubic_growth_sub (cubic_growth_sub (cubic_growth_sub (cubic_growth_mul (cubic_growth_mul (cubic_growth_coord i) (cubic_growth_coord j))
      (cubic_growth_coord k)) (cubic_growth_mono (cubic_growth_mul (cubic_growth_const (C i j)) (cubic_growth_coord k)) (by decide)))
      (cubic_growth_mono (cubic_growth_mul (cubic_growth_const (C i k)) (cubic_growth_coord j)) (by decide)))
      (cubic_growth_mono (cubic_growth_mul (cubic_growth_const (C j k)) (cubic_growth_coord i)) (by decide)))

public theorem cubic_growth_wickDerivative (C : Matrix X X ℝ) (K : X × X × X → ℝ)
    (h₁ : ∀ i j k, K (j, i, k) = K (i, j, k)) (h₂ : ∀ i j k, K (i, k, j) = K (i, j, k)) (x : X) :
    CubicGrowth (sitePartial x (cubicWickTensor C K)) 2 := by
  rw [funext (cubic_wickTensor_first C K h₁ h₂ x)]
  apply cubic_growth_scale
  apply cubic_growth_sum
  intro i _
  apply cubic_growth_sum
  intro j _
  apply cubic_growth_scale
  exact cubic_growth_sub (cubic_growth_mul (cubic_growth_coord i) (cubic_growth_coord j))
    (cubic_growth_mono (cubic_growth_const (C i j)) (by decide))

public theorem cubic_growth_wickSecond (C : Matrix X X ℝ) (K : X × X × X → ℝ)
    (h₁ : ∀ i j k, K (j, i, k) = K (i, j, k)) (h₂ : ∀ i j k, K (i, k, j) = K (i, j, k)) (x y : X) :
    CubicGrowth (sitePartial y (sitePartial x (cubicWickTensor C K))) 1 := by
  rw [funext (cubic_wickTensor_second_entry C K h₁ h₂ x y)]
  apply cubic_growth_scale
  apply cubic_growth_sum
  intro i _
  exact cubic_growth_scale (K (x, y, i)) (cubic_growth_coord i)

omit [DecidableEq X] in
public theorem cubic_growth_memLp {μ : Measure (X → ℝ)} [IsFiniteMeasure μ]
    (hμ : ∀ i : X, ∀ n : ℕ, MemLp (fun φ => φ i) n μ)
    {F : (X → ℝ) → ℝ} (hF : Continuous F) {n : ℕ} (hn : CubicGrowth F n) :
    MemLp (fun φ => (F φ : ℂ)) 2 μ := by
  obtain ⟨B, hB, hb⟩ := hn
  exact cubic_memLp_of_field_growth hμ _ (Complex.continuous_ofReal.comp hF) n hB
    (fun φ => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hb φ)

/-- A bounded Hessian gives a linear bound on the score at every site. -/
public theorem cubic_score_linear_growth (H : (X → ℝ) → ℝ) (hH : ContDiff ℝ ∞ H)
    {A : ℝ} (hA : ∀ φ, ‖iteratedFDeriv ℝ 2 H φ‖ ≤ A) :
    ∃ B ≥ (0 : ℝ), ∀ i φ, |sitePartial i H φ| ≤ B * (1 + ‖φ‖) := by
  have h₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have he (φ : X → ℝ) : ‖fderiv ℝ (fderiv ℝ H) φ‖ ≤ A := by
    rw [← norm_iteratedFDeriv_one (fderiv ℝ H), norm_iteratedFDeriv_fderiv]
    exact hA φ
  have hd : Differentiable ℝ (fderiv ℝ H) := ((hH.fderiv_right (m := 1) (by simp)).differentiable_one)
  have hT (φ : X → ℝ) : ‖fderiv ℝ H φ - fderiv ℝ H 0‖ ≤ A * ‖φ‖ := by
    simpa only [sub_zero] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hd z) (fun z _ => he z) (Set.mem_univ (0 : X → ℝ)) (Set.mem_univ φ)
  refine ⟨A + ‖fderiv ℝ H 0‖, by positivity, fun i φ => ?_⟩
  have hs : ‖(Pi.single i (1 : ℝ) : X → ℝ)‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)).mpr
    intro j
    by_cases h : j = i <;> simp [h]
  have hn := (norm_le_norm_sub_add (fderiv ℝ H φ) (fderiv ℝ H 0)).trans
    (add_le_add_left (hT φ) ‖fderiv ℝ H 0‖)
  unfold sitePartial
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ‖fderiv ℝ H φ‖ * ‖(Pi.single i (1 : ℝ) : X → ℝ)‖ := (fderiv ℝ H φ).le_opNorm _
    _ ≤ ‖fderiv ℝ H φ‖ := mul_le_of_le_one_right (norm_nonneg _) hs
    _ ≤ _ := hn.trans (by nlinarith only [h₀, mul_nonneg (norm_nonneg (fderiv ℝ H 0)) (norm_nonneg φ)])

/-- The generator on the cubic Wick polynomial is the weak generator
under a smooth Gibbs energy with a linearly bounded score. -/
public theorem cubic_wickTensor_weakGenerator (H : (X → ℝ) → ℝ) (hH : ContDiff ℝ ∞ H)
    [IsFiniteMeasure (gibbsLaw H)]
    (hμ : ∀ i : X, ∀ n : ℕ, MemLp (fun φ => φ i) n (gibbsLaw H))
    {A : ℝ} (hA : 0 ≤ A) (hscore : ∀ i φ, |sitePartial i H φ| ≤ A * (1 + ‖φ‖))
    (C : Matrix X X ℝ) (K : X × X × X → ℝ)
    (h₁ : ∀ i j k, K (j, i, k) = K (i, j, k)) (h₂ : ∀ i j k, K (i, k, j) = K (i, j, k)) :
    let F := cubicWickTensor C K
    IsWeakGenerator (gibbsLaw H) (fun φ => (F φ : ℂ)) (fun φ i => (sitePartial i F φ : ℂ))
      (fun φ => (∑ i, (sitePartial i (sitePartial i F) φ - sitePartial i H φ * sitePartial i F φ) : ℝ)) := by
  intro F
  have hF : ContDiff ℝ ∞ F := cubic_wickTensor_contDiff C K
  have hD (i : X) : ContDiff ℝ ∞ (sitePartial i F) :=
    (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hD₂ (i : X) : ContDiff ℝ ∞ (sitePartial i (sitePartial i F)) :=
    ((hD i).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hSc (i : X) : ContDiff ℝ ∞ (sitePartial i H) :=
    (hH.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  refine cubic_smooth_weakGenerator hH F hF (cubic_growth_memLp hμ hF.continuous (cubic_growth_wickTensor C K))
    (fun i => cubic_growth_memLp hμ (hD i).continuous (cubic_growth_wickDerivative C K h₁ h₂ i)) ?_
  intro i
  have hs : CubicGrowth (sitePartial i H) 1 := ⟨A, hA, fun φ => by simpa only [pow_one] using hscore i φ⟩
  exact cubic_growth_memLp hμ ((hD₂ i).continuous.sub ((hSc i).continuous.mul (hD i).continuous))
    (cubic_growth_sub (cubic_growth_mono (cubic_growth_wickSecond C K h₁ h₂ i i) (by decide))
      (cubic_growth_mul hs (cubic_growth_wickDerivative C K h₁ h₂ i)))

end Phi44.Proofs
