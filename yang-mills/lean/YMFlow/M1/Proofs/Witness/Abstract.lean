module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Witness: two estimates on covariances of functions with values in `[0, 2]`

`cov_transfer`: two probability measures whose integrals of functions with values in `[0, c]` differ
by at most `cδ` have covariances (of two functions with values in `[0, 2]`) which differ by at most
`12 δ` (note:2063-2066). `cov_perturb`: replacing the functions by others at `L¹` distance `≤ η`
changes the covariance by at most `8 η` (note:2067).
-/

@[expose] public section

namespace YMFlow.M1.Witness

open MeasureTheory

variable {α : Type*} [MeasurableSpace α]

theorem integrable_of_abs_le {P : Measure α} [IsProbabilityMeasure P] {F : α → ℝ}
    (hF : Measurable F) (C : ℝ) (h : ∀ u, |F u| ≤ C) : Integrable F P :=
  Integrable.of_bound hF.aestronglyMeasurable C (Filter.Eventually.of_forall fun u => by
    simpa [Real.norm_eq_abs] using h u)

theorem integral_mem_Icc {P : Measure α} [IsProbabilityMeasure P] {F : α → ℝ} {c : ℝ}
    (hF : Measurable F) (h : ∀ u, 0 ≤ F u ∧ F u ≤ c) :
    0 ≤ ∫ u, F u ∂P ∧ ∫ u, F u ∂P ≤ c := by
  refine ⟨integral_nonneg fun u => (h u).1, ?_⟩
  have hi : Integrable F P := integrable_of_abs_le hF c fun u => by
    rw [abs_of_nonneg (h u).1]; exact (h u).2
  calc ∫ u, F u ∂P ≤ ∫ _, c ∂P := integral_mono hi (integrable_const c) fun u => (h u).2
    _ = c := by simp

theorem cov_transfer {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {δ : ℝ}
    (hT : ∀ (c : ℝ) (F : α → ℝ), Measurable F → (∀ u, 0 ≤ F u ∧ F u ≤ c) →
      |∫ u, F u ∂P - ∫ u, F u ∂Q| ≤ c * δ)
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf2 : ∀ u, 0 ≤ f u ∧ f u ≤ 2) (hg2 : ∀ u, 0 ≤ g u ∧ g u ≤ 2) :
    (∫ u, f u * g u ∂Q - (∫ u, f u ∂Q) * ∫ u, g u ∂Q) - 12 * δ ≤
      ∫ u, f u * g u ∂P - (∫ u, f u ∂P) * ∫ u, g u ∂P := by
  have hfg : ∀ u, 0 ≤ f u * g u ∧ f u * g u ≤ 4 := fun u =>
    ⟨mul_nonneg (hf2 u).1 (hg2 u).1, by nlinarith [hf2 u, hg2 u]⟩
  have h1 := hT 4 _ (hf.mul hg) hfg
  simp only [Pi.mul_apply] at h1
  have h2 := hT 2 f hf hf2
  have h3 := hT 2 g hg hg2
  have hδ : 0 ≤ δ := by
    have := (abs_nonneg _).trans h2
    linarith
  have a1 := integral_mem_Icc (P := P) hf hf2
  have a2 := integral_mem_Icc (P := Q) hf hf2
  have b1 := integral_mem_Icc (P := P) hg hg2
  have b2 := integral_mem_Icc (P := Q) hg hg2
  rw [abs_le] at h1 h2 h3
  set A := ∫ u, f u ∂P
  set A' := ∫ u, f u ∂Q
  set B := ∫ u, g u ∂P
  set B' := ∫ u, g u ∂Q
  have key : |A * B - A' * B'| ≤ 8 * δ := by
    have e : A * B - A' * B' = (A - A') * B + A' * (B - B') := by ring
    rw [e, abs_le]
    constructor <;> nlinarith [mul_nonneg hδ b1.1, mul_nonneg hδ a2.1]
  rw [abs_le] at key
  linarith [key.1, key.2, h1.1, h1.2]

theorem cov_perturb {P : Measure α} [IsProbabilityMeasure P] {η : ℝ} {f g f' g' : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf' : Measurable f') (hg' : Measurable g')
    (hf2 : ∀ u, 0 ≤ f u ∧ f u ≤ 2) (hg2 : ∀ u, 0 ≤ g u ∧ g u ≤ 2)
    (hf2' : ∀ u, 0 ≤ f' u ∧ f' u ≤ 2) (hg2' : ∀ u, 0 ≤ g' u ∧ g' u ≤ 2)
    (hif : ∫ u, |f' u - f u| ∂P ≤ η) (hig : ∫ u, |g' u - g u| ∂P ≤ η) :
    (∫ u, f u * g u ∂P - (∫ u, f u ∂P) * ∫ u, g u ∂P) - 8 * η ≤
      ∫ u, f' u * g' u ∂P - (∫ u, f' u ∂P) * ∫ u, g' u ∂P := by
  have ib : ∀ {F : α → ℝ} {C : ℝ}, Measurable F → (∀ u, 0 ≤ F u ∧ F u ≤ C) → Integrable F P :=
    fun hF h => integrable_of_abs_le hF _ fun u => by
      rw [abs_of_nonneg (h u).1]; exact (h u).2
  have if1 := ib hf hf2
  have ig1 := ib hg hg2
  have if2 := ib hf' hf2'
  have ig2 := ib hg' hg2'
  have idf : Integrable (fun u => |f' u - f u|) P := (if2.sub if1).abs
  have idg : Integrable (fun u => |g' u - g u|) P := (ig2.sub ig1).abs
  have ifg : Integrable (fun u => f u * g u) P :=
    integrable_of_abs_le (hf.mul hg) 4 fun u => by
      rw [abs_of_nonneg (mul_nonneg (hf2 u).1 (hg2 u).1)]; nlinarith [hf2 u, hg2 u]
  have ifg' : Integrable (fun u => f' u * g' u) P :=
    integrable_of_abs_le (hf'.mul hg') 4 fun u => by
      rw [abs_of_nonneg (mul_nonneg (hf2' u).1 (hg2' u).1)]; nlinarith [hf2' u, hg2' u]
  -- the means
  have m1 : |∫ u, f' u ∂P - ∫ u, f u ∂P| ≤ η := by
    rw [← integral_sub if2 if1]
    exact (abs_integral_le_integral_abs).trans hif
  have m2 : |∫ u, g' u ∂P - ∫ u, g u ∂P| ≤ η := by
    rw [← integral_sub ig2 ig1]
    exact (abs_integral_le_integral_abs).trans hig
  -- the product
  have m3 : |∫ u, f' u * g' u ∂P - ∫ u, f u * g u ∂P| ≤ 2 * η + 2 * η := by
    rw [← integral_sub ifg' ifg]
    refine (abs_integral_le_integral_abs).trans ?_
    have hle : ∫ u, |f' u * g' u - f u * g u| ∂P ≤ ∫ u, (2 * |f' u - f u| + 2 * |g' u - g u|) ∂P :=
      integral_mono ((ifg'.sub ifg).abs) ((idf.const_mul 2).add (idg.const_mul 2)) fun u => by
        have e : f' u * g' u - f u * g u = (f' u - f u) * g' u + f u * (g' u - g u) := by ring
        simp only
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have := abs_nonneg (f' u - f u)
        have := abs_nonneg (g' u - g u)
        rw [abs_of_nonneg (hg2' u).1, abs_of_nonneg (hf2 u).1]
        nlinarith [hg2' u, hf2 u]
    rw [integral_add (idf.const_mul 2) (idg.const_mul 2), integral_const_mul,
      integral_const_mul] at hle
    linarith
  have a1 := integral_mem_Icc (P := P) hf hf2
  have a2 := integral_mem_Icc (P := P) hg' hg2'
  have hη : 0 ≤ η := (integral_nonneg fun u => abs_nonneg _).trans hif
  set A := ∫ u, f u ∂P
  set A' := ∫ u, f' u ∂P
  set B := ∫ u, g u ∂P
  set B' := ∫ u, g' u ∂P
  have key : |A' * B' - A * B| ≤ 4 * η := by
    have e : A' * B' - A * B = (A' - A) * B' + A * (B' - B) := by ring
    rw [e, abs_le]
    rw [abs_le] at m1 m2
    constructor <;> nlinarith [mul_nonneg hη a1.1, mul_nonneg hη a2.1, a1.2, a2.2]
  rw [abs_le] at key m3
  linarith [key.1, key.2, m3.1, m3.2]

end YMFlow.M1.Witness
