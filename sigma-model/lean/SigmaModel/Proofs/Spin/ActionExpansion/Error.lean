module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith

/-!
# Combining first derivative estimates for SpinActionExpansion

L3472–L3477 combine estimates on individual terms and subtract a function of
the output coordinates. The derivative estimates use ordinary derivatives on
neighborhoods of the points in the chart box.
-/

public section

open Filter
open scoped Topology

namespace SigmaModel.SpinActionExpansion

variable {V U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- A pointwise differentiability and norm estimate for an action error. -/
@[expose] def ErrorLe (f : V → ℝ) (x : V) (B : ℝ) : Prop :=
  DifferentiableAt ℝ f x ∧ ‖f x‖ + ‖fderiv ℝ f x‖ ≤ B

namespace ErrorLe

theorem mono {f : V → ℝ} {x : V} {A B : ℝ} (h : ErrorLe f x A) (hle : A ≤ B) :
    ErrorLe f x B :=
  ⟨h.1, h.2.trans hle⟩

theorem add {f g : V → ℝ} {x : V} {A B : ℝ} (hf : ErrorLe f x A) (hg : ErrorLe g x B) :
    ErrorLe (fun z => f z + g z) x (A + B) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  have he := (hf.1.hasFDerivAt.add hg.1.hasFDerivAt).fderiv
  change ‖f x + g x‖ + ‖fderiv ℝ (f + g) x‖ ≤ _
  rw [he]
  linarith only [norm_add_le (f x) (g x), norm_add_le (fderiv ℝ f x) (fderiv ℝ g x), hf.2, hg.2]

theorem smul {f : V → ℝ} {x : V} {A : ℝ} (h : ErrorLe f x A) (s : ℝ) :
    ErrorLe (fun z => s * f z) x (|s| * A) := by
  have hd := h.1.hasFDerivAt.const_smul s
  refine ⟨hd.differentiableAt, ?_⟩
  change ‖s • f x‖ + ‖fderiv ℝ (s • f) x‖ ≤ _
  rw [hd.fderiv, norm_smul, norm_smul, ← mul_add, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left h.2 (abs_nonneg _)

theorem sub {f g : V → ℝ} {x : V} {A B : ℝ} (hf : ErrorLe f x A) (hg : ErrorLe g x B) :
    ErrorLe (fun z => f z - g z) x (A + B) := by
  simpa only [abs_neg, abs_one, one_mul, neg_one_mul, sub_eq_add_neg] using
    hf.add (hg.smul (-1))

theorem sum {ι : Type*} (s : Finset ι) {f : ι → V → ℝ} {x : V} {B : ι → ℝ}
    (h : ∀ i ∈ s, ErrorLe (f i) x (B i)) :
    ErrorLe (fun z => ∑ i ∈ s, f i z) x (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ErrorLe, differentiableAt_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem comp {f : V → ℝ} {x : U} {A : ℝ} (L : U →L[ℝ] V)
    (hL : ‖L‖ ≤ 1) (h : ErrorLe f (L x) A) :
    ErrorLe (f ∘ L) x A := by
  have hd := h.1.hasFDerivAt.comp x L.hasFDerivAt
  refine ⟨hd.differentiableAt, ?_⟩
  change ‖f (L x)‖ + ‖fderiv ℝ (f ∘ L) x‖ ≤ _
  rw [hd.fderiv]
  have hn := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ f (L x)) L
  refine (add_le_add (le_refl ‖f (L x)‖) (hn.trans ?_)).trans h.2
  exact mul_le_of_le_one_right (norm_nonneg _) hL

theorem congr {f g : V → ℝ} {x : V} {B : ℝ}
    (hf : ErrorLe f x B) (hg : g =ᶠ[nhds x] f) : ErrorLe g x B :=
  ⟨hf.1.congr_of_eventuallyEq hg, by
    rw [hg.eq_of_nhds, hg.fderiv.eq_of_nhds]
    exact hf.2⟩

theorem mul {f g : V → ℝ} {x : V} {A B : ℝ} (hf : ErrorLe f x A) (hg : ErrorLe g x B) :
    ErrorLe (fun z => f z * g z) x (A * B) := by
  have hd := hf.1.hasFDerivAt.mul hg.1.hasFDerivAt
  refine ⟨hd.differentiableAt, ?_⟩
  change ‖f x * g x‖ + ‖fderiv ℝ (f * g) x‖ ≤ _
  rw [hd.fderiv, norm_mul]
  have h := norm_add_le (f x • fderiv ℝ g x) (g x • fderiv ℝ f x)
  simp only [norm_smul] at h
  calc
    _ ≤ (‖f x‖ + ‖fderiv ℝ f x‖) * (‖g x‖ + ‖fderiv ℝ g x‖) := by
      nlinarith only [h, mul_nonneg (norm_nonneg (fderiv ℝ f x)) (norm_nonneg (fderiv ℝ g x))]
    _ ≤ A * B := mul_le_mul hf.2 hg.2 (by positivity) ((by positivity : 0 ≤ ‖f x‖ +
      ‖fderiv ℝ f x‖).trans hf.2)

theorem prod {ι : Type*} (s : Finset ι) {f : ι → V → ℝ} {x : V} {B : ι → ℝ}
    (h : ∀ i ∈ s, ErrorLe (f i) x (B i)) :
    ErrorLe (fun z => ∏ i ∈ s, f i z) x (∏ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ErrorLe, differentiableAt_const]
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end ErrorLe

end SigmaModel.SpinActionExpansion
