module

public import Phi44Eps.Proofs.S18A.Stationary.Abstract
public import Phi44Eps.Proofs.S18A.Stationary.Interpolate
import Phi44Eps.Proofs.S18A.Stationary.Laws
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The correlations of the recursion and of the interpolated recursion

Paper `paper/phi44eps.tex`, lines 7770–7812. For a function `F` with the weight `w`, `∑ w ω ≤ W`, the correlations `∫ F · T^j F` and `∫ F(I h) U_j(I h)` differ by a multiple of the relative error `θ` of the interpolation, with a constant
that depends on `j`, on the row sums and on `B W` only (`abs_corr_sub_le`).
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.FrozenLimit

open FrozenDrift

/-- The Cauchy–Schwarz inequality with bounds of the norms. -/
private theorem abs_integral_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ} (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h1 : eLpNorm f 2 P ≤ .ofReal A) (h2 : eLpNorm g 2 P ≤ .ofReal B) : Integrable (fun ω => f ω * g ω) P ∧ |∫ ω, f ω * g ω ∂P| ≤ A * B := by
  have hF : MemLp f 2 P := h1.trans_lt ENNReal.ofReal_lt_top
  have hG : MemLp g 2 P := h2.trans_lt ENNReal.ofReal_lt_top
  have hi : Integrable (fun ω => f ω * g ω) P := hF.integrable_mul hG
  refine ⟨hi, ?_⟩
  have h : ‖∫ ω, f ω * g ω ∂P‖ₑ ≤ .ofReal (A * B) := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [ENNReal.ofReal_mul hA, ← eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable]
    exact (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hf hg).trans (mul_le_mul' h1 h2)
  rw [Real.enorm_eq_ofReal_abs] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA hB)).1 h

variable {X : Type} [Fintype X] [DecidableEq X] {M : (X → ℝ) → X → ℝ} {S : Matrix X X ℝ} {σ : ℝ} {μ : Measure (X → ℝ)} {Z : Type} [Fintype Z]

private theorem interpolate_kernel {b : X → Z → ℝ} (hb : ∀ x z, 0 ≤ b x z) (p : Z → X) (h h' : X → ℝ) (x : X) :
    |interpolate b p h x - interpolate b p h' x| ≤ ∑ y, (∑ z, if p z = y then b x z else 0) * |h y - h' y| := by
  simp only [interpolate, ← Finset.sum_sub_distrib, ← mul_sub, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [abs_mul, abs_of_nonneg (hb x z)]

/-- The weight after the interpolation. -/
theorem hasWeight_interpolate {b : X → Z → ℝ} (hb : ∀ x z, 0 ≤ b x z) {p : Z → X} {ω : X → ℝ} {c : ℝ} (hc : ∀ x, ∑ z, b x z * ω (p z) ≤ c * ω x) {w : X → ℝ} {F : (X → ℝ) → ℝ} (hF : HasWeight w F) :
    ∃ w', HasWeight w' (fun h => F (interpolate b p h)) ∧ ∑ x, w' x * ω x ≤ c * ∑ x, w x * ω x := by
  refine ⟨_, hF.comp_kernel (fun x y => Finset.sum_nonneg fun z _ => ?_) (interpolate_kernel hb p), moment_comp_le hF.nonneg fun x => ?_⟩
  · split_ifs
    exacts [hb x z, le_rfl]
  · refine le_trans (le_of_eq ?_) (hc x)
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The norm of an iterated step. -/
private theorem eLpNorm_iterate_le (hM : Continuous M) [IsProbabilityMeasure μ] {F : (X → ℝ) → ℝ} (hc : ∀ m, Continuous ((step M S σ)^[m] F)) (m i : ℕ) :
    eLpNorm ((step M S σ)^[m] F) 2 ((nextLaw M S σ)^[i] μ) ≤ eLpNorm F 2 ((nextLaw M S σ)^[i + m] μ) := by
  induction m generalizing i with
  | zero => exact le_rfl
  | succ m ih =>
    have := isProbabilityMeasure_iterate (S := S) (σ := σ) (ν := μ) hM i
    have h1 := hc (m + 1)
    rw [Function.iterate_succ_apply'] at h1 ⊢
    refine (eLpNorm_step_le hM (hc m) h1).trans ?_
    rw [← Function.iterate_succ_apply' (nextLaw M S σ)]
    exact (ih (i + 1)).trans_eq (by rw [add_assoc, add_comm 1 m])

/-- **The correlation of the recursion is close to that of the interpolated recursion.** -/
theorem abs_corr_sub_le (hM : Continuous M) (hσ : 0 ≤ σ) [IsProbabilityMeasure μ] {A : X → X → ℝ} {ω : X → ℝ} {a c B W θ : ℝ} (hA : ∀ x y, 0 ≤ A x y) (hω : ∀ x, 1 ≤ ω x) (ha : 0 ≤ a) (hc1 : 1 ≤ c)
    (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hrow : ∀ x, ∑ y, A x y * ω y ≤ a * ω x) (hML : ∀ h h' x, |M h x - M h' x| ≤ ∑ y, A x y * |h y - h' y|) {b : X → Z → ℝ} (hb : ∀ x z, 0 ≤ b x z) {p : Z → X}
    (hc : ∀ x, ∑ z, b x z * ω (p z) ≤ c * ω x) {w : X → ℝ} {F : (X → ℝ) → ℝ} (hF : HasWeight w F) (hF0 : F 0 = 0) (hW : ∑ x, w x * ω x ≤ W) (j : ℕ)
    (hs : ∀ i ≤ j, ∀ x, eLpNorm (fun h : X → ℝ => h x) 2 ((nextLaw M S σ)^[i] μ) ≤ .ofReal B)
    (hI : ∀ i ≤ j, ∀ x, eLpNorm (fun h : X → ℝ => h x - interpolate b p h x) 2 ((nextLaw M S σ)^[i] μ) ≤ .ofReal (θ * ω x)) :
    |∫ h, F h * (step M S σ)^[j] F h ∂μ - ∫ h, F (interpolate b p h) * interp M S σ (interpolate b p) F j (interpolate b p h) ∂μ| ≤
      ((j + 1) * (θ * (((1 + a) * c) ^ j * W))) * (2 * (B * W) + (j + 1) * (θ * (((1 + a) * c) ^ j * W))) := by
  have hω0 (x : X) : 0 ≤ ω x := zero_le_one.trans (hω x)
  have hW0 : 0 ≤ W := (Finset.sum_nonneg fun x _ => mul_nonneg (hF.nonneg x) (hω0 x)).trans hW
  set Q := (1 + a) * c with hQ
  have hQ1 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le (by linarith only [ha]) hc1
  have haQ : 1 + a ≤ Q := le_mul_of_one_le_right (by linarith only [ha]) hc1
  have hQ0 : 0 ≤ Q := by linarith only [hQ1]
  -- the weights
  have w1 : ∀ m, ∃ w', HasWeight w' ((step M S σ)^[m] F) := fun m => by
    induction m with
    | zero => exact ⟨w, hF⟩
    | succ m ih =>
      obtain ⟨w', h⟩ := ih
      obtain ⟨w'', h', -⟩ := hasWeight_step (S := S) h hA hω0 ha hrow hML hσ
      rw [Function.iterate_succ_apply']
      exact ⟨w'', h'⟩
  have w2 : ∀ m, ∃ w', HasWeight w' (interp M S σ (interpolate b p) F m) ∧ ∑ x, w' x * ω x ≤ Q ^ m * W := fun m => by
    induction m with
    | zero => exact ⟨w, hF, by simpa using hW⟩
    | succ m ih =>
      obtain ⟨w', h, h1⟩ := ih
      obtain ⟨w₁, h₁, h2⟩ := hasWeight_interpolate hb hc h
      obtain ⟨w'', h', h3⟩ := hasWeight_step (S := S) h₁ hA hω0 ha hrow hML hσ
      refine ⟨w'', h', h3.trans ((mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith only [hc1]))) (by linarith only [ha])).trans_eq ?_)⟩
      rw [pow_succ, hQ]
      ring
  have w3 (m : ℕ) : ∃ w', HasWeight w' fun h => interp M S σ (interpolate b p) F m (interpolate b p h) := by
    obtain ⟨w', h, -⟩ := w2 m
    obtain ⟨w₁, h₁, -⟩ := hasWeight_interpolate hb hc h
    exact ⟨w₁, h₁⟩
  have hmI : Measurable (interpolate b p) := by
    unfold interpolate
    fun_prop
  set η := θ * (Q ^ j * W) with hη
  have hη0 : 0 ≤ η := by positivity
  have hUI (m i : ℕ) (h : m + i ≤ j) : eLpNorm (fun h => interp M S σ (interpolate b p) F m h - interp M S σ (interpolate b p) F m (interpolate b p h)) 2 ((nextLaw M S σ)^[i] μ) ≤ .ofReal η := by
    obtain ⟨w', h1, h2⟩ := w2 m
    exact eLpNorm_sub_le h1 measurable_id hmI hθ hω0 (hI i (by omega)) (h2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hQ1 (by omega)) hW0))
  have hFn (i : ℕ) (hi : i ≤ j) : eLpNorm F 2 ((nextLaw M S σ)^[i] μ) ≤ .ofReal (B * W) := by
    have h := eLpNorm_sub_le (P := (nextLaw M S σ)^[i] μ) (φ := id) (ψ := fun _ => 0) (ω := fun _ => 1) (θ := B) (W := W) hF measurable_id measurable_const hB (fun _ => zero_le_one)
      (fun x => by simpa using hs i hi x) ((Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hω x) (hF.nonneg x)).trans hW)
    simpa only [hF0, sub_zero, id] using h
  -- the four functions
  obtain ⟨w₁, h₁⟩ := w1 j
  obtain ⟨w₂, h₂, -⟩ := w2 j
  obtain ⟨w₃, h₃⟩ := w3 j
  obtain ⟨w₀, h₀⟩ := w3 0
  have hTn : eLpNorm ((step M S σ)^[j] F) 2 μ ≤ .ofReal (B * W) := by
    have h := eLpNorm_iterate_le (S := S) (σ := σ) (μ := μ) hM (fun m => (w1 m).choose_spec.continuous) j 0
    rw [zero_add] at h
    exact h.trans (hFn j le_rfl)
  have hd1 : eLpNorm (fun h => (step M S σ)^[j] F h - interp M S σ (interpolate b p) F j (interpolate b p h)) 2 μ ≤ .ofReal ((j + 1) * η) := by
    have h := eLpNorm_iterate_sub_interp_le (S := S) (σ := σ) (μ := μ) hM w1 (fun m => ⟨_, (w2 m).choose_spec.1⟩) w3 hUI j 0 le_rfl
    have e : (fun h => (step M S σ)^[j] F h - interp M S σ (interpolate b p) F j (interpolate b p h)) =
        (fun h => (step M S σ)^[j] F h - interp M S σ (interpolate b p) F j h) + fun h => interp M S σ (interpolate b p) F j h - interp M S σ (interpolate b p) F j (interpolate b p h) := by
      funext h
      simp
    rw [e]
    refine (eLpNorm_add_le one_le_two).trans ((add_le_add h (hUI j 0 le_rfl)).trans_eq ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg j), ← ENNReal.ofReal_add (by positivity) hη0]
    congr 1
    ring
  have hd0 : eLpNorm (fun h => F h - F (interpolate b p h)) 2 μ ≤ .ofReal η := hUI 0 0 (Nat.zero_le j)
  have hUn : eLpNorm (fun h => interp M S σ (interpolate b p) F j (interpolate b p h)) 2 μ ≤ .ofReal (B * W + (j + 1) * η) := by
    have e : (fun h => interp M S σ (interpolate b p) F j (interpolate b p h)) =
        (step M S σ)^[j] F - fun h => (step M S σ)^[j] F h - interp M S σ (interpolate b p) F j (interpolate b p h) := by
      funext h
      simp
    rw [e]
    refine (MeasureTheory.eLpNorm_sub_le one_le_two).trans ((add_le_add hTn hd1).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hBW : 0 ≤ B * W := mul_nonneg hB hW0
  have hj : 0 ≤ ((j : ℝ) + 1) * η := by positivity
  have c3 : AEStronglyMeasurable (fun h => interp M S σ (interpolate b p) F j (interpolate b p h)) μ := h₃.continuous.aestronglyMeasurable
  have hF2 : eLpNorm F 2 μ ≤ .ofReal (B * W) := hFn 0 (Nat.zero_le j)
  obtain ⟨i1, k1⟩ := abs_integral_mul_le (P := μ) (f := F) (g := fun h => (step M S σ)^[j] F h - interp M S σ (interpolate b p) F j (interpolate b p h)) hF.continuous.aestronglyMeasurable (h₁.continuous.sub h₃.continuous).aestronglyMeasurable
    hBW hj hF2 hd1
  obtain ⟨i2, k2⟩ := abs_integral_mul_le (P := μ) (f := fun h => F h - F (interpolate b p h)) (hF.continuous.sub h₀.continuous).aestronglyMeasurable c3 hη0 (add_nonneg hBW hj) hd0 hUn
  obtain ⟨i3, -⟩ := abs_integral_mul_le (P := μ) hF.continuous.aestronglyMeasurable h₁.continuous.aestronglyMeasurable hBW hBW hF2 hTn
  have e : ∫ h, F h * (step M S σ)^[j] F h ∂μ - ∫ h, F (interpolate b p h) * interp M S σ (interpolate b p) F j (interpolate b p h) ∂μ =
      (∫ h, F h * ((step M S σ)^[j] F h - interp M S σ (interpolate b p) F j (interpolate b p h)) ∂μ) +
        ∫ h, (F h - F (interpolate b p h)) * interp M S σ (interpolate b p) F j (interpolate b p h) ∂μ := by
    have i4 : Integrable (fun h => F (interpolate b p h) * interp M S σ (interpolate b p) F j (interpolate b p h)) μ := by
      refine ((i3.sub i1).sub i2).congr (ae_of_all _ fun h => ?_)
      simp only [Pi.sub_apply]
      ring
    rw [← integral_add i1 i2, ← integral_sub i3 i4]
    exact integral_congr_ae (ae_of_all _ fun h => by ring)
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add k1 k2).trans ?_)
  have h5 : η ≤ (j + 1) * η := le_mul_of_one_le_left hη0 (by linarith only [Nat.cast_nonneg (α := ℝ) j])
  have h6 := mul_le_mul_of_nonneg_right h5 (add_nonneg hBW hj)
  linarith only [h6]

end Phi44Eps.Proofs.FrozenLimit
