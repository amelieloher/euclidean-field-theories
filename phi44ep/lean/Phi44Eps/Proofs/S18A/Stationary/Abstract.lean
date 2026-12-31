module

public import Phi44Eps.Proofs.S18A.Stationary.Weight
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Basic

/-!
# The recursion with a frozen drift and its interpolation: the comparison in `L²`

Paper `paper/phi44eps.tex`, lines 7770–7812 (Steps 2 to 4 of the proof of Proposition 18.2). The proof here does not use a space of continuous functions: the recursion is compared with the one in which the field is replaced after every step
by a function `I h` of finitely many of its values. If `h - I h` is small in `L²` at every site, relative to a weight `ω`, then the correlations of the two recursions are close (`abs_corr_sub_le`).

* `move`, `nextLaw`: one step of the recursion and the law of the field after it.
* `eLpNorm_step_le`: the step is a contraction from `L²` of the next law to `L²` of the law.
* `interp`: the interpolated recursion `U₀ = F`, `U_{m+1} = T(U_m ∘ I)`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.FrozenLimit

open FrozenDrift

variable {X : Type} [Fintype X]

/-! ### One step -/

variable [DecidableEq X]

/-- One step of the recursion with the drift `-h + M(h)` from the field `h` with the noise `z`. -/
@[expose] noncomputable def move (M : (X → ℝ) → X → ℝ) (σ : ℝ) (h z : X → ℝ) : X → ℝ := Real.exp (-σ) • h + (1 - Real.exp (-σ)) • M h + √(1 - Real.exp (-2 * σ)) • z

/-- The law of the field after one step. -/
@[expose] noncomputable def nextLaw (M : (X → ℝ) → X → ℝ) (S : Matrix X X ℝ) (σ : ℝ) (ν : Measure (X → ℝ)) : Measure (X → ℝ) := (ν.prod (centredGaussian S)).map fun p => move M σ p.1 p.2

variable {M : (X → ℝ) → X → ℝ} {S : Matrix X X ℝ} {σ : ℝ} {ν : Measure (X → ℝ)}

theorem step_eq (F : (X → ℝ) → ℝ) (h : X → ℝ) : step M S σ F h = ∫ z, F (move M σ h z) ∂centredGaussian S := rfl

omit [DecidableEq X] in
theorem measurable_move (hM : Continuous M) : Measurable fun p : (X → ℝ) × (X → ℝ) => move M σ p.1 p.2 := by
  unfold move
  exact (by fun_prop : Continuous _).measurable

theorem isProbabilityMeasure_nextLaw (hM : Continuous M) [IsProbabilityMeasure ν] : IsProbabilityMeasure (nextLaw M S σ ν) := by
  have := (ObsEnergy.isGaussian_centredGaussian S).toIsProbabilityMeasure
  exact (Measure.isProbabilityMeasure_map_iff (measurable_move hM).aemeasurable).2 inferInstance

/-- The step is a contraction from `L²` of the next law to `L²` of the law. -/
theorem eLpNorm_step_le (hM : Continuous M) [SFinite ν] {F : (X → ℝ) → ℝ} (hF : Continuous F) (hF' : Continuous (step M S σ F)) : eLpNorm (step M S σ F) 2 ν ≤ eLpNorm F 2 (nextLaw M S σ ν) := by
  have hγ := (ObsEnergy.isGaussian_centredGaussian S).toIsProbabilityMeasure
  have hm := measurable_move (σ := σ) hM
  have e {Ω : Type _} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ) (hf : AEStronglyMeasurable f P) : eLpNorm f 2 P ^ (2 : ℝ) = ∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂P := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := P) (p := 2) two_ne_zero hf
  refine (ENNReal.rpow_le_rpow_iff (z := 2) two_pos).1 ?_
  rw [e _ _ hF'.aestronglyMeasurable, e _ _ hF.aestronglyMeasurable, nextLaw, lintegral_map (by fun_prop) hm, lintegral_prod _ (by fun_prop)]
  refine lintegral_mono fun h => ?_
  have hz : AEStronglyMeasurable (fun z => F (move M σ h z)) (centredGaussian S) := (hF.measurable.comp (hm.comp measurable_prodMk_left)).aestronglyMeasurable
  rw [← e _ _ hz, step_eq]
  refine ENNReal.rpow_le_rpow ?_ zero_le_two
  calc ‖∫ z, F (move M σ h z) ∂centredGaussian S‖ₑ ≤ ∫⁻ z, ‖F (move M σ h z)‖ₑ ∂centredGaussian S := enorm_integral_le_lintegral_enorm _
    _ = eLpNorm (fun z => F (move M σ h z)) 1 (centredGaussian S) := (eLpNorm_one_eq_lintegral_enorm hz).symm
    _ ≤ _ := eLpNorm_le_eLpNorm_of_exponent_le one_le_two

/-- The weight of a function after one step. -/
theorem hasWeight_step {w ω : X → ℝ} {F : (X → ℝ) → ℝ} (hF : HasWeight w F) {A : X → X → ℝ} {a : ℝ} (hA : ∀ x y, 0 ≤ A x y) (hω : ∀ x, 0 ≤ ω x) (ha : 0 ≤ a) (hrow : ∀ x, ∑ y, A x y * ω y ≤ a * ω x)
    (hM : ∀ h h' x, |M h x - M h' x| ≤ ∑ y, A x y * |h y - h' y|) (hσ : 0 ≤ σ) : ∃ w', HasWeight w' (step M S σ F) ∧ ∑ x, w' x * ω x ≤ (1 + a) * ∑ x, w x * ω x := by
  have hγ := (ObsEnergy.isGaussian_centredGaussian S).toIsProbabilityMeasure
  set q := Real.exp (-σ) with hq
  have he0 : 0 ≤ q := (Real.exp_pos _).le
  have he1 : q ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hσ)
  let A' : X → X → ℝ := fun x y => (if x = y then q else 0) + (1 - q) * A x y
  have hA' (x y : X) : 0 ≤ A' x y := add_nonneg (by split_ifs <;> simp [he0]) (mul_nonneg (sub_nonneg.2 he1) (hA x y))
  have hz (z : X → ℝ) := hF.comp_kernel hA' (Φ := fun h => move M σ h z) fun h h' x => by
    have e : move M σ h z x - move M σ h' z x = q * (h x - h' x) + (1 - q) * (M h x - M h' x) := by
      simp only [move, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg he0, abs_of_nonneg (sub_nonneg.2 he1)]
    simp only [A', add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc, ← Finset.mul_sum]
    linarith only [mul_le_mul_of_nonneg_left (hM h h' x) (sub_nonneg.2 he1)]
  refine ⟨_, ⟨(hz 0).nonneg, fun h h' => ?_⟩, moment_comp_le hF.nonneg fun x => ?_⟩
  · have hi (h : X → ℝ) := (hF.memLp_gaussian S (q • h + (1 - q) • M h) (√(1 - Real.exp (-2 * σ)))).integrable one_le_two
    rw [step_eq, step_eq]
    unfold move
    rw [← integral_sub (hi h) (hi h'), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (μ := centredGaussian S) (ae_of_all _ fun z => (hz z).le h h')).trans_eq (by rw [probReal_univ, mul_one])
  · simp only [A', add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (hrow x) (sub_nonneg.2 he1)
    have h2 := mul_nonneg ha (hω x)
    have h3 := mul_nonneg he0 h2
    have h4 := mul_le_mul_of_nonneg_right he1 (hω x)
    linarith only [h1, h3, h4]

/-! ### The interpolated recursion -/

/-- The recursion in which the field is replaced by `I h` after every step: `U₀ = F` and `U_{m+1} = T(U_m ∘ I)`. -/
@[expose] noncomputable def interp (M : (X → ℝ) → X → ℝ) (S : Matrix X X ℝ) (σ : ℝ) (I : (X → ℝ) → X → ℝ) (F : (X → ℝ) → ℝ) : ℕ → (X → ℝ) → ℝ
  | 0 => F
  | m + 1 => step M S σ fun h => interp M S σ I F m (I h)

/-- **The comparison** of the recursion with the interpolated one, in `L²` of the law of the field after `i` steps. -/
theorem eLpNorm_iterate_sub_interp_le (hM : Continuous M) {μ : Measure (X → ℝ)} [IsProbabilityMeasure μ] {I : (X → ℝ) → X → ℝ} {F : (X → ℝ) → ℝ} {j : ℕ} {η : ℝ≥0∞}
    (hw : ∀ m, ∃ w, HasWeight w ((step M S σ)^[m] F)) (hw' : ∀ m, ∃ w, HasWeight w (interp M S σ I F m)) (hw'' : ∀ m, ∃ w, HasWeight w fun h => interp M S σ I F m (I h))
    (hη : ∀ m i, m + i ≤ j → eLpNorm (fun h => interp M S σ I F m h - interp M S σ I F m (I h)) 2 ((nextLaw M S σ)^[i] μ) ≤ η) :
    ∀ m i, m + i ≤ j → eLpNorm (fun h => (step M S σ)^[m] F h - interp M S σ I F m h) 2 ((nextLaw M S σ)^[i] μ) ≤ m * η := by
  have hP (i : ℕ) : IsProbabilityMeasure ((nextLaw M S σ)^[i] μ) := by
    induction i with
    | zero => assumption
    | succ i ih => rw [Function.iterate_succ_apply']; exact isProbabilityMeasure_nextLaw hM
  intro m
  induction m with
  | zero => intro i _; simp [interp]
  | succ m ih =>
    intro i hi
    have hγ := (ObsEnergy.isGaussian_centredGaussian S).toIsProbabilityMeasure
    obtain ⟨w₁, h₁⟩ := hw m
    obtain ⟨w₂, h₂⟩ := hw' m
    obtain ⟨w₃, h₃⟩ := hw'' m
    have hc : Continuous fun h => (step M S σ)^[m] F h - interp M S σ I F m (I h) := h₁.continuous.sub h₃.continuous
    have e : (fun h => (step M S σ)^[m + 1] F h - interp M S σ I F (m + 1) h) = step M S σ fun h => (step M S σ)^[m] F h - interp M S σ I F m (I h) := by
      funext h
      have i1 := (h₁.memLp_gaussian S (Real.exp (-σ) • h + (1 - Real.exp (-σ)) • M h) (√(1 - Real.exp (-2 * σ)))).integrable one_le_two
      have i2 := (h₃.memLp_gaussian S (Real.exp (-σ) • h + (1 - Real.exp (-σ)) • M h) (√(1 - Real.exp (-2 * σ)))).integrable one_le_two
      rw [Function.iterate_succ_apply', interp]
      exact (integral_sub i1 i2).symm
    have := hP i
    obtain ⟨w₄, h₄⟩ := hw (m + 1)
    obtain ⟨w₅, h₅⟩ := hw' (m + 1)
    rw [e]
    refine (eLpNorm_step_le hM hc (e ▸ h₄.continuous.sub h₅.continuous)).trans ?_
    have e2 : nextLaw M S σ ((nextLaw M S σ)^[i] μ) = (nextLaw M S σ)^[i + 1] μ := (Function.iterate_succ_apply' _ _ _).symm
    have e3 : (fun h => (step M S σ)^[m] F h - interp M S σ I F m (I h)) =
        (fun h => (step M S σ)^[m] F h - interp M S σ I F m h) + fun h => interp M S σ I F m h - interp M S σ I F m (I h) := by
      funext h
      simp
    rw [e2, e3]
    refine (eLpNorm_add_le one_le_two).trans ?_
    refine (add_le_add (ih (i + 1) (by omega)) (hη m (i + 1) (by omega))).trans_eq ?_
    push_cast
    ring

end Phi44Eps.Proofs.FrozenLimit
