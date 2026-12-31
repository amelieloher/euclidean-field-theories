module

public import Phi44Eps.Defs.S5.Volume
public import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.S5.Field.Monotone
import Phi44Eps.Proofs.S5.Field.Derivatives
import Phi44Eps.Proofs.S5.FieldCovariance.Covariance
import Phi44Eps.Proofs.S5.FieldCovariance.Exponential
import Phi44Eps.Proofs.S5.FieldCovariance.Lipschitz
import Phi44Eps.Proofs.S5.FreeState.Volume
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Sources.Laplace
import Phi44Eps.Proofs.S5.Sources.Pair
import Phi44Eps.Proofs.S5.ThirdCumulant.Bound
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Free laws in finite sets with a source

Paper `paper/phi44eps.tex`, lines 907–956 and 1058–1060. Lemmas 5.5 and 5.6 for the free law in a finite set `Λ ⊆ ℤ³`, as a law of fields on `ℤ³`, and the influence of the source on the
mean of a Lipschitz function: `d/dr E_{h+rf}[F] = cov_{h+rf}(F, ⟨f,φ⟩)`, which parts (iii) and (ii) of Lemma 5.5 bound by `⟨ℓ, G(0)|f|⟩`.

* `abs_integral_sub_le`: the influence in a finite ferromagnet.
* `boxLaw_positivelyCorrelated`, `fieldCov_boxLaw_nonneg`, `fieldCov_boxLaw_le`, `boxLaw_lipschitz`, `boxLaw_subgaussian`, `boxLaw_third`: the lemmas for `boxLaw`.
* `abs_integral_boxLaw_sub_le`, `abs_log_laplace_boxLaw_sub_le`: the influence for `boxLaw`.
-/

public section

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.GrowingSource

/-! ### Finite ferromagnets -/

/-- **The influence of the source** on the mean of a Lipschitz function, in a finite ferromagnet. -/
theorem abs_integral_sub_le {X : Type} [Fintype X] {g : ℝ≥0∞} {b : ℝ} (hgb : IsFerroParam g b) {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) (h h' : X → ℝ)
    {F : (X → ℝ) → ℝ} {l : X → ℝ} (hF : ∀ φ φ', |F φ - F φ'| ≤ ∑ x, l x * |φ x - φ' x|) :
    |∫ φ, F φ ∂ferroLaw g b J h - ∫ φ, F φ ∂ferroLaw g b J h'| ≤ ∑ x, ∑ z, l x * pairMoment (ferroLaw g b J 0) x z * |h z - h' z| := by
  classical
  have hl (x : X) : 0 ≤ l x := by
    have h1 := (abs_nonneg _).trans (hF (Pi.single x 1) 0)
    rwa [sum_eq_single x (fun y _ hy => by simp [Pi.single_eq_of_ne hy]) (by simp), Pi.single_eq_same, Pi.zero_apply, sub_zero, abs_one, mul_one] at h1
  have hloc := isLocal_of_lipschitz hF
  set f : X → ℝ := h - h' with hf
  have hder (r : ℝ) : HasDerivAt (fun u : ℝ => ∫ φ, F φ ∂ferroLaw g b J (h' + u • f)) (cov[F, linearSum univ f; ferroLaw g b J (h' + r • f)]) r := by
    have h1 := hasDerivAt_integral_field hgb J (h' + r • f) f hloc.continuous hloc.expBounded
    rw [← sub_self r] at h1
    have h2 := h1.comp_sub_const r r
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    simp only [add_assoc, ← add_smul, add_sub_cancel]
  have hbd (r : ℝ) : ‖cov[F, linearSum univ f; ferroLaw g b J (h' + r • f)]‖ ≤ ∑ x, ∑ z, l x * pairMoment (ferroLaw g b J 0) x z * |f z| := by
    refine ((arbitraryFieldLipschitz X g b J (h' + r • f) hgb hJ).2 univ F _ l (fun x => |f x|) hF (lipschitz_linearSum univ f)).2.2.trans ?_
    refine sum_le_sum fun x _ => sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (hl x)) (abs_nonneg _)
    exact ((arbitraryFieldCovariance X g b J (h' + r • f) hgb hJ).2.2 x z).2
  have key := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (fun r _ => (hder r).hasDerivWithinAt) (fun r _ => hbd r)
    (Set.mem_univ 0) (Set.mem_univ 1)
  have e : h' + (h - h') = h := add_sub_cancel h' h
  simpa only [one_smul, zero_smul, add_zero, e, sub_zero, norm_one, mul_one, Real.norm_eq_abs, hf, Pi.sub_apply] using key

/-! ### The free law in a finite set as a law of fields -/

section Box

variable {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ} {Λ s : Finset Site}

private theorem sum_sub (hs : s ⊆ Λ) (u : Site → ℝ) : ∑ y ∈ s.subtype (· ∈ Λ), u y = ∑ x ∈ s, u x := by
  rw [sum_subtype_eq_sum_filter, filter_true_of_mem fun x hx => hs hx]

open Classical in
private theorem sum_ite_mem (s : Finset Site) (u : Λ → ℝ) : ∑ y : Λ, (if (y : Site) ∈ s then u y else 0) = ∑ y ∈ s.subtype (· ∈ Λ), u y := by
  rw [← sum_filter]
  exact sum_congr (by ext y; simp) fun _ _ => rfl

private theorem extendZero_coe (φ : Λ → ℝ) (y : Λ) : extendZero Λ φ y = φ y := by simp [extendZero]

private theorem monotone_extendZero : Monotone (extendZero Λ) := fun φ ψ h x => by
  by_cases hx : x ∈ Λ
  · simpa only [extendZero, hx, dite_true] using h ⟨x, hx⟩
  · simp only [extendZero, hx, dite_false, le_refl]

private theorem linearSum_extendZero (hs : s ⊆ Λ) (f : Site → ℝ) (φ : Λ → ℝ) :
    linearSum s f (extendZero Λ φ) = linearSum (s.subtype (· ∈ Λ)) (fun y => f y) φ := by
  rw [linearSum, linearSum, ← sum_sub hs]
  exact sum_congr rfl fun y _ => by rw [extendZero_coe]

private theorem lipschitz_extendZero (hs : s ⊆ Λ) {F : Field → ℝ} {l : Field} (hF : ∀ φ φ', |F φ - F φ'| ≤ ∑ x ∈ s, l x * |φ x - φ' x|) (φ φ' : Λ → ℝ) :
    |F (extendZero Λ φ) - F (extendZero Λ φ')| ≤ ∑ y ∈ s.subtype (· ∈ Λ), l y * |φ y - φ' y| := by
  refine (hF _ _).trans_eq ?_
  rw [← sum_sub hs]
  exact sum_congr rfl fun y _ => by rw [extendZero_coe, extendZero_coe]

private theorem covariance_boxLaw (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (Λ : Finset Site) (h : Field) {F G : Field → ℝ} (hF : Measurable F) (hG : Measurable G) :
    cov[F, G; boxLaw g b J Λ h] = cov[fun φ => F (extendZero Λ φ), fun φ => G (extendZero Λ φ); ferroLaw g b (kernelMatrix J Λ) fun x => h x] :=
  covariance_map_fun hF.aestronglyMeasurable hG.aestronglyMeasurable (measurable_extendZero Λ).aemeasurable

private theorem fieldCov_boxLaw (h : Field) (x y : Λ) :
    fieldCov (boxLaw g b J Λ h) x y = fieldCov (ferroLaw g b (kernelMatrix J Λ) fun x => h x) x y := by
  rw [fieldCov, covariance_boxLaw g b J Λ h (measurable_pi_apply _) (measurable_pi_apply _)]
  simp only [extendZero_coe]
  rfl

private theorem fieldMean_boxLaw (h : Field) (x : Λ) : fieldMean (boxLaw g b J Λ h) x = fieldMean (ferroLaw g b (kernelMatrix J Λ) fun x => h x) x := by
  rw [fieldMean, FreeState.integral_boxLaw g b J Λ h (measurable_pi_apply _)]
  simp only [extendZero_coe]
  rfl

private theorem absQuadratic_boxLaw (hs : s ⊆ Λ) (f : Field) :
    absQuadratic (ferroLaw g b (kernelMatrix J Λ) 0) (s.subtype (· ∈ Λ)) (fun y => f y) = absQuadratic (boxLaw g b J Λ 0) s f := by
  rw [absQuadratic, absQuadratic, ← sum_sub hs]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_sub hs]
  exact sum_congr rfl fun y _ => by rw [Sources.pairMoment_boxLaw_of_mem g b J x.2 y.2]

/-- Lemma 5.5(i) for the free law in `Λ`. -/
theorem boxLaw_positivelyCorrelated (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (Λ : Finset Site) (h : Field) :
    PositivelyCorrelated (boxLaw g b J Λ h) := by
  intro s F G _ _ cF cG mF mG lF lG
  have hE := (measurable_extendZero Λ).aemeasurable (μ := ferroLaw g b (kernelMatrix J Λ) fun x => h x)
  rw [covariance_boxLaw g b J Λ h cF.measurable cG.measurable]
  exact (arbitraryFieldMonotone Λ g b (kernelMatrix J Λ) (fun x => h x) hgb (isFerromagnetic_kernelMatrix hJ Λ)).2 univ _ _ (dependsOnSpins_univ _)
    (dependsOnSpins_univ _) (cF.comp (continuous_extendZero Λ)) (cG.comp (continuous_extendZero Λ)) (mF.comp monotone_extendZero) (mG.comp monotone_extendZero)
    ((memLp_map_measure_iff cF.measurable.aestronglyMeasurable hE).1 lF) ((memLp_map_measure_iff cG.measurable.aestronglyMeasurable hE).1 lG)

/-- Lemma 5.5(ii) for the free law in `Λ`, at sites of `Λ`. -/
theorem fieldCov_boxLaw_mem (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (h : Field) {x y : Site} (hx : x ∈ Λ) (hy : y ∈ Λ) :
    0 ≤ fieldCov (boxLaw g b J Λ h) x y ∧ fieldCov (boxLaw g b J Λ h) x y ≤ pairMoment (freeState g b J 0) x y := by
  have key := (arbitraryFieldCovariance Λ g b (kernelMatrix J Λ) (fun x => h x) hgb (isFerromagnetic_kernelMatrix hJ Λ)).2.2 ⟨x, hx⟩ ⟨y, hy⟩
  rw [← fieldCov_boxLaw, ← Sources.pairMoment_boxLaw_of_mem g b J hx hy] at key
  exact ⟨key.1, key.2.trans (Sources.pairMoment_boxLaw_le hgb hJ Λ x y)⟩

/-- Lemma 5.5(iii) for the free law in `Λ`. -/
theorem boxLaw_lipschitz (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (hs : s ⊆ Λ) (h : Field) {F G : Field → ℝ} {k l : Field}
    (hF : ∀ φ φ', |F φ - F φ'| ≤ ∑ x ∈ s, k x * |φ x - φ' x|) (hG : ∀ φ φ', |G φ - G φ'| ≤ ∑ x ∈ s, l x * |φ x - φ' x|) :
    |cov[F, G; boxLaw g b J Λ h]| ≤ ∑ x ∈ s, ∑ y ∈ s, k x * fieldCov (boxLaw g b J Λ h) x y * l y := by
  have key := ((arbitraryFieldLipschitz Λ g b (kernelMatrix J Λ) (fun x => h x) hgb (isFerromagnetic_kernelMatrix hJ Λ)).2 (s.subtype (· ∈ Λ)) _ _ _ _
    (lipschitz_extendZero hs hF) (lipschitz_extendZero hs hG)).2.2
  rw [covariance_boxLaw g b J Λ h (isLocal_of_lipschitz hF).continuous.measurable (isLocal_of_lipschitz hG).continuous.measurable]
  refine key.trans_eq ?_
  rw [← sum_sub hs]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_sub hs]
  exact sum_congr rfl fun y _ => by rw [fieldCov_boxLaw]

/-- Lemma 5.5(iv) for the free law in `Λ`. -/
theorem boxLaw_subgaussian (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (hs : s ⊆ Λ) (h f : Field) :
    ∫ φ, Real.exp (∑ x ∈ s, f x * (φ x - fieldMean (boxLaw g b J Λ h) x)) ∂boxLaw g b J Λ h ≤ Real.exp (absQuadratic (boxLaw g b J Λ 0) s f / 2) := by
  have key := (arbitraryFieldExponential Λ g b (kernelMatrix J Λ) (fun x => h x) hgb (isFerromagnetic_kernelMatrix hJ Λ)).2.2 (s.subtype (· ∈ Λ)) fun y => f y
  rw [absQuadratic_boxLaw hs] at key
  rw [FreeState.integral_boxLaw g b J Λ h (by fun_prop)]
  refine (integral_congr_ae (ae_of_all _ fun φ => congrArg Real.exp ?_)).trans_le key
  rw [← sum_sub hs]
  exact sum_congr rfl fun y _ => by rw [extendZero_coe, fieldMean_boxLaw]

/-- Lemma 5.6 for the free law in `Λ`. -/
theorem boxLaw_third (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (hs : s ⊆ Λ) (h : Field) {f₁ f₂ f₃ : Field} (h₁ : ∀ x, 0 ≤ f₁ x) (h₂ : ∀ x, 0 ≤ f₂ x)
    (h₃ : ∀ x, 0 ≤ f₃ x) :
    |jointCumulant (boxLaw g b J Λ h) ![linearSum s f₁, linearSum s f₂, linearSum s f₃]| ≤
      2 * Real.exp ((∑ x ∈ s, ∑ y ∈ s, (f₁ x + f₂ x) * pairMoment (boxLaw g b J Λ 0) x y * (f₁ y + f₂ y)) / 2) *
        ∑ x ∈ s, ∑ y ∈ s, f₃ x * pairMoment (boxLaw g b J Λ 0) x y * (f₁ y + f₂ y) := by
  have key := (thirdCumulantInField Λ g b (kernelMatrix J Λ) (fun x => h x) hgb (isFerromagnetic_kernelMatrix hJ Λ)).2.2 (s.subtype (· ∈ Λ)) (fun y => f₁ y)
    (fun y => f₂ y) (fun y => f₃ y) (fun y => h₁ y) (fun y => h₂ y) fun y => h₃ y
  have e (u v : Field) : ∑ x ∈ s, ∑ y ∈ s, u x * pairMoment (boxLaw g b J Λ 0) x y * v y =
      ∑ x ∈ s.subtype (· ∈ Λ), ∑ y ∈ s.subtype (· ∈ Λ), u x * pairMoment (ferroLaw g b (kernelMatrix J Λ) 0) x y * v y := by
    rw [← sum_sub hs]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_sub hs]
    exact sum_congr rfl fun y _ => by rw [Sources.pairMoment_boxLaw_of_mem g b J x.2 y.2]
  have hL (i : Fin 3) : IsLocal (![linearSum s f₁, linearSum s f₂, linearSum s f₃] i) := by fin_cases i <;> exact isLocal_linearSum _ _
  have hE (i : Fin 3) (φ : Λ → ℝ) : ![linearSum s f₁, linearSum s f₂, linearSum s f₃] i (extendZero Λ φ) =
      ![linearSum (s.subtype (· ∈ Λ)) fun y => f₁ y, linearSum (s.subtype (· ∈ Λ)) fun y => f₂ y, linearSum (s.subtype (· ∈ Λ)) fun y => f₃ y] i φ := by
    fin_cases i <;> exact linearSum_extendZero hs _ φ
  have hc : jointCumulant (boxLaw g b J Λ h) ![linearSum s f₁, linearSum s f₂, linearSum s f₃] = jointCumulant (ferroLaw g b (kernelMatrix J Λ) fun x => h x)
      ![linearSum (s.subtype (· ∈ Λ)) fun y => f₁ y, linearSum (s.subtype (· ∈ Λ)) fun y => f₂ y, linearSum (s.subtype (· ∈ Λ)) fun y => f₃ y] := by
    unfold jointCumulant
    refine sum_congr rfl fun π _ => congrArg _ (prod_congr rfl fun Q _ => ?_)
    rw [FreeState.integral_boxLaw g b J Λ h (isLocal_prod Q hL).continuous.measurable]
    simp only [hE]
    rfl
  rw [hc, e (fun x => f₁ x + f₂ x) fun x => f₁ x + f₂ x, e f₃ fun x => f₁ x + f₂ x]
  exact key

/-- The influence of the source on the mean of a Lipschitz function under the free law in `Λ`. -/
theorem abs_integral_boxLaw_sub_le (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (hs : s ⊆ Λ) (h h' : Field) {F : Field → ℝ} {l : Field}
    (hF : ∀ φ φ', |F φ - F φ'| ≤ ∑ x ∈ s, l x * |φ x - φ' x|) :
    |∫ φ, F φ ∂boxLaw g b J Λ h - ∫ φ, F φ ∂boxLaw g b J Λ h'| ≤ ∑ x ∈ s, ∑ z ∈ Λ, l x * pairMoment (boxLaw g b J Λ 0) x z * |h z - h' z| := by
  classical
  have hm := (isLocal_of_lipschitz hF).continuous.measurable
  have key := abs_integral_sub_le hgb (isFerromagnetic_kernelMatrix hJ Λ) (fun x => h x) (fun x => h' x) (F := fun φ => F (extendZero Λ φ))
    (l := fun y => if (y : Site) ∈ s then l y else 0) fun φ φ' => by
      refine (lipschitz_extendZero hs hF φ φ').trans_eq ?_
      simp only [ite_mul, zero_mul]
      exact (sum_ite_mem s _).symm
  rw [FreeState.integral_boxLaw g b J Λ h hm, FreeState.integral_boxLaw g b J Λ h' hm]
  refine key.trans_eq ?_
  rw [← sum_sub hs, ← sum_ite_mem s]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with hx
  · rw [← sum_coe_sort Λ]
    exact sum_congr rfl fun z _ => by rw [Sources.pairMoment_boxLaw_of_mem g b J x.2 z.2]
  · simp

/-- The influence of the source on the Laplace transform under the free law in `Λ`. -/
theorem abs_log_laplace_boxLaw_sub_le (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (hs : s ⊆ Λ) (h h' t : Field) :
    |Real.log (∫ φ, Real.exp (linearSum s t φ) ∂boxLaw g b J Λ h) - Real.log (∫ φ, Real.exp (linearSum s t φ) ∂boxLaw g b J Λ h')| ≤
      ∑ x ∈ Λ, |h x - h' x| * ∑ z ∈ s, pairMoment (boxLaw g b J Λ 0) x z * |t z| := by
  classical
  have hm := (isLocal_exp_linearSum s t).continuous.measurable
  have hE (φ : Λ → ℝ) : linearSum s t (extendZero Λ φ) = linearSum univ (fun y : Λ => if (y : Site) ∈ s then t y else 0) φ := by
    rw [linearSum_extendZero hs, linearSum, linearSum]
    simp only [ite_mul, zero_mul]
    exact (sum_ite_mem s _).symm
  have key := Sources.abs_log_laplace_sub_le hgb (isFerromagnetic_kernelMatrix hJ Λ) (fun x => h' x) (fun x => h x - h' x)
    fun y : Λ => if (y : Site) ∈ s then t y else 0
  have e : (fun x : Λ => h' x) + (fun x : Λ => h x - h' x) = fun x : Λ => h x := funext fun x => add_sub_cancel _ _
  rw [e] at key
  rw [FreeState.integral_boxLaw g b J Λ h hm, FreeState.integral_boxLaw g b J Λ h' hm]
  simp only [hE]
  refine key.trans_eq ?_
  rw [← sum_coe_sort Λ]
  refine sum_congr rfl fun x _ => congrArg _ ?_
  rw [← sum_sub hs, ← sum_ite_mem s]
  refine sum_congr rfl fun z _ => ?_
  split_ifs with hz
  · rw [Sources.pairMoment_boxLaw_of_mem g b J x.2 z.2]
  · rw [abs_zero, mul_zero]

end Box

end Phi44Eps.Proofs.GrowingSource
