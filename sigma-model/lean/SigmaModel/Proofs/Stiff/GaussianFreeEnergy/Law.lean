module

public import SigmaModel.Proofs.Stiff.GaussianFreeEnergy.Average
public import SigmaModel.Proofs.Stiff.GaussianFreeEnergy.Moments
public import SigmaModel.Statements.Euclid.Gibbs
public import SigmaModel.Statements.Bg.Gauss.GaussianMeasure
public import SigmaModel.Statements.Bg.Gauss2.GaussianHomotopy
public import Mathlib.LinearAlgebra.Matrix.PosDef
import SigmaModel.Proofs.Bg.Gauss.Measure.IBP
import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Jets
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The two laws, for `GaussianFreeEnergy` (P2:L2714–2735)

Integration by parts for the Gaussian, the linear identity which inverts the quadratic part,
parameter derivatives of smooth functions, and covariances.
-/

public section

open Finset MvPolynomial MeasureTheory ProbabilityTheory SigmaModel.Stiff Matrix
open scoped ENNReal NNReal ContDiff

namespace SigmaModel.GaussianFreeEnergy

section Law

variable {E : Type} [Fintype E] [DecidableEq E]

theorem hasPolynomialJets_eval (f₀ : (E → ℝ) → ℝ) (h₀ : Bg.HasPolynomialJets f₀)
    (P : MvPolynomial E ℝ) : Bg.HasPolynomialJets (fun y => eval y P) := by
  have hA := Bg.HasPolynomialJetsAlgebra.proof (ι := E)
  have hc (a : ℝ) := (hA f₀ f₀ h₀ h₀).2.2.1 a
  have hx (i : E) := (hA f₀ f₀ h₀ h₀).2.2.2.1 i
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using hc a
  | add p q hp hq =>
    simp only [map_add]
    exact (hA _ _ hp hq).1
  | mul_X p k hp =>
    simp only [map_mul, eval_X]
    exact (hA _ _ hp (hx k)).2.1

theorem isProbabilityMeasure_gaussianCoords (C : Matrix E E ℝ) :
    IsProbabilityMeasure (Bg.gaussianCoords 0 C) := by
  unfold Bg.gaussianCoords
  exact (Measure.isProbabilityMeasure_map_iff
    (WithLp.measurable_ofLp 2 (E → ℝ)).aemeasurable).2 inferInstance

theorem memLp_gaussian_coord (C : Matrix E E ℝ) (c : E) (s : ℝ≥0) :
    MemLp (fun y : E → ℝ => y c) s (Bg.gaussianCoords 0 C) := by
  unfold Bg.gaussianCoords
  rw [memLp_map_measure_iff (measurable_pi_apply c).aestronglyMeasurable
    (WithLp.measurable_ofLp 2 (E → ℝ)).aemeasurable]
  have h := IsGaussian.memLp_id (multivariateGaussian (WithLp.toLp 2 (0 : E → ℝ)) C)
    (s : ℝ≥0∞) ENNReal.coe_ne_top
  exact (PiLp.proj 2 (𝕜 := ℝ) (fun _ : E => ℝ) c).comp_memLp' h

/-- The polynomial whose value is a row of `A y`. -/
@[expose] noncomputable def rowPoly (A : Matrix E E ℝ) (j : E) : MvPolynomial E ℝ :=
  ∑ k, C (A j k) * X k

omit [DecidableEq E] in
theorem eval_rowPoly (A : Matrix E E ℝ) (j : E) (y : E → ℝ) :
    eval y (rowPoly A j) = (A *ᵥ y) j := by
  simp [rowPoly, mulVec, dotProduct]

theorem linear_identity {ν : Measure (E → ℝ)}
    (hint : ∀ Q : MvPolynomial E ℝ, Integrable (fun y => eval y Q) ν)
    (A : Matrix E E ℝ) (hA : IsUnit A.det) (i : E) (F : MvPolynomial E ℝ) :
    ∫ y, y i * eval y F ∂ν = ∑ j, A⁻¹ i j * ∫ y, (A *ᵥ y) j * eval y F ∂ν := by
  have hI (j : E) : Integrable (fun y => (A *ᵥ y) j * eval y F) ν := by
    simpa only [map_mul, eval_rowPoly] using hint (rowPoly A j * F)
  have h (y : E → ℝ) : y i * eval y F = ∑ j, A⁻¹ i j * ((A *ᵥ y) j * eval y F) := by
    have h1 : A⁻¹ *ᵥ (A *ᵥ y) = y := by
      rw [mulVec_mulVec, nonsing_inv_mul A hA, one_mulVec]
    have h2 : y i = ∑ j, A⁻¹ i j * (A *ᵥ y) j := (congrFun h1 i).symm
    rw [h2, sum_mul]
    exact sum_congr rfl fun j _ => by ring
  simp only [h]
  rw [integral_finsetSum _ fun j _ => (hI j).const_mul _]
  exact sum_congr rfl fun j _ => integral_const_mul _ _

/-- Gaussian integration by parts for polynomials. -/
theorem gaussian_ibp (A : Matrix E E ℝ) (hA : A.PosDef) (i : E) (F : MvPolynomial E ℝ) :
    ∫ y, y i * eval y F ∂Bg.gaussianCoords 0 A⁻¹ =
      ∑ j, A⁻¹ i j * ∫ y, eval y (pderiv j F) ∂Bg.gaussianCoords 0 A⁻¹ := by
  have := isProbabilityMeasure_gaussianCoords A⁻¹
  have hint (Q : MvPolynomial E ℝ) :
      Integrable (fun y => eval y Q) (Bg.gaussianCoords 0 A⁻¹) :=
    integrable_eval (memLp_gaussian_coord A⁻¹) Q
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  rw [linear_identity hint A hdet]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  have hD : (fun x : E → ℝ => fderiv ℝ (fun y => eval y F) x (Pi.single j 1)) =
      fun x => eval x (pderiv j F) := by
    funext x
    exact coordDeriv_eval F j x
  have hW : (fun x : E → ℝ => ((Pi.single j 1 : E → ℝ) ⬝ᵥ ((A⁻¹)⁻¹ *ᵥ x)) * eval x F) =
      fun x => (A *ᵥ x) j * eval x F := by
    funext x
    rw [nonsing_inv_nonsing_inv A hdet, single_dotProduct, one_mul]
  have h := Bg.GaussianIBP.proof A⁻¹ (fun y => eval y F) (Pi.single j 1) hA.inv
    (fun x => (hasFDerivAt_eval F x).differentiableAt)
  dsimp only at h
  rw [hD, hW] at h
  refine (h (hint F) (hint _) ?_).symm
  simpa only [map_mul, eval_rowPoly] using hint (rowPoly A j * F)

end Law

section Param

variable {κ : Type} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
theorem contDiff_eval_param (Q : MvPolynomial κ ℝ) : ContDiff ℝ ∞ (fun θ => eval θ Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using contDiff_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p k hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (contDiff_apply ℝ ℝ k)

/-- Additivity and smoothness of iterated parameter derivatives. -/
theorem paramPartial_add {U : Set (κ → ℝ)} (hU : IsOpen U) {F G : (κ → ℝ) → ℝ}
    (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U) (J : List κ) :
    ContDiffOn ℝ ∞ (euclidParamPartial F J) U ∧
    ContDiffOn ℝ ∞ (euclidParamPartial G J) U ∧
    ∀ θ ∈ U, euclidParamPartial (fun t => F t + G t) J θ =
      euclidParamPartial F J θ + euclidParamPartial G J θ := by
  induction J with
  | nil => exact ⟨hF, hG, fun _ _ => rfl⟩
  | cons k J ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hs {H : (κ → ℝ) → ℝ} (hH : ContDiffOn ℝ ∞ H U) :
        ContDiffOn ℝ ∞ (Bg.coordDeriv k H) U :=
      (hH.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
    refine ⟨hs h1, hs h2, fun θ hθ => ?_⟩
    have hd {H : (κ → ℝ) → ℝ} (hH : ContDiffOn ℝ ∞ H U) : DifferentiableAt ℝ H θ :=
      (hH.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hθ)
    have he : euclidParamPartial (fun t => F t + G t) J =ᶠ[nhds θ]
        fun t => euclidParamPartial F J t + euclidParamPartial G J t :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hθ) h3
    simp only [euclidParamPartial, Bg.coordDeriv]
    rw [he.fderiv_eq, fderiv_fun_add (hd h1) (hd h2)]
    rfl

theorem euclidMixed_param {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (W : (κ → ℝ) → EuclidCoords ι d → ℝ) (J : List κ) (θ : κ → ℝ) (z : EuclidCoords ι d) :
    euclidMixed W (J.map Sum.inl) θ z = euclidParamPartial (fun t => W t z) J θ := by
  induction J generalizing θ with
  | nil => rfl
  | cons k J ih =>
    simp only [List.map_cons, euclidMixed, euclidParamPartial]
    exact congrArg (fun H => Bg.coordDeriv k H θ) (funext fun t => ih t)

theorem euclidJet_param {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (W : (κ → ℝ) → EuclidCoords ι d → ℝ) (J : List κ) (z : EuclidCoords ι d) :
    euclidJet W J [] 0 z = euclidParamPartial (fun t => W t z) J 0 := by
  rw [euclidJet, List.map_nil, List.append_nil]
  exact euclidMixed_param W J 0 z

omit [Fintype κ] [DecidableEq κ] in
theorem dl_C_mul (l : List κ) (a : ℝ) (P : MvPolynomial κ ℝ) : dl l (C a * P) = C a * dl l P := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [dl_cons, ih, pderiv_C_mul, dl_cons, C_mul']

omit [Fintype κ] [DecidableEq κ] in
theorem dl_C {l : List κ} (hl : l ≠ []) (a : ℝ) : dl l (C a) = 0 := by
  induction l with
  | nil => exact absurd rfl hl
  | cons i l ih =>
    rcases eq_or_ne l [] with h | h
    · subst h
      simp
    · rw [dl_cons, ih h, map_zero]

omit [Fintype κ] in
theorem dl_spec {E : Type} (y : E → ℝ) (J : List κ) (P : MvPolynomial (κ ⊕ E) ℝ) :
    dl J (spec y P) = spec y (dl (J.map Sum.inl) P) := by
  induction J with
  | nil => rfl
  | cons k J ih => rw [dl_cons, ih, pderiv_spec, List.map_cons, dl_cons]

omit [Fintype κ] [DecidableEq κ] in
theorem dl_sub (l : List κ) (P Q : MvPolynomial κ ℝ) : dl l (P - Q) = dl l P - dl l Q := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [dl_cons, ih, map_sub]

end Param

section Cov

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The covariance of two real functions. -/
@[expose] noncomputable def cv (ν : Measure Ω) (f g : Ω → ℝ) : ℝ :=
  (∫ x, f x * g x ∂ν) - (∫ x, f x ∂ν) * ∫ x, g x ∂ν

theorem abs_cv_le {ν : Measure Ω} [IsProbabilityMeasure ν] {f g : Ω → ℝ} (hf : MemLp f 2 ν)
    (hg : MemLp g 2 ν) {a b : ℝ} (ha : euclidLp ν 2 f ≤ a) (hb : euclidLp ν 2 g ≤ b) :
    |cv ν f g| ≤ 2 * (a * b) := by
  have ha0 : 0 ≤ a := (euclidLp_nonneg' _ _).trans ha
  have h1 : |∫ x, f x ∂ν| ≤ a :=
    (abs_integral_le_euclidLp (s := 2) (by norm_num) hf).trans ha
  have h2 : |∫ x, g x ∂ν| ≤ b :=
    (abs_integral_le_euclidLp (s := 2) (by norm_num) hg).trans hb
  have h3 : |∫ x, f x * g x ∂ν| ≤ a * b :=
    (abs_integral_mul_le hf hg).2.trans (mul_le_mul ha hb (euclidLp_nonneg' _ _) ha0)
  have h4 : |(∫ x, f x ∂ν) * ∫ x, g x ∂ν| ≤ a * b := by
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) ha0
  unfold cv
  refine (abs_sub _ _).trans ((add_le_add h3 h4).trans_eq ?_)
  ring

theorem cv_expand {ν : Measure Ω} [IsProbabilityMeasure ν] {a b R R' : Ω → ℝ}
    (ha : MemLp a 2 ν) (hb : MemLp b 2 ν) (hR : MemLp R 2 ν) (hR' : MemLp R' 2 ν) (t : ℝ) :
    cv ν (fun x => t * a x + R x) (fun x => t * b x + R' x) =
      t ^ 2 * cv ν a b + t * cv ν a R' + t * cv ν R b + cv ν R R' := by
  have i1 (f : Ω → ℝ) (hf : MemLp f 2 ν) : Integrable f ν :=
    hf.integrable (by norm_num)
  have i2 (f g : Ω → ℝ) (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
      Integrable (fun x => f x * g x) ν := (abs_integral_mul_le hf hg).1
  have hab := (i2 a b ha hb).const_mul (t ^ 2)
  have haR := (i2 a R' ha hR').const_mul t
  have hRb := (i2 R b hR hb).const_mul t
  have hRR := i2 R R' hR hR'
  have hfun : (fun x => (t * a x + R x) * (t * b x + R' x)) = fun x =>
      t ^ 2 * (a x * b x) + (t * (a x * R' x) + (t * (R x * b x) + R x * R' x)) := by
    funext x
    ring
  have h3 : Integrable (fun x => t * (R x * b x) + R x * R' x) ν := hRb.add hRR
  have h2 : Integrable (fun x => t * (a x * R' x) + (t * (R x * b x) + R x * R' x)) ν :=
    haR.add h3
  unfold cv
  rw [hfun, integral_add hab h2, integral_add haR h3, integral_add hRb hRR,
    integral_add ((i1 a ha).const_mul t) (i1 R hR),
    integral_add ((i1 b hb).const_mul t) (i1 R' hR')]
  simp only [integral_const_mul]
  ring

end Cov

end SigmaModel.GaussianFreeEnergy
