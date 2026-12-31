module

public import KPZ.Proofs.Sec05.Kernel.GaussianJets
import KPZ.Proofs.Foundations.EhrhardLimit.Lib.Gaussian.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Gaussian integration by parts for the bridge energy

Gaussian integration by parts in scalar coordinates
(`Ehrhard.Gaussian.standardGaussian_integration_by_parts`)
gives the energy identity behind Step 1 of the proof of Proposition 5.6.
-/

open Filter MeasureTheory ProbabilityTheory InnerProductSpace Set
open scoped ENNReal Laplacian RealInnerProductSpace ContDiff

namespace KPZ.Kernel

/-- Chain rule for a derivative of any finite order along an affine map. -/
public theorem iteratedFDeriv_affine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → ℝ} {k : ℕ}
    (hf : ContDiff ℝ k f) (A : F →L[ℝ] E) (b : E) (x : F) (z : Fin k → F) :
    iteratedFDeriv ℝ k (fun y => f (b + A y)) x z =
      iteratedFDeriv ℝ k f (b + A x) (fun j => A (z j)) := by
  let g (y : E) := f (b + y)
  have hg : ContDiff ℝ k g := hf.comp (contDiff_const.add contDiff_id)
  change iteratedFDeriv ℝ k (g ∘ A) x z = _
  rw [A.iteratedFDeriv_comp_right hg x le_rfl]
  change iteratedFDeriv ℝ k (fun y => f (b + y)) (A x) (fun j => A (z j)) = _
  rw [iteratedFDeriv_comp_add_left]

/-- The basis direction of scalar coordinate `j` at particle `i`. -/
@[expose] public noncomputable def particleAxis {n : ℕ} (i : Fin n) (j : Fin 2) :
    Fin n → Plane := Pi.single i (EuclideanSpace.single j 1)

@[simp] public theorem norm_particleAxis {n : ℕ} (i : Fin n) (j : Fin 2) :
    ‖particleAxis i j‖ = 1 := by simp [particleAxis, Pi.norm_single]

public theorem particle_laplacian_eq {n : ℕ} {f : (Fin n → Plane) → ℝ}
    (hf : ContDiff ℝ 2 f) (y : Fin n → Plane) (i : Fin n) :
    Δ (fun z : Plane => f (Function.update y i z)) (y i) =
      ∑ j : Fin 2, iteratedFDeriv ℝ 2 f y ![particleAxis i j, particleAxis i j] := by
  let A := ContinuousLinearMap.single ℝ (fun _ : Fin n => Plane) i
  have he (z : Plane) : Function.update y i 0 + A z = Function.update y i z := by
    ext k
    by_cases hk : k = i
    · subst k
      simp [A]
    · simp [A, hk, Function.update_of_ne]
  have hfun : (fun z => f (Function.update y i z)) =
      fun z => f (Function.update y i 0 + A z) := funext fun z => congrArg f (he z).symm
  rw [hfun]
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedFDeriv_affine hf A, he, Function.update_eq_self, EuclideanSpace.basisFun_apply]
  congr 1
  funext k
  fin_cases k <;> rfl

private theorem particleGradient_coordinate {n : ℕ} (f : (Fin n → Plane) → ℝ)
    (y : Fin n → Plane) (i : Fin n) (j : Fin 2) :
    particleGradient f y i j = fderiv ℝ f y (particleAxis i j) := by
  have h := (InnerProductSpace.toDual ℝ Plane).apply_symm_apply
    ((fderiv ℝ f y).comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => Plane) i))
  have h' := congrArg (fun L : Plane →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) h
  change ⟪particleGradient f y i, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = _ at h'
  simpa only [EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul, particleAxis,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply] using h'

private theorem scalarCoordinates_symm_single {n : ℕ} (i : Fin n) (j : Fin 2) :
    (scalarCoordinates n).symm (Pi.single (finProdFinEquiv (i, j)) 1) = particleAxis i j := by
  classical
  ext i' j'
  simp only [scalarCoordinates_symm_apply, particleAxis, Pi.single_apply, Equiv.apply_eq_iff_eq,
    Prod.mk.injEq]
  by_cases hi : i' = i <;> simp [hi, PiLp.single_apply]

private theorem coordinate_integration_by_parts {n : ℕ} {f : (Fin n → Plane) → ℝ}
    (hf : ContDiff ℝ 1 f) {B₀ B₁ : ℝ} (h₀ : ∀ y, ‖f y‖ ≤ B₀)
    (h₁ : ∀ y, ‖fderiv ℝ f y‖ ≤ B₁) (i : Fin n) (j : Fin 2) :
    (∫ y, y i j * f y ∂stdGaussianConfig n) =
      ∫ y, fderiv ℝ f y (particleAxis i j) ∂stdGaussianConfig n := by
  let e := scalarCoordinates n
  let g := f ∘ e.symm
  have hg := hf.comp e.symm.contDiff
  have h₀' : 0 ≤ B₀ := (norm_nonneg _).trans (h₀ 0)
  have h₁' : 0 ≤ B₁ := (norm_nonneg _).trans (h₁ 0)
  have hd (x : Fin (n * 2) → ℝ) :
      fderiv ℝ g x = (fderiv ℝ f (e.symm x)).comp e.symm.toContinuousLinearMap := by
    exact ((hf.differentiable one_ne_zero (e.symm x)).hasFDerivAt.comp x
      e.symm.toContinuousLinearMap.hasFDerivAt).fderiv
  have hbound : ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ x, |g x| + ‖fderiv ℝ g x‖ ≤ C * (1 + ‖x‖) ^ N := by
    refine ⟨B₀ + B₁ * ‖e.symm.toContinuousLinearMap‖, 0, by positivity, fun x => ?_⟩
    rw [pow_zero, mul_one, ← Real.norm_eq_abs, hd]
    exact add_le_add (h₀ _) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (h₁ _) (norm_nonneg _)))
  have h := Ehrhard.Gaussian.standardGaussian_integration_by_parts hg hbound
    (finProdFinEquiv (i, j))
  have hm := scalarCoordinates_measurePreserving n
  have he := e.toHomeomorph.measurableEmbedding
  rw [← hm.integral_comp he, ← hm.integral_comp he] at h
  have hleft (y : Fin n → Plane) : (e y) (finProdFinEquiv (i, j)) * g (e y) = y i j * f y := by
    simp only [g, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, e,
      scalarCoordinates_apply, Equiv.symm_apply_apply]
  have hright (y : Fin n → Plane) :
      Ehrhard.Gaussian.coordinateDerivative g (finProdFinEquiv (i, j)) (e y) =
        fderiv ℝ f y (particleAxis i j) := by
    rw [Ehrhard.Gaussian.coordinateDerivative, hd, ContinuousLinearMap.comp_apply]
    change fderiv ℝ f (e.symm (e y)) (e.symm (Pi.single (finProdFinEquiv (i, j)) 1)) = _
    rw [e.symm_apply_apply, scalarCoordinates_symm_single]
  change (∫ y, (e y) (finProdFinEquiv (i, j)) * g (e y) ∂stdGaussianConfig n) =
    ∫ y, Ehrhard.Gaussian.coordinateDerivative g (finProdFinEquiv (i, j)) (e y)
      ∂stdGaussianConfig n at h
  simpa only [hleft, hright] using h

/-- The derivative of the first directional derivative, in the same direction. -/
private theorem fderiv_directional_apply {n : ℕ} {f : (Fin n → Plane) → ℝ}
    (hf : ContDiff ℝ 2 f) (v x : Fin n → Plane) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x v = iteratedFDeriv ℝ 2 f x ![v, v] := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    ((contDiff_succ_iff_fderiv (n := 1)).1 hf).2.2.differentiable one_ne_zero
  have hh := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x (hd x).hasFDerivAt
  have he : fderiv ℝ (fun y => fderiv ℝ f y v) x =
      (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) x) := hh.fderiv
  rw [he, iteratedFDeriv_two_apply]
  rfl

public theorem fderiv_fderiv_norm_le {n : ℕ} (f : (Fin n → Plane) → ℝ) (x : Fin n → Plane) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ‖iteratedFDeriv ℝ 2 f x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro w
  have hh := (iteratedFDeriv ℝ 2 f x).le_opNorm ![v, w]
  simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.prod_univ_two, mul_assoc] using hh

/-- Each position is a linear combination of its two scalar-coordinate directions. -/
private theorem sum_smul_particleAxis {n : ℕ} (y : Fin n → Plane) :
    (∑ i : Fin n, ∑ j : Fin 2, y i j • particleAxis i j) = y := by
  classical
  ext i j
  simp only [Finset.sum_apply, Pi.smul_apply, particleAxis]
  rw [Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same]
    have hb := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr (y i)
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      congrArg (fun z : Plane => z j) hb
  · intro l _ hl
    simp [Pi.single_eq_of_ne hl.symm]
  · simp

private theorem bounded_integrable {n : ℕ} {f : (Fin n → Plane) → ℝ}
    (hf : Continuous f) {B : ℝ} (hb : ∀ y, ‖f y‖ ≤ B) :
    Integrable f (stdGaussianConfig n) := by
  let : IsProbabilityMeasure (stdGaussianConfig n) := stdGaussianConfig_probability n
  exact Integrable.mono' (integrable_const B) hf.aestronglyMeasurable (ae_of_all _ hb)

public theorem integrable_config_norm (n : ℕ) :
    Integrable (fun y : Fin n → Plane => ‖y‖) (stdGaussianConfig n) := by
  let : IsGaussian (stdGaussianConfig n) := stdGaussianConfig_isGaussian n
  exact ((IsGaussian.memLp_id (stdGaussianConfig n) 1 (by simp)).integrable le_rfl).norm

private theorem norm_second_axis_le {n : ℕ} (f : (Fin n → Plane) → ℝ)
    (y : Fin n → Plane) (i : Fin n) (j : Fin 2) :
    ‖iteratedFDeriv ℝ 2 f y ![particleAxis i j, particleAxis i j]‖ ≤
      ‖iteratedFDeriv ℝ 2 f y‖ := by
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    norm_particleAxis, mul_one] using
    (iteratedFDeriv ℝ 2 f y).le_opNorm ![particleAxis i j, particleAxis i j]

private theorem coordinate_energy {n : ℕ} {f : (Fin n → Plane) → ℝ}
    (hf : ContDiff ℝ 2 f) {B₀ B₁ B₂ : ℝ}
    (h₀ : ∀ y, ‖f y‖ ≤ B₀) (h₁ : ∀ y, ‖fderiv ℝ f y‖ ≤ B₁)
    (h₂ : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ B₂) (i : Fin n) (j : Fin 2) :
    let v := particleAxis i j
    let Δf (y : Fin n → Plane) := iteratedFDeriv ℝ 2 f y ![v, v]
    let D (y : Fin n → Plane) := fderiv ℝ f y v
    Integrable (fun y => f y * Δf y - y i j * (f y * D y)) (stdGaussianConfig n) ∧
      Integrable (fun y => D y ^ 2) (stdGaussianConfig n) ∧
      (∫ y, (f y * Δf y - y i j * (f y * D y)) ∂stdGaussianConfig n) =
        -(∫ y, D y ^ 2 ∂stdGaussianConfig n) := by
  dsimp only
  let v := particleAxis i j
  let D (y : Fin n → Plane) := fderiv ℝ f y v
  let E (y : Fin n → Plane) := iteratedFDeriv ℝ 2 f y ![v, v]
  let H := f * D
  have hv : ‖v‖ = 1 := norm_particleAxis i j
  have hf₁ := hf.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  have hD : ContDiff ℝ 1 D := by
    exact (hf.contDiff_fderiv_apply (m := 1) (by norm_num)).comp
      (contDiff_id.prodMk contDiff_const)
  have hH : ContDiff ℝ 1 H := hf₁.mul hD
  have h₀' : 0 ≤ B₀ := (norm_nonneg _).trans (h₀ 0)
  have h₁' : 0 ≤ B₁ := (norm_nonneg _).trans (h₁ 0)
  have h₂' : 0 ≤ B₂ := (norm_nonneg _).trans (h₂ 0)
  have hDb (y : Fin n → Plane) : ‖D y‖ ≤ B₁ := by
    have := (fderiv ℝ f y).le_opNorm v
    rw [hv, mul_one] at this
    exact this.trans (h₁ y)
  have hEb (y : Fin n → Plane) : ‖E y‖ ≤ B₂ :=
    (norm_second_axis_le f y i j).trans (h₂ y)
  have hHb (y : Fin n → Plane) : ‖H y‖ ≤ B₀ * B₁ := by
    change ‖f y * D y‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (h₀ y) (hDb y) (norm_nonneg _) h₀'
  have hDf (y : Fin n → Plane) : fderiv ℝ D y =
      (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) y) := by
    have hd := ((contDiff_succ_iff_fderiv (n := 1)).1 hf).2.2.differentiable one_ne_zero
    exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp y (hd y).hasFDerivAt).fderiv
  have hDb' (y : Fin n → Plane) : ‖fderiv ℝ D y‖ ≤ B₂ := by
    rw [hDf]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have he : ‖ContinuousLinearMap.apply ℝ ℝ v‖ ≤ ‖v‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro L
      exact ((L.le_opNorm v).trans_eq (mul_comm _ _))
    rw [hv] at he
    exact (mul_le_of_le_one_left (norm_nonneg _) he).trans
      ((fderiv_fderiv_norm_le f y).trans (h₂ y))
  have hHf (y : Fin n → Plane) :
      fderiv ℝ H y = f y • fderiv ℝ D y + D y • fderiv ℝ f y :=
    fderiv_mul (hf₁.differentiable one_ne_zero y) (hD.differentiable one_ne_zero y)
  have hHf' (y : Fin n → Plane) : ‖fderiv ℝ H y‖ ≤ B₀ * B₂ + B₁ * B₁ := by
    rw [hHf]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul]
    exact add_le_add (mul_le_mul (h₀ y) (hDb' y) (norm_nonneg _) h₀')
      (mul_le_mul (hDb y) (h₁ y) (norm_nonneg _) h₁')
  have hEc : Continuous E := continuous_eval.comp
    (hf.continuous_iteratedFDeriv (m := 2) le_rfl |>.prodMk (continuous_const (y := ![v, v])))
  have hfE : Integrable (fun y => f y * E y) (stdGaussianConfig n) := by
    apply bounded_integrable (hf.continuous.mul hEc) (B := B₀ * B₂)
    intro y
    change ‖f y * E y‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (h₀ y) (hEb y) (norm_nonneg _) h₀'
  have hDint : Integrable (fun y => D y ^ 2) (stdGaussianConfig n) := by
    apply bounded_integrable (hD.continuous.pow 2) (B := B₁ ^ 2)
    intro y
    change ‖D y ^ 2‖ ≤ B₁ ^ 2
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hDb y) _
  have hYH : Integrable (fun y : Fin n → Plane => y i j * H y) (stdGaussianConfig n) := by
    apply ((integrable_config_norm n).const_mul (B₀ * B₁)).mono'
    · exact (((EuclideanSpace.proj j).continuous.comp (continuous_apply i)).mul
        hH.continuous).aestronglyMeasurable
    · apply ae_of_all
      intro y
      rw [norm_mul]
      have hcoord : ‖y i j‖ ≤ ‖y‖ :=
        (PiLp.norm_apply_le (p := 2) (y i) j).trans (norm_le_pi_norm y i)
      exact mul_comm (B₀ * B₁) ‖y‖ ▸
        mul_le_mul hcoord (hHb y) (norm_nonneg _) (norm_nonneg _)
  have hIBP := coordinate_integration_by_parts hH hHb hHf' i j
  have hDeriv (y : Fin n → Plane) : fderiv ℝ H y v = f y * E y + D y ^ 2 := by
    rw [hHf, add_apply, smul_apply,
      smul_apply, fderiv_directional_apply hf]
    change f y * E y + D y * D y = _
    rw [sq]
  change Integrable (fun y => f y * E y - y i j * H y) (stdGaussianConfig n) ∧ _ ∧
    (∫ y, (f y * E y - y i j * H y) ∂stdGaussianConfig n) = _
  refine ⟨hfE.sub hYH, hDint, ?_⟩
  rw [integral_sub hfE hYH, hIBP]
  change _ - (∫ y, fderiv ℝ H y v ∂stdGaussianConfig n) = _
  simp_rw [hDeriv]
  rw [integral_add hfE hDint]
  ring

/-- Gaussian integration by parts for the Ornstein–Uhlenbeck operator of the rescaled bridge. -/
public theorem gaussian_energy {n : ℕ} {f : (Fin n → Plane) → ℝ}
    (hf : ContDiff ℝ 2 f) {B₀ B₁ B₂ : ℝ}
    (h₀ : ∀ y, ‖f y‖ ≤ B₀) (h₁ : ∀ y, ‖fderiv ℝ f y‖ ≤ B₁)
    (h₂ : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ B₂) :
    Integrable (fun y => f y * ((∑ i, Δ (fun z : Plane => f (Function.update y i z)) (y i)) -
      fderiv ℝ f y y)) (stdGaussianConfig n) ∧
    Integrable (fun y => ∑ i, ‖particleGradient f y i‖ ^ 2) (stdGaussianConfig n) ∧
    (∫ y, f y * ((∑ i, Δ (fun z : Plane => f (Function.update y i z)) (y i)) -
      fderiv ℝ f y y) ∂stdGaussianConfig n) =
      -(∫ y, ∑ i, ‖particleGradient f y i‖ ^ 2 ∂stdGaussianConfig n) := by
  let A (i : Fin n) (j : Fin 2) (y : Fin n → Plane) :=
    f y * iteratedFDeriv ℝ 2 f y ![particleAxis i j, particleAxis i j] -
      y i j * (f y * fderiv ℝ f y (particleAxis i j))
  let G (i : Fin n) (j : Fin 2) (y : Fin n → Plane) := (fderiv ℝ f y (particleAxis i j)) ^ 2
  have hA (i : Fin n) (j : Fin 2) := (coordinate_energy hf h₀ h₁ h₂ i j).1
  have hG (i : Fin n) (j : Fin 2) := (coordinate_energy hf h₀ h₁ h₂ i j).2.1
  have heA (y : Fin n → Plane) :
      f y * ((∑ i, Δ (fun z : Plane => f (Function.update y i z)) (y i)) -
        fderiv ℝ f y y) = ∑ i, ∑ j, A i j y := by
    have hmap : fderiv ℝ f y y = ∑ i, ∑ j : Fin 2, y i j * fderiv ℝ f y (particleAxis i j) := by
      conv_lhs => arg 2; rw [← sum_smul_particleAxis y]
      simp only [map_sum, map_smul, smul_eq_mul]
    simp_rw [particle_laplacian_eq hf, hmap, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [A]
    ring
  have heG (y : Fin n → Plane) : (∑ i, ‖particleGradient f y i‖ ^ 2) = ∑ i, ∑ j, G i j y := by
    simp only [EuclideanSpace.real_norm_sq_eq, particleGradient_coordinate, G]
  simp_rw [heA, heG]
  refine ⟨integrable_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hA i j),
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hG i j), ?_⟩
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hA i j),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hG i j)]
  simp_rw [integral_finsetSum _ (fun j _ => hA _ j),
    integral_finsetSum _ (fun j _ => hG _ j), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    (coordinate_energy hf h₀ h₁ h₂ i j).2.2

end KPZ.Kernel
