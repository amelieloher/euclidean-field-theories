module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Tactic.Linarith
import Phi44Eps.Proofs.Foundations.TwoSided.CondExp

/-!
# Conditional means of a polynomial of degree two in a Gaussian field

Paper `paper/phi44eps.tex`, e.upper.Psi (line 8359) and line 8449: given `k̃(0)`, the field `k̃(t)` is Gaussian with the mean `e^{-t𝒮} k̃(0)` and a covariance that does not depend on `k̃(0)`. So the conditional mean
of a polynomial `quad c (a + k̃(t))` of degree two is `quad c (a + e^{-t𝒮} k̃(0))` up to a constant.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.GaussReduction

variable {X : Type*} [Fintype X]

/-- `∑_{z,z'} c(z,z') k(z) k(z')`. -/
@[expose] def quad (c : X → X → ℝ) (k : X → ℝ) : ℝ := ∑ z, ∑ z', c z z' * (k z * k z')

theorem continuous_quad (c : X → X → ℝ) : Continuous (quad c) := by
  unfold quad
  fun_prop

theorem quad_add (c : X → X → ℝ) (p v : X → ℝ) : quad c (p + v) = quad c p + quad c v + ∑ z, ∑ z', c z z' * (p z * v z' + v z * p z') := by
  simp only [quad, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => by ring

theorem abs_quad_le (c : X → X → ℝ) (k : X → ℝ) : |quad c k| ≤ (∑ z, ∑ z', |c z z'|) * ‖k‖ ^ 2 := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z' _ => ?_)
  rw [abs_mul, abs_mul, sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_le_pi_norm k z) (norm_le_pi_norm k z') (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem integrable_quad (c : X → X → ℝ) {Z : Ω → X → ℝ} (hZ : ∀ z, MemLp (fun ω => Z ω z) 2 P) : Integrable (fun ω => quad c (Z ω)) P :=
  integrable_finsetSum _ fun z _ => integrable_finsetSum _ fun z' _ => ((hZ z).integrable_mul (hZ z')).const_mul _

/-- The mean of `quad c (p + Z)` for a centred `Z`. -/
private theorem integral_quad_add [IsProbabilityMeasure P] (c : X → X → ℝ) {Z : Ω → X → ℝ} (hZ : ∀ z, MemLp (fun ω => Z ω z) 2 P) (h0 : ∀ z, ∫ ω, Z ω z ∂P = 0) (p : X → ℝ) :
    ∫ ω, quad c (p + Z ω) ∂P = quad c p + ∫ ω, quad c (Z ω) ∂P := by
  have i0 (z : X) : Integrable (fun ω => Z ω z) P := (hZ z).integrable one_le_two
  have i1 : Integrable (fun ω => quad c (Z ω)) P := integrable_quad c hZ
  have i2 (z z' : X) : Integrable (fun ω => c z z' * (p z * Z ω z' + Z ω z * p z')) P := (((i0 z').const_mul _).add ((i0 z).mul_const _)).const_mul _
  have i3 : Integrable (fun ω => ∑ z, ∑ z', c z z' * (p z * Z ω z' + Z ω z * p z')) P := integrable_finsetSum _ fun z _ => integrable_finsetSum _ fun z' _ => i2 z z'
  have i4 : Integrable (fun ω => quad c p + quad c (Z ω)) P := (integrable_const _).add i1
  have h2 (z z' : X) : ∫ ω, c z z' * (p z * Z ω z' + Z ω z * p z') ∂P = 0 := by
    rw [integral_const_mul, integral_add ((i0 z').const_mul _) ((i0 z).mul_const _), integral_const_mul, integral_mul_const, h0, h0]
    ring
  have h3 : ∫ ω, ∑ z, ∑ z', c z z' * (p z * Z ω z' + Z ω z * p z') ∂P = 0 := by
    rw [integral_finsetSum _ fun z _ => integrable_finsetSum _ fun z' _ => i2 z z']
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [integral_finsetSum _ fun z' _ => i2 z z']
    exact Finset.sum_eq_zero fun z' _ => h2 z z'
  simp only [quad_add]
  rw [integral_add i4 i3, h3, add_zero, integral_add (integrable_const _) i1, integral_const, probReal_univ, one_smul]

/-- `Zₜ - E Z₀` is independent of `Z₀`. -/
private theorem indep_residual [IsProbabilityMeasure P] {Z₀ Zₜ : Ω → X → ℝ} (hG : HasGaussianLaw (fun ω => (Z₀ ω, Zₜ ω)) P) {C E : Matrix X X ℝ}
    (hC : ∀ x y, cov[fun ω => Z₀ ω x, fun ω => Z₀ ω y; P] = C x y) (hE : ∀ x y, cov[fun ω => Zₜ ω x, fun ω => Z₀ ω y; P] = (E * C) x y) : IndepFun Z₀ (fun ω => Zₜ ω - E *ᵥ Z₀ ω) P := by
  have L₀ (x : X) : MemLp (fun ω => Z₀ ω x) 2 P := (hG.fst.eval x).memLp_two
  have Lₜ (x : X) : MemLp (fun ω => Zₜ ω x) 2 P := (hG.snd.eval x).memLp_two
  let L : ((X → ℝ) × (X → ℝ)) →L[ℝ] (X → ℝ) × (X → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).prod (ContinuousLinearMap.snd ℝ _ _ - (LinearMap.toContinuousLinearMap (Matrix.mulVecLin E)).comp (ContinuousLinearMap.fst ℝ _ _))
  have h1 : HasGaussianLaw (fun ω => (fun i => Z₀ ω i, fun j => (Zₜ ω - E *ᵥ Z₀ ω) j)) P := hG.map L
  refine h1.indepFun_of_covariance_eval (X := fun i ω => Z₀ ω i) (Y := fun j ω => (Zₜ ω - E *ᵥ Z₀ ω) j) fun i j => ?_
  have h2 : cov[fun ω => ∑ y, E j y * Z₀ ω y, fun ω => Z₀ ω i; P] = (E * C) j i := by
    rw [covariance_fun_sum_left (fun y => (L₀ y).const_mul (E j y)) (L₀ i), Matrix.mul_apply]
    simp only [covariance_const_mul_left, hC]
  have h3 := covariance_fun_sub_left (Lₜ j) (memLp_finsetSum Finset.univ fun y _ => (L₀ y).const_mul (E j y)) (L₀ i)
  rw [covariance_comm]
  exact h3.trans (by rw [hE, h2, sub_self])

/-- A constant in a conditional mean is determined by the means. -/
private theorem condExp_eq_add {Ω : Type*} {m m0 : MeasurableSpace Ω} {P : Measure[m0] Ω} [IsProbabilityMeasure P] (hm : m ≤ m0) {f g : Ω → ℝ} {κ : ℝ} (hg : Integrable g P) (h : P[f | m] =ᵐ[P] fun ω => g ω + κ) :
    P[f | m] =ᵐ[P] fun ω => g ω + (∫ ω, f ω ∂P - ∫ ω, g ω ∂P) := by
  have h5 : ∫ ω, f ω ∂P = ∫ ω, g ω ∂P + κ := by
    rw [← integral_condExp hm, integral_congr_ae h, integral_add hg (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [h5, add_sub_cancel_left]
  exact h

/-- The mean over the independent part. -/
private theorem condExp_of_residual [IsProbabilityMeasure P] {Z₀ η : Ω → X → ℝ} (h₀ : Measurable Z₀) (mη : Measurable η) (hind : IndepFun Z₀ η P) (E : Matrix X X ℝ) (c : X → X → ℝ) (a : X → ℝ)
    (hi : Integrable (fun ω => quad c (a + E *ᵥ Z₀ ω + η ω)) P) :
    P[fun ω => quad c (a + E *ᵥ Z₀ ω + η ω) | MeasurableSpace.comap Z₀ inferInstance] =ᵐ[P] fun ω => ∫ ω', quad c (a + E *ᵥ Z₀ ω + η ω') ∂P := by
  have hc : Continuous fun p : (X → ℝ) × (X → ℝ) => quad c (a + E *ᵥ p.1 + p.2) := (continuous_quad c).comp (by fun_prop)
  exact TwoSided.condExp_of_indep h₀.comap_le (comap_measurable Z₀) mη ((IndepFun_iff_Indep _ _ _).1 hind) hc.stronglyMeasurable hi

/-- **The conditional mean of a polynomial of degree two in a Gaussian field.** Here `E C` is the covariance of `Zₜ` with `Z₀`, and `C` that of `Z₀`. -/
theorem condExp_quad [IsProbabilityMeasure P] {Z₀ Zₜ : Ω → X → ℝ} (h₀ : Measurable Z₀) (hₜ : Measurable Zₜ) (hG : HasGaussianLaw (fun ω => (Z₀ ω, Zₜ ω)) P) (m₀ : ∀ x, ∫ ω, Z₀ ω x ∂P = 0)
    (mₜ : ∀ x, ∫ ω, Zₜ ω x ∂P = 0) {C E : Matrix X X ℝ} (hC : ∀ x y, cov[fun ω => Z₀ ω x, fun ω => Z₀ ω y; P] = C x y) (hE : ∀ x y, cov[fun ω => Zₜ ω x, fun ω => Z₀ ω y; P] = (E * C) x y)
    (c : X → X → ℝ) (a : X → ℝ) :
    P[fun ω => quad c (a + Zₜ ω) | MeasurableSpace.comap Z₀ inferInstance] =ᵐ[P]
      fun ω => quad c (a + E *ᵥ Z₀ ω) + (∫ ω, quad c (a + Zₜ ω) ∂P - ∫ ω, quad c (a + E *ᵥ Z₀ ω) ∂P) := by
  have L₀ (x : X) : MemLp (fun ω => Z₀ ω x) 2 P := (hG.fst.eval x).memLp_two
  have Lₜ (x : X) : MemLp (fun ω => Zₜ ω x) 2 P := (hG.snd.eval x).memLp_two
  have LE (x : X) : MemLp (fun ω => (E *ᵥ Z₀ ω) x) 2 P := memLp_finsetSum _ fun y _ => (L₀ y).const_mul _
  have mη : Measurable fun ω => Zₜ ω - E *ᵥ Z₀ ω := hₜ.sub ((by fun_prop : Continuous fun k : X → ℝ => E *ᵥ k).measurable.comp h₀)
  have hind := indep_residual hG hC hE
  obtain ⟨η, hη⟩ : ∃ η : Ω → X → ℝ, η = fun ω => Zₜ ω - E *ᵥ Z₀ ω := ⟨_, rfl⟩
  rw [← hη] at mη hind
  have Lη (x : X) : MemLp (fun ω => η ω x) 2 P := by
    rw [hη]
    exact (Lₜ x).sub (LE x)
  have iE (x : X) : ∫ ω, (E *ᵥ Z₀ ω) x ∂P = 0 := by
    change ∫ ω, ∑ y, E x y * Z₀ ω y ∂P = 0
    rw [integral_finsetSum _ fun y _ => ((L₀ y).integrable one_le_two).const_mul _]
    simp only [integral_const_mul, m₀, mul_zero, Finset.sum_const_zero]
  have iη (x : X) : ∫ ω, η ω x ∂P = 0 := by
    rw [hη]
    exact (integral_sub ((Lₜ x).integrable one_le_two) ((LE x).integrable one_le_two)).trans (by rw [mₜ, iE, sub_zero])
  have hZ (ω : Ω) : a + Zₜ ω = a + E *ᵥ Z₀ ω + η ω := by
    rw [hη, add_assoc, add_sub_cancel]
  have hi : Integrable (fun ω => quad c (a + Zₜ ω)) P := integrable_quad c fun x => (memLp_const (a x)).add (Lₜ x)
  refine condExp_eq_add (κ := ∫ ω, quad c (η ω) ∂P) h₀.comap_le (integrable_quad c fun x => (memLp_const (a x)).add (LE x)) ?_
  simp only [hZ] at hi ⊢
  exact (condExp_of_residual h₀ mη hind E c a hi).trans (ae_of_all _ fun ω => integral_quad_add c Lη iη _)

end Phi44Eps.Proofs.GaussReduction
