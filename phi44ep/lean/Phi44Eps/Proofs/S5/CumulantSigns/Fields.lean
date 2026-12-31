module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Phi44Eps.Statements.Foundations.P1a.FreeStates
public import Phi44Eps.Proofs.S5.CumulantSigns.Covariance
public import Phi44Eps.Proofs.S5.CumulantSigns.Jets
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.LogLaplace.Derivative
import Phi44Eps.Proofs.S5.Signs.SignSum

/-!
# Signed field derivatives of the logarithmic partition function

The imaginary factors are applied to derivatives at a real field. The first
derivatives give the means, the second derivatives give the covariances, and
at zero field the derivatives of even order give the signed cumulants.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace Phi44Eps.Proofs.CumulantSigns

open Signs

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The basis direction corresponding to a single site. -/
@[expose] public def basis (x : X) : X → ℝ := Pi.single x 1

/-- Minus the normalised logarithmic partition function, cast to complex numbers
for the signed derivative operator. -/
@[expose] public noncomputable def psi (J : Matrix X X ℝ) (h : X → ℝ) : ℂ :=
  -(logPartition J h : ℂ)

omit [DecidableEq X] in
private theorem partition_eq_integral (J : Matrix X X ℝ) (h : X → ℝ) :
    (ferroPartition ⊤ 1 J h).toReal = ∫ φ, Real.exp (ferroExponent J h φ) ∂ferroRef ⊤ 1 X := by
  rw [ferroPartition_eq_ofReal ENNReal.zero_lt_top, ENNReal.toReal_ofReal (integral_nonneg fun _ => (Real.exp_pos _).le)]

omit [DecidableEq X] in
private theorem logPartition_eq (J : Matrix X X ℝ) :
    logPartition J = logLaplace (ferroLaw ⊤ 1 J 0) (fun x φ => φ x) := by
  funext h
  simp only [logPartition, logLaplace, partition_eq_integral]
  rw [integral_ferroLaw ENNReal.zero_lt_top]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  change Real.exp (ferroExponent J h φ) = Real.exp (∑ x, h x * φ x) * Real.exp (ferroExponent J 0 φ)
  rw [← Real.exp_add]
  congr 1
  simp [ferroExponent, add_comm]

omit [DecidableEq X] in
private theorem ising_eq_tilted (J : Matrix X X ℝ) (h : X → ℝ) :
    ferroLaw ⊤ 1 J h = (ferroRef ⊤ 1 X).tilted (ferroExponent J h) := by
  have hp := integral_exp_ferroExponent_pos ENNReal.zero_lt_top 1 J h
  rw [ferroLaw, ferroMeasure_eq, ferroPartition_eq_ofReal ENNReal.zero_lt_top, Measure.tilted, ← withDensity_smul _ (by fun_prop)]
  congr 1
  funext φ
  rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 hp.le), ENNReal.ofReal_inv_of_pos hp]

omit [DecidableEq X] in
public theorem tilt_field (J : Matrix X X ℝ) (h : X → ℝ) :
    (ferroLaw ⊤ 1 J 0).tilted (fun φ => ∑ x, h x * φ x) = ferroLaw ⊤ 1 J h := by
  rw [ising_eq_tilted J 0, ising_eq_tilted J h,
    tilted_tilted (integrable_mul_exp_ferroExponent ENNReal.zero_lt_top 1 J 0 continuous_const (expBounded_const 1)
      |>.congr (.of_forall fun φ => one_mul (Real.exp (ferroExponent J 0 φ))))]
  congr 1
  funext φ
  simp [ferroExponent]

public theorem logPartition_smooth (J : Matrix X X ℝ) : ContDiff ℝ ∞ (logPartition J) := by
  rw [logPartition_eq]
  have instPartitionProbability : IsProbabilityMeasure (ferroLaw ⊤ 1 J 0) := isProbabilityMeasure_ferroLaw_top 1 J 0
  exact (jointCumulantDerivative (X → ℝ) (ferroLaw ⊤ 1 J 0) X (fun x φ => φ x)
    (fun x => (measurable_pi_apply x).aemeasurable) (fun _ => integrable_ferroLaw_top 1 J 0 _)).1

public theorem psi_smooth (J : Matrix X X ℝ) : ContDiff ℝ ∞ (psi J) :=
  ((Complex.ofRealCLM.contDiff : ContDiff ℝ ∞ (Complex.ofReal : ℝ → ℂ)).comp (logPartition_smooth J)).neg

public theorem psi_zero (J : Matrix X X ℝ) : psi J 0 = 0 := by
  have hp := (sum_signWeight_pos 1 J 0).ne'
  simp [psi, logPartition, ferroPartition_top_toReal, hp]

omit [Fintype X] in
public theorem negLogLaplace_jet {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {κ : Type} [Fintype κ] [DecidableEq κ] (F : κ → Ω → ℝ) (hm : ∀ i, AEMeasurable (F i) μ)
    (hi : ∀ t : κ → ℝ, Integrable (fun φ => Real.exp (∑ i, t i * F i φ)) μ)
    (h : κ → ℝ) {n : ℕ} (hn : 1 ≤ n) (x : Fin n → κ) :
    jet (List.ofFn fun i => basis (x i)).reverse (fun h => -(logLaplace μ F h : ℂ)) h =
      -Complex.I ^ n * (jointCumulant (μ.tilted (fun φ => ∑ i, h i * F i φ)) (fun i => F (x i)) : ℂ) := by
  have hd := jointCumulantDerivative Ω μ κ F hm hi
  have he := (hd.2 n hn x h).2
  have hf : ContDiff ℝ ∞ (fun h => -(logLaplace μ F h : ℂ)) :=
    ((Complex.ofRealCLM.contDiff : ContDiff ℝ ∞ (Complex.ofReal : ℝ → ℂ)).comp hd.1).neg
  rw [jet_iterated n _ hf]
  have he' : (fun h => -(logLaplace μ F h : ℂ)) = (-Complex.ofRealCLM) ∘ logLaplace μ F := rfl
  rw [he', ContinuousLinearMap.iteratedFDeriv_comp_left _ (hd.1.contDiffAt.of_le (by simp : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))) le_rfl]
  change Complex.I ^ n * (-(iteratedFDeriv ℝ n (logLaplace μ F) h (fun i => Pi.single (x i) 1) : ℂ)) = _
  rw [he, mul_neg, neg_mul]

public theorem psi_jet (J : Matrix X X ℝ) (h : X → ℝ) {n : ℕ} (hn : 1 ≤ n) (x : Fin n → X) :
    jet (List.ofFn fun i => basis (x i)).reverse (psi J) h =
      -Complex.I ^ n * (jointCumulant (ferroLaw ⊤ 1 J h) (fun i φ => φ (x i)) : ℂ) := by
  have instCumulantProbability : IsProbabilityMeasure (ferroLaw ⊤ 1 J 0) := isProbabilityMeasure_ferroLaw_top 1 J 0
  have he := negLogLaplace_jet (μ := ferroLaw ⊤ 1 J 0) (fun i φ => φ i)
    (fun i => (measurable_pi_apply i).aemeasurable) (fun _ => integrable_ferroLaw_top 1 J 0 _) h hn x
  rwa [tilt_field, ← logPartition_eq] at he

public theorem direction_psi (J : Matrix X X ℝ) (x : X) (h : X → ℝ) :
    direction (basis x) (psi J) h = -Complex.I * (∫ φ, φ x ∂ferroLaw ⊤ 1 J h : ℝ) := by
  have he := psi_jet J h (n := 1) le_rfl (fun _ => x)
  simpa [List.ofFn_succ, jet, jointCumulant_fin_one] using he

public theorem direction_direction_psi (J : Matrix X X ℝ) (x y : X) (h : X → ℝ) :
    direction (basis x) (direction (basis y) (psi J)) h =
      (cov[fun φ => φ x, fun φ => φ y; ferroLaw ⊤ 1 J h] : ℂ) := by
  have instPairProbability : IsProbabilityMeasure (ferroLaw ⊤ 1 J h) := isProbabilityMeasure_ferroLaw_top 1 J h
  have he := psi_jet J h (n := 2) (by decide) ![x, y]
  have hl (z : X) : MemLp (fun φ : X → ℝ => φ z) 2 (ferroLaw ⊤ 1 J h) :=
    (memLp_two_iff_integrable_sq (measurable_pi_apply z).aestronglyMeasurable).2 (integrable_ferroLaw_top 1 J h _)
  rw [jointCumulant_fin_two] at he
  rw [covariance_eq_sub (hl x) (hl y)]
  simpa [List.ofFn_succ, jet, Complex.I_sq, Matrix.cons_val_zero, Matrix.cons_val_one] using he

/-- The field after setting the coordinates at the cut sites to zero. -/
@[expose] public def maskL (S : Finset X) : (X → ℝ) →L[ℝ] (X → ℝ) :=
  ContinuousLinearMap.pi fun x => if x ∈ S then 0 else ContinuousLinearMap.proj x

omit [Fintype X] in
public theorem maskL_eq (S : Finset X) (h : X → ℝ) : maskL S h = mask S h := by
  funext x
  by_cases hx : x ∈ S <;> simp [maskL, mask, hx]

omit [Fintype X] in
public theorem maskL_basis (S : Finset X) (x : X) : maskL S (basis x) = if x ∈ S then 0 else basis x := by
  rw [maskL_eq]
  funext y
  by_cases he : y = x
  · subst y
    by_cases h : x ∈ S <;> simp [h, mask, basis]
  · have hb : basis x y = 0 := Pi.single_eq_of_ne he 1
    by_cases h : x ∈ S <;> by_cases hy : y ∈ S <;> simp [mask, h, hy, hb]

end Phi44Eps.Proofs.CumulantSigns
