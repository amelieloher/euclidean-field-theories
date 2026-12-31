module

public import Phi44Eps.Proofs.Foundations.HeatBath.Flip
import Phi44Eps.Proofs.Foundations.HeatBath.Exp

/-!
# The heat-bath dynamics of one spin

Paper `paper/phi44eps.tex`, lines 9376–9405. The equation `∂ₜ P_t f = L P_t f`, and e.heatbath.flip for the function `φ(y)`: `δ(P_t φ(y))(x) ≤ 2√b e^{-t} e^{tbJ}(x,y)`.
-/

public section

open scoped Matrix

namespace Phi44Eps.Proofs.HeatBath

variable {X : Type*} [Fintype X] [DecidableEq X] (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ)

theorem isingHeatBath_zero : isingHeatBath b J h 0 = 1 := by rw [isingHeatBath, zero_smul, NormedSpace.exp_zero]

theorem hasDerivAt_isingHeatBath (t : ℝ) (σ τ : X → Bool) : HasDerivAt (fun s => isingHeatBath b J h s σ τ) ((isingHeatBath b J h t * isingRate b J h) σ τ) t :=
  hasDerivAt_exp_smul_apply (isingRate b J h) t σ τ

theorem isingHeatBath_mul_comm (t : ℝ) : isingHeatBath b J h t * isingRate b J h = isingRate b J h * isingHeatBath b J h t := commute_exp_smul _ t

theorem continuous_isingHeatBath_apply (σ τ : X → Bool) : Continuous fun s => isingHeatBath b J h s σ τ := continuous_exp_smul_apply _ σ τ

theorem continuous_isingHeatBath_mulVec (f : (X → Bool) → ℝ) (σ : X → Bool) : Continuous fun s => (isingHeatBath b J h s *ᵥ f) σ :=
  continuous_finsetSum _ fun τ _ => (continuous_isingHeatBath_apply b J h σ τ).mul continuous_const

/-- The equation `∂ₜ P_t f = L P_t f`. -/
theorem hasDerivAt_isingHeatBath_mulVec (t : ℝ) (f : (X → Bool) → ℝ) (σ : X → Bool) :
    HasDerivAt (fun s => (isingHeatBath b J h s *ᵥ f) σ) ((isingRate b J h *ᵥ (isingHeatBath b J h t *ᵥ f)) σ) t := by
  rw [Matrix.mulVec_mulVec, ← isingHeatBath_mul_comm]
  exact HasDerivAt.fun_sum fun τ _ => (hasDerivAt_isingHeatBath b J h t σ τ).mul_const (f τ)

omit [Fintype X] in
theorem flipChange_spin_le (y z : X) : flipChange (fun σ => spinField b σ y) z ≤ 2 * √b * Pi.single (M := fun _ => ℝ) y 1 z := by
  refine flipChange_le fun σ => ?_
  have hs := Real.sqrt_nonneg b
  rcases eq_or_ne z y with rfl | hz
  · simp only [spinField_apply, Function.update_self, spinValue, ite_true, Bool.false_eq_true, ite_false, Pi.single_eq_same]
    rw [abs_of_nonneg (by linarith)]
    linarith
  · simp only [spinField_apply, Function.update_of_ne hz.symm, sub_self, abs_zero, Pi.single_eq_of_ne hz, mul_zero, le_refl]

variable {b J}

theorem bond_exp_nonneg (hb : 0 ≤ b) (hJ : IsFerromagnetic J) {t : ℝ} (ht : 0 ≤ t) (x y : X) : 0 ≤ NormedSpace.exp ((t * b) • bondMatrix J) x y :=
  exp_apply_nonneg (fun i j => mul_nonneg (mul_nonneg ht hb) (bondMatrix_nonneg hJ i j)) x y

/-- e.heatbath.flip for one spin. -/
theorem flipChange_isingHeatBath_spin_le (hb : 0 ≤ b) (hJ : IsFerromagnetic J) {t : ℝ} (ht : 0 ≤ t) (x y : X) :
    flipChange (isingHeatBath b J h t *ᵥ fun σ => spinField b σ y) x ≤ Real.exp (-t) * (2 * √b * NormedSpace.exp ((t * b) • bondMatrix J) x y) := by
  refine (flipChange_isingHeatBath_le h hb hJ ht _ x).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  refine (mulVec_mono (bond_exp_nonneg hb hJ ht) (flipChange_spin_le b y) x).trans (le_of_eq ?_)
  have h1 : (fun z => 2 * √b * Pi.single (M := fun _ => ℝ) y 1 z) = (2 * √b) • (Pi.single y 1 : X → ℝ) := rfl
  rw [h1, Matrix.mulVec_smul, Pi.smul_apply, Matrix.mulVec_single_one, smul_eq_mul, Matrix.col_apply]

/-- The bound without the factor `e^{-t}`. -/
theorem flipChange_isingHeatBath_spin_le' (hb : 0 ≤ b) (hJ : IsFerromagnetic J) {t : ℝ} (ht : 0 ≤ t) (x y : X) :
    flipChange (isingHeatBath b J h t *ᵥ fun σ => spinField b σ y) x ≤ 2 * √b * NormedSpace.exp ((t * b) • bondMatrix J) x y :=
  (flipChange_isingHeatBath_spin_le h hb hJ ht x y).trans
    (mul_le_of_le_one_left (mul_nonneg (by positivity) (bond_exp_nonneg hb hJ ht x y)) (Real.exp_le_one_iff.2 (neg_nonpos.2 ht)))

theorem continuous_bond_exp (b : ℝ) (J : Matrix X X ℝ) (x y : X) : Continuous fun s : ℝ => NormedSpace.exp ((s * b) • bondMatrix J) x y := by
  simpa only [mul_smul] using continuous_exp_smul_apply (b • bondMatrix J) x y

end Phi44Eps.Proofs.HeatBath
