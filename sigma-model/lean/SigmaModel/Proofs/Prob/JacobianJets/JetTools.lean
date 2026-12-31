module

public import SigmaModel.Proofs.Tools.Jet.Products
public import Mathlib.LinearAlgebra.Determinant

/-!
# Pointwise jets of finite arrays and determinants
Tools for ProbSphereJacobianJets, P2:L2033.
-/

public section

namespace SigmaModel.ProbJacobianJets

open LiftFlatScore Filter

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The supremum norm on a finite product retains the coordinate jet bound. -/
theorem jetAt_pi {ι : Type*} [Fintype ι] {r : ℕ} {f : E → ι → V} {x : E} {A : ℝ}
    (hA : 0 ≤ A) (h : ∀ i, JetAt r (fun y => f y i) x A) : JetAt r f x A := by
  have hs : ContDiffAt ℝ r f x := contDiffAt_pi.mpr fun i => (h i).smooth
  refine ⟨hs, fun j hj => ContinuousMultilinearMap.opNorm_le_bound hA fun m => ?_⟩
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  let p : (ι → V) →L[ℝ] V := ContinuousLinearMap.proj i
  have he := p.iteratedFDeriv_comp_left hs (i := j) (by exact_mod_cast hj)
  have he' := congrArg (fun L : E [×j]→L[ℝ] V => L m) he
  change iteratedFDeriv ℝ j (fun y => f y i) x m =
    iteratedFDeriv ℝ j f x m i at he'
  rw [← he']
  exact ((iteratedFDeriv ℝ j (fun y => f y i) x).le_opNorm m).trans
    (mul_le_mul_of_nonneg_right ((h i).norm_le j hj) (by positivity))

/-- Losing one derivative gives a jet of the Fréchet derivative with the same bound. -/
theorem jetAt_fderiv {r : ℕ} {f : E → V} {x : E} {A : ℝ}
    (h : JetAt (r + 1) f x A) : JetAt r (fderiv ℝ f) x A := by
  refine ⟨h.smooth.fderiv_right (by exact_mod_cast le_rfl), fun j hj => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact h.norm_le (j + 1) (Nat.succ_le_succ hj)

/-- The absolute value retains jets at points where the function is nonzero. -/
theorem jetAt_abs {r : ℕ} {f : E → ℝ} {x : E} {A : ℝ}
    (h : JetAt r f x A) (hne : f x ≠ 0) : JetAt r (fun y => |f y|) x A := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hn : JetAt r (fun y => -f y) x A := by
      refine ⟨h.smooth.neg, fun j hj => ?_⟩
      change ‖iteratedFDeriv ℝ j (-f) x‖ ≤ A
      rw [iteratedFDeriv_neg_apply, norm_neg]
      exact h.norm_le j hj
    apply hn.congr
    filter_upwards [h.smooth.continuousAt.eventually_lt continuousAt_const hneg] with y hy
    exact abs_of_neg hy
  · apply h.congr
    filter_upwards [continuousAt_const.eventually_lt h.smooth.continuousAt hpos] with y hy
    exact abs_of_pos hy

/-- A matrix with uniformly bounded entry jets has determinant jets bounded by
a constant depending only on the size bound and derivative order. -/
theorem jetAt_det {ι : Type*} [Fintype ι] [DecidableEq ι] {r D : ℕ}
    {M : E → Matrix ι ι ℝ} {x : E} {A : ℝ} (hD : Fintype.card ι ≤ D)
    (h : ∀ i j, JetAt r (fun y => M y i j) x A) :
    JetAt r (fun y => (M y).det) x
      ((D.factorial : ℝ) * (max 1 (D : ℝ)) ^ r * (max 1 A) ^ D) := by
  classical
  simp only [Matrix.det_apply]
  let P := (max 1 (D : ℝ)) ^ r * (max 1 A) ^ D
  have hp (σ : Equiv.Perm ι) : JetAt r (fun y => ∏ i, M y (σ i) i) x P := by
    apply (Tools.jetAt_finset_prod Finset.univ
      (fun i _ => (h (σ i) i).mono (le_max_right 1 A))).mono
    simp only [Finset.card_univ, Finset.prod_const]
    apply mul_le_mul
    · exact pow_le_pow_left₀ (by positivity) (max_le_max le_rfl (by exact_mod_cast hD)) _
    · exact pow_le_pow_right₀ (le_max_left 1 A) hD
    · positivity
    · positivity
  have ht (σ : Equiv.Perm ι) :
      JetAt r (fun y => Equiv.Perm.sign σ • ∏ i, M y (σ i) i) x P := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · simpa only [hs, one_smul] using hp σ
    · have hh := (hp σ).smul (-1 : ℝ)
      simpa only [hs, Units.smul_def, Units.val_neg, Units.val_one, neg_smul,
        one_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul] using hh
  apply (JetAt.sum Finset.univ fun σ _ => ht σ).mono
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hD) (by positivity [P])

/-- Continuous bilinear evaluation of a jet of linear maps on a vector jet. -/
theorem jetAt_clm_apply {D U W : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {r : ℕ} {x : D} {L : D → U →L[ℝ] W} {v : D → U} {A B : ℝ}
    (hL : JetAt r L x A) (hv : JetAt r v x B) :
    JetAt r (fun y => L y (v y)) x (2 ^ r * A * B) := by
  let ev : (U →L[ℝ] W) →L[ℝ] U →L[ℝ] W := (ContinuousLinearMap.apply ℝ W).flip
  have he : ‖ev‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun l => by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    simpa only [ev, ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply,
      one_mul] using l.le_opNorm w
  apply (hL.bilinear hv ev).mono
  calc
    _ ≤ 2 ^ r * 1 * A * B := by
      gcongr <;> first | exact hL.nonneg | exact hv.nonneg
    _ = _ := by rw [mul_one]

end SigmaModel.ProbJacobianJets
