module

public import Phi44.Statements.S7b.MixtureCoercivity
public import Phi44.Statements.Foundations.S7.CapacityNormalization
public import Phi44.Proofs.S7.Coercive.Forms
import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S7b.Adm.Calculus
import Phi44.Proofs.Closed.ProofsGaussianReferenceInequalities
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Forms, covariance and observation coefficients for Step 6

The Hessian of the conditional potential, paper line 1236, includes
the block quadratic. Its screened lower bound gives Gaussian
coordinate variances bounded uniformly in the torus and block size.
-/

open Filter MeasureTheory Finset
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]

private theorem ordFive_square_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (a : ℝ) (x : E) (v : Fin 2 → E) :
    iteratedFDeriv ℝ 2 (fun z => 1 / 2 * (L z - a) ^ 2) x v = L (v 0) * L (v 1) := by
  let G (z : E) := 1 / 2 * (L z - a) ^ 2
  have hD (z : E) : HasFDerivAt G ((L z - a) • L) z := by
    have h := (((L.hasFDerivAt (x := z)).sub_const a).pow 2).const_mul (1 / 2 : ℝ)
    convert h using 1
    ext w
    simp only [smul_apply, smul_eq_mul]
    ring
  rw [iteratedFDeriv_two_apply]
  change fderiv ℝ (fderiv ℝ G) x (v 0) (v 1) = _
  rw [show fderiv ℝ G = (fun z => (L z - a) • L) from funext fun z => (hD z).fderiv]
  have h : HasFDerivAt (fun z => (L z - a) • L) (L.smulRight L) x :=
    (L.hasFDerivAt.sub_const a).smul_const L
  rw [h.fderiv]
  rw [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]

/-- The conditional potential has Hessian `V'' + TᵀT`. -/
public theorem ordFive_potential_hessian {V : TorusField (b * N) → ℝ}
    (hV : ContDiff ℝ ∞ V) (p : TorusField N) :
    ContDiff ℝ ∞ (conditionalPotential b V p) ∧
      ∀ x, hessian (conditionalPotential b V p) x = hessian V x + (blockAvg b N)ᵀ * blockAvg b N := by
  let T := blockAvg b N
  let L (y : TorusSite N) : TorusField (b * N) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj y).comp T.mulVecLin.toContinuousLinearMap
  have hL (y : TorusSite N) (z : TorusField (b * N)) : L y z = (T *ᵥ z) y := rfl
  let Q (y : TorusSite N) (z : TorusField (b * N)) := 1 / 2 * (L y z - p y) ^ 2
  have hQ (y : TorusSite N) : ContDiff ℝ ∞ (Q y) := by
    have hl : ContDiff ℝ ∞ (fun z => L y z - p y) := (L y).contDiff.sub contDiff_const
    exact (hl.pow 2).const_smul (1 / 2 : ℝ)
  have hp : conditionalPotential b V p = fun z => V z + ∑ y, Q y z := by
    funext z
    simp only [conditionalPotential, Finset.mul_sum, Q, hL, T]
  rw [hp]
  have hsum : ContDiff ℝ ∞ (fun z => ∑ y, Q y z) := ContDiff.sum fun y _ => hQ y
  have htwo : (2 : WithTop ℕ∞) ≤ ∞ := by simp
  refine ⟨hV.add hsum, fun x => ?_⟩
  ext i j
  simp only [hessian, Matrix.of_apply, derivEntry, Matrix.add_apply]
  rw [fun_iteratedFDeriv_add_apply (hV.of_le htwo).contDiffAt (hsum.of_le htwo).contDiffAt, add_apply,
    iteratedFDeriv_fun_sum_apply (fun y _ => ((hQ y).of_le htwo).contDiffAt), _root_.sum_apply]
  congr 1
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun y _ => ?_
  change iteratedFDeriv ℝ 2 (fun z => 1 / 2 * (L y z - p y) ^ 2) x _ = _
  rw [ordFive_square_entry]
  simp only [hL, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply, Matrix.transpose_apply, T]

/-- A screened form bound for a mixture supplies the uniform Hessian
bound needed by the exact cumulant identities. -/
public theorem ordFive_coercive_potential {V : TorusField (b * N) → ℝ} (hV : ContDiff ℝ ∞ V)
    {c : ℝ} (hc : 0 ≤ c)
    (hco : ∀ x f : TorusField (b * N), c * coerciveEnergy b f ≤
      f ⬝ᵥ ((hessian V x + (blockAvg b N)ᵀ * blockAvg b N) *ᵥ f))
    (p : TorusField N) :
    ContDiff ℝ ∞ (conditionalPotential b V p) ∧
      HessianGE (c * ((b : ℝ) ^ 2)⁻¹) (conditionalPotential b V p) := by
  obtain ⟨hs, he⟩ := ordFive_potential_hessian hV p
  refine ⟨hs, (adm_hessian_ge_iff hs _).mpr fun x f => ?_⟩
  rw [he]
  refine le_trans ?_ (hco x f)
  rw [coercive_energy_eq, coerciveMass, mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (coercive_laplacian_nonneg f)) hc

/-- Attainment and the weight range for the capacity at the mode. -/
public theorem ordFive_capacity_normalize (hcap : CapacityNormalization.Stmt)
    (hb : 3 ≤ b) (hodd : Odd b) (heven : Even N) {ϱ δ γ Λ : ℝ} (hγ : 0 ≤ γ)
    {D : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ} {w : TorusField (b * N)}
    (hw : IsWeight w) (hD : CurvatureBounds γ δ Λ ϱ D w) :
    CapacityAttained b ϱ δ D w ∧ IsWeight (capacityWeight b ϱ δ D w) := by
  have h : FormLE 0 (D - δ • weightedLaplacian ϱ w) := by
    intro f
    have hc := hD.1 f
    change coerciveQ (γ • Matrix.diagonal w + δ • weightedLaplacian ϱ w) f ≤ coerciveQ D f at hc
    change coerciveQ 0 f ≤ coerciveQ (D - δ • weightedLaplacian ϱ w) f
    rw [coercive_qadd, coercive_qsmul, coercive_qsmul] at hc
    rw [coercive_qsub, coercive_qsmul]
    have hn : 0 ≤ coerciveQ (Matrix.diagonal w) f := by
      unfold coerciveQ
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact sum_nonneg fun x _ => by nlinarith only [mul_nonneg (hw x).1 (sq_nonneg (f x))]
    have h0 : coerciveQ 0 f = 0 := by simp [coerciveQ]
    rw [h0]
    linarith only [hc, mul_nonneg hγ hn]
  exact ⟨(hcap b hb hodd N heven ϱ δ D w h).1, (hcap b hb hodd N heven ϱ δ D w h).2.1⟩

omit [NeZero b] [NeZero N] in
/-- The transpose of the block average satisfies the column input bound
of Corollary 7.12. -/
public theorem ordFive_block_bound (hb : 3 ≤ b) {c₀ : ℝ} (hc₀ : c₀ ≤ 1)
    (x : TorusSite (b * N)) (y : TorusSite N) :
    |blockAvg b N y x| ≤ Real.exp (-c₀ * torusDist x (scaleSite b y) / b) := by
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hp : (0 : ℝ) < b := by linarith
  rw [blockAvg, Matrix.of_apply]
  split_ifs with h
  · rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ (3 ^ 3 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hb' 3)
      _ ≤ Real.exp (-1) := by
        rw [Real.exp_neg]
        apply inv_anti₀ (Real.exp_pos _)
        exact Real.exp_one_lt_d9.le.trans (by norm_num)
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [le_div_iff₀ hp, neg_one_mul, neg_mul, neg_le_neg_iff]
        exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) hc₀).trans (coercive_block_radius y x h)
  · rw [abs_zero]
    exact Real.exp_nonneg _

/-- The diagonal of the inverse screened form is bounded by an absolute
constant divided by the coercivity coefficient. -/
public theorem ordFive_inverse_diagonal {c : ℝ} (hc : 0 < c) :
    ∃ B > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N]
      (A : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ), A.PosDef →
      (∀ f, c * coerciveEnergy b f ≤ f ⬝ᵥ (A *ᵥ f)) →
      ∀ x, A⁻¹ x x ≤ B := by
  obtain ⟨H, hH, hSob⟩ := gaussianReferenceInequalities.2
  refine ⟨H / c, div_pos hH hc, ?_⟩
  intro b N _ _ A hA hco x
  let f : TorusField (b * N) := A⁻¹ *ᵥ Pi.single x 1
  have hf : A *ᵥ f = Pi.single x 1 := by
    change A *ᵥ (A⁻¹ *ᵥ Pi.single x 1) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit),
      Matrix.one_mulVec]
  have hfx : f x = A⁻¹ x x := by simp [f]
  have hAm : c * coerciveEnergy b f ≤ f x := by
    simpa only [hf, dotProduct_single_one] using hco f
  have hN : b ≤ b * N := Nat.le_mul_of_pos_right _ (NeZero.pos _)
  have he := hSob b (show 1 ≤ b from NeZero.pos b) (b * N) hN x f
  have hh : √(∑ y, f y ^ 4) ≤ H * coerciveEnergy b f := by
    refine le_trans (le_add_of_nonneg_right ?_) he
    exact sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsq : f x ^ 2 ≤ √(∑ y, f y ^ 4) := by
    have hsingle : f x ^ 4 ≤ ∑ y, f y ^ 4 :=
      single_le_sum (f := fun y => f y ^ 4) (fun y _ => by positivity) (mem_univ x)
    simpa only [show f x ^ 4 = (f x ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)] using Real.sqrt_le_sqrt hsingle
  rw [← hfx]
  by_cases hx : 0 < f x
  · have hlast : f x ^ 2 ≤ (H / c) * f x :=
      hsq.trans (hh.trans (by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]
        linarith only [mul_le_mul_of_nonneg_left hAm hH.le]))
    exact le_of_mul_le_mul_right (by simpa only [pow_two] using hlast) hx
  · exact (le_of_not_gt hx).trans (div_pos hH hc).le

end Phi44.Proofs
