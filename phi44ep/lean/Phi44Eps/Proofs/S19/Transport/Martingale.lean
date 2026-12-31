module

public import Phi44Eps.Statements.S19.TransportStatements
import Phi44Eps.Proofs.S19.Transport.Block
import Phi44Eps.Proofs.S19.Transport.Growth
import Phi44Eps.Proofs.S19.Transport.PairLaw
import Phi44Eps.Proofs.S5.FieldCovariance.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith

/-!
# The martingale and the size of the transported vectors

Paper `paper/phi44eps.tex`, e.upper.mart and e.upper.convex, lines 8152–8171. The target is `transportMartingale`.
* e.upper.mart is e.upper.transport with `F = φ(x)`, since `d_r ρ = d_R`.
* e.upper.resolvent multiplied by `ρ` says that `v' = (1 - 𝓛_h)⁻¹ (ρ v + (D_{r,R}/d_r) u')`. The resolvent is a contraction of `L²`, `D_{r,R}/d_r` has nonnegative entries, and its rows and columns have the sum `1 - ρ`. So
  e.upper.convex follows from the convexity of the square. The paper takes the constant `ρ v` out of the resolvent first; this is not needed.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix InnerProductSpace

namespace Phi44Eps.Proofs

namespace Transport

open scoped MatrixOrder in
private theorem exists_factor {X : Type} [Fintype X] [DecidableEq X] {D : Matrix X X ℝ} (hD : D.PosSemidef) : ∃ b : Matrix X X ℝ, bᵀ * b = D := by
  obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hD.nonneg
  exact ⟨b, by rw [hb, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]⟩

/-- The resolvent is a contraction. -/
private theorem norm_resolvent_le {X : Type} [Fintype X] [DecidableEq X] (b : Matrix X X ℝ) (μ : Measure (X → ℝ)) (κ : ℝ) (f : Lp ℝ 2 μ) :
    ‖diffusionResolvent b μ κ f‖ ≤ ‖f‖ := by
  have h1 : ‖(WithLp.toLp 2 (f, 0) : GraphSpace μ)‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp
  have h2 : ‖(WithLp.toLp 2 (f, 0) : GraphSpace μ)‖ = ‖f‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  exact (WithLp.norm_fst_le _ _).trans (((formGraph b μ κ).norm_starProjection_apply_le _).trans_eq h2)

private theorem norm_toLp_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 μ) : ‖hf.toLp‖ ^ 2 = ∫ ω, f ω ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with ω h
  rw [h, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- The convexity of the square, for the weights `ρ` and `w`. -/
private theorem sq_convex {X : Type*} [Fintype X] {ρ : ℝ} {w : X → ℝ} (hρ : 0 ≤ ρ) (hw : ∀ y, 0 ≤ w y) (hs : ∑ y, w y = 1 - ρ) (a : ℝ) (c : X → ℝ) :
    (ρ * a + ∑ y, w y * c y) ^ 2 ≤ ρ * a ^ 2 + ∑ y, w y * c y ^ 2 := by
  set m := ρ * a + ∑ y, w y * c y with hm
  have h1 : 0 ≤ ρ * (a - m) ^ 2 + ∑ y, w y * (c y - m) ^ 2 := add_nonneg (mul_nonneg hρ (sq_nonneg _)) (Finset.sum_nonneg fun y _ => mul_nonneg (hw y) (sq_nonneg _))
  have h2 : ∑ y, w y * (c y - m) ^ 2 = ∑ y, w y * c y ^ 2 - 2 * m * ∑ y, w y * c y + m ^ 2 * ∑ y, w y := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h3 : ∑ y, w y * c y = m - ρ * a := by rw [hm]; ring
  rw [h2, hs, h3] at h1
  linarith only [h1]

/-- `cov(X_w, φ(x)) = (G w)(x)`. -/
private theorem covariance_coord {X : Type*} [Fintype X] {μ : Measure (X → ℝ)} [IsFiniteMeasure μ] (hμ : ∀ x, MemLp (fun φ : X → ℝ => φ x) 2 μ) (w : X → ℝ) (x : X) :
    cov[fieldPairing w, fun φ => φ x; μ] = (Matrix.of (fieldCov μ) *ᵥ w) x := by
  rw [fieldPairing_eq, covariance_fun_sum_left (fun y => (hμ y).const_mul (w y)) (hμ x)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [covariance_const_mul_left, covariance_comm, mul_comm]
  rfl

end Transport

open Transport

/-- **The martingale and the size of `v'`** (`Phi44Eps.TransportMartingale.Stmt`, e.upper.mart and e.upper.convex). -/
theorem transportMartingale : Phi44Eps.TransportMartingale.Stmt := by
  intro B hB h J hJ v
  have hg := hB.ferroParam.1
  have hd := d_pos hB
  have hP := isProbabilityMeasure_obs hB h
  have hPk := isProbabilityMeasure_law hB
  have hPR := isProbabilityMeasure_lawR hB h
  have hLk (k : B.Fld) (x : TorusSite B.N) : MemLp (fun φ : B.Fld => φ x) 2 (B.law k) := FieldCovariance.memLp_apply hg _ _ _ x
  have hLR (x : TorusSite B.N) : MemLp (fun φ : B.Fld => φ x) 2 (B.lawR h) := FieldCovariance.memLp_apply hg _ _ _ x
  -- the first moment
  have hu' (k : B.Fld) (x : TorusSite B.N) : B.u' J v k x = B.dR * cov[fieldPairing (J k *ᵥ v), fun φ => φ x; B.law k] := by
    rw [covariance_coord (hLk k), ← rho_mul hB, UpperBlock.u', UpperBlock.v', Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, mul_comm B.d]
    rfl
  have hmart (x : TorusSite B.N) : Integrable (fun k => B.u' J v k x) (B.obs h) ∧ ∫ k, B.u' J v k x ∂B.obs h = B.u h v x := by
    simp only [hu']
    refine ⟨(hJ.integrable v _ (isPolyC1_coord x)).const_mul _, ?_⟩
    rw [integral_const_mul, ← hJ.transport v _ (isPolyC1_coord x), covariance_coord hLR]
    rfl
  -- the second moments
  obtain ⟨b, hb⟩ := exists_factor (D_posDef hB).posSemidef
  have hres := hJ.resolvent b hb v
  choose hL₁ hL₂ hR using hres
  have hv'L (x : TorusSite B.N) : MemLp (fun k => B.v' J v k x) 2 (B.obs h) := (hL₁ x).const_mul B.ρ
  have hu'L (x : TorusSite B.N) : MemLp (fun k => B.u' J v k x) 2 (B.obs h) := by
    have hc : Continuous fun k => B.u' J v k x := by
      have h1 : Continuous fun k => B.d • (B.G k *ᵥ (B.ρ • (J k *ᵥ v))) :=
        ((continuous_G hB).matrix_mulVec ((hJ.continuous.matrix_mulVec continuous_const).const_smul B.ρ)).const_smul B.d
      exact (continuous_apply x).comp h1
    refine MemLp.of_bound hc.aestronglyMeasurable (B.d * ∑ y, B.G 0 x y * (B.ρ * (B.S⁻¹ *ᵥ fun z => |v z|) y)) (ae_of_all _ fun k => ?_)
    change ‖B.d * ∑ y, B.G k x y * (B.ρ * (J k *ᵥ v) y)‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg hd.le]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)) hd.le
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (G_nonneg hB k x y), Real.norm_of_nonneg (rho_nonneg hB)]
    exact mul_le_mul (G_le hB k x y) (mul_le_mul_of_nonneg_left (hJ.abs_le v k y) (rho_nonneg hB)) (mul_nonneg (rho_nonneg hB) (norm_nonneg _)) (G_nonneg hB 0 x y)
  have hv'I : Integrable (fun k => sqNorm (B.v' J v k)) (B.obs h) := integrable_finsetSum _ fun x _ => (hv'L x).integrable_sq
  have hu'I : Integrable (fun k => sqNorm (B.u' J v k)) (B.obs h) := integrable_finsetSum _ fun x _ => (hu'L x).integrable_sq
  refine ⟨hmart, hv'I, hu'I, ?_⟩
  -- the right side of the equation, multiplied by `ρ`
  have hright (k : B.Fld) (x : TorusSite B.N) : B.ρ * (v x + ((B.D * B.G k * J k) *ᵥ v) x) = B.ρ * v x + ∑ y, B.D x y / B.d * B.u' J v k y := by
    have h1 : ((B.D * B.G k * J k) *ᵥ v) x = ∑ y, B.D x y * (B.G k *ᵥ (J k *ᵥ v)) y := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rfl
    rw [mul_add, h1, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    have h2 : B.u' J v k y = B.d * (B.ρ * (B.G k *ᵥ (J k *ᵥ v)) y) := by
      rw [UpperBlock.u', UpperBlock.v', Matrix.mulVec_smul]
      rfl
    rw [h2, ← mul_assoc (B.D x y / B.d), div_mul_cancel₀ _ hd.ne']
    ring
  have hcomp (x : TorusSite B.N) : ∫ k, B.v' J v k x ^ 2 ∂B.obs h ≤ B.ρ * v x ^ 2 + ∑ y, B.D x y / B.d * ∫ k, B.u' J v k y ^ 2 ∂B.obs h := by
    have h1 : ‖(hL₁ x).toLp‖ ^ 2 ≤ ‖(hL₂ x).toLp‖ ^ 2 := by
      rw [hR x]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_resolvent_le _ _ _ _) 2
    rw [norm_toLp_sq, norm_toLp_sq] at h1
    have hi (y : TorusSite B.N) : Integrable (fun k => B.D x y / B.d * B.u' J v k y ^ 2) (B.obs h) := (hu'L y).integrable_sq.const_mul _
    have hw : ∑ y, B.D x y / B.d = 1 - B.ρ := by rw [← Finset.sum_div, D_row_sum hB, mul_div_cancel_right₀ _ hd.ne']
    calc ∫ k, B.v' J v k x ^ 2 ∂B.obs h = B.ρ ^ 2 * ∫ k, (J k *ᵥ v) x ^ 2 ∂B.obs h := by
          rw [← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun k => mul_pow _ _ _)
      _ ≤ B.ρ ^ 2 * ∫ k, (v x + ((B.D * B.G k * J k) *ᵥ v) x) ^ 2 ∂B.obs h := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = ∫ k, (B.ρ * v x + ∑ y, B.D x y / B.d * B.u' J v k y) ^ 2 ∂B.obs h := by
          rw [← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun k => by simp only [← hright, mul_pow])
      _ ≤ ∫ k, (B.ρ * v x ^ 2 + ∑ y, B.D x y / B.d * B.u' J v k y ^ 2) ∂B.obs h :=
          integral_mono_of_nonneg (ae_of_all _ fun k => sq_nonneg _) ((integrable_const _).add (integrable_finsetSum _ fun y _ => hi y))
            (ae_of_all _ fun k => sq_convex (rho_nonneg hB) (fun y => div_nonneg (D_nonneg hB x y) hd.le) hw _ _)
      _ = _ := by
          rw [integral_add (integrable_const _) (integrable_finsetSum _ fun y _ => hi y), integral_const, probReal_univ, one_smul, integral_finsetSum _ fun y _ => hi y]
          simp only [integral_const_mul]
  calc ∫ k, sqNorm (B.v' J v k) ∂B.obs h = ∑ x, ∫ k, B.v' J v k x ^ 2 ∂B.obs h := integral_finsetSum _ fun x _ => (hv'L x).integrable_sq
    _ ≤ ∑ x, (B.ρ * v x ^ 2 + ∑ y, B.D x y / B.d * ∫ k, B.u' J v k y ^ 2 ∂B.obs h) := Finset.sum_le_sum fun x _ => hcomp x
    _ = B.ρ * sqNorm v + (1 - B.ρ) * ∑ y, ∫ k, B.u' J v k y ^ 2 ∂B.obs h := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
        simp only [← Finset.sum_mul, ← Finset.sum_div, D_col_sum hB, mul_div_cancel_right₀ _ hd.ne', ← Finset.mul_sum]
        rfl
    _ = _ := by
        congr 2
        exact (integral_finsetSum _ fun x _ => (hu'L x).integrable_sq).symm

end Phi44Eps.Proofs
