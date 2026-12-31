module

public import Phi44.Statements.S7.GaussianReference
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The mass derivative of the Gaussian reference precision

Paper lines 647–652. The two inversions each contribute a minus sign.
-/

open scoped Matrix
open Filter

namespace Phi44.Proofs

private theorem entry_deriv_mul {ι κ μ : Type*} [Fintype κ]
    {A : ℝ → Matrix ι κ ℝ} {B : ℝ → Matrix κ μ ℝ}
    {dA : Matrix ι κ ℝ} {dB : Matrix κ μ ℝ} {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun r => A r i j) (dA i j) t)
    (hB : ∀ i j, HasDerivAt (fun r => B r i j) (dB i j) t) (i : ι) (j : μ) :
    HasDerivAt (fun r => (A r * B r) i j) ((dA * B t + A t * dB) i j) t := by
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hA i k).mul (hB k j)

private theorem entry_deriv_add {ι κ : Type*}
    {A B : ℝ → Matrix ι κ ℝ} {dA dB : Matrix ι κ ℝ} {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun r => A r i j) (dA i j) t)
    (hB : ∀ i j, HasDerivAt (fun r => B r i j) (dB i j) t) (i : ι) (j : κ) :
    HasDerivAt (fun r => (A r + B r) i j) ((dA + dB) i j) t :=
  (hA i j).add (hB i j)

private theorem det_differentiableAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} {t : ℝ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun r => A r i j) t) :
    DifferentiableAt ℝ (fun r => (A r).det) t := by
  simp only [Matrix.det_apply']
  exact DifferentiableAt.fun_sum fun σ _ =>
    DifferentiableAt.mul (differentiableAt_const _) (DifferentiableAt.fun_finsetProd fun i _ => hA (σ i) i)

private theorem inv_entry_differentiableAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} {t : ℝ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun r => A r i j) t)
    (ht : (A t).det ≠ 0) (i j : ι) :
    DifferentiableAt ℝ (fun r => (A r)⁻¹ i j) t := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  apply DifferentiableAt.mul ((det_differentiableAt hA).inv ht)
  apply det_differentiableAt
  intro k l
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact differentiableAt_const _
  · exact hA k l

private theorem entry_deriv_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} {dA : Matrix ι ι ℝ} {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun r => A r i j) (dA i j) t)
    (ht : IsUnit (A t).det) (i j : ι) :
    HasDerivAt (fun r => (A r)⁻¹ i j) ((-(A t)⁻¹ * dA * (A t)⁻¹) i j) t := by
  let dB : Matrix ι ι ℝ := Matrix.of fun i j => deriv (fun r => (A r)⁻¹ i j) t
  have hB (i j : ι) : HasDerivAt (fun r => (A r)⁻¹ i j) (dB i j) t :=
    (inv_entry_differentiableAt (fun k l => (hA k l).differentiableAt) ht.ne_zero i j).hasDerivAt
  have hne : ∀ᶠ r in nhds t, (A r).det ≠ 0 :=
    (det_differentiableAt (fun k l => (hA k l).differentiableAt)).continuousAt.eventually_ne ht.ne_zero
  have hd : dA * (A t)⁻¹ + A t * dB = 0 := by
    ext k l
    have hprod := entry_deriv_mul hA hB k l
    have hconst : HasDerivAt (fun _ : ℝ => (1 : Matrix ι ι ℝ) k l) 0 t :=
      hasDerivAt_const _ _
    have hlocal : (fun r => (A r * (A r)⁻¹) k l) =ᶠ[nhds t]
        (fun _ => (1 : Matrix ι ι ℝ) k l) :=
      hne.mono fun r hr => congrArg (fun M : Matrix ι ι ℝ => M k l)
        (Matrix.mul_nonsing_inv _ (Ne.isUnit hr))
    exact (hprod.congr_of_eventuallyEq hlocal.symm).unique hconst
  have hdB : dB = -(A t)⁻¹ * dA * (A t)⁻¹ := by
    have h := congrArg (fun M : Matrix ι ι ℝ => (A t)⁻¹ * M) hd
    rw [Matrix.mul_add, ← Matrix.mul_assoc ((A t)⁻¹) (A t) dB,
      Matrix.nonsing_inv_mul _ ht, Matrix.one_mul, Matrix.mul_zero] at h
    rw [eq_neg_of_add_eq_zero_right h, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc]
  rw [← hdB]
  exact hB i j

private def refSiteEquiv {P Q : ℕ} (h : P = Q) : TorusSite P ≃ TorusSite Q := by
  subst Q
  exact Equiv.refl _

private theorem refSiteEquiv_apply_cast {P Q : ℕ} [NeZero P] (h : P = Q)
    (y : TorusSite P) (k : Fin 4) :
    refSiteEquiv h y k = ((y k).val : ZMod Q) := by
  subst Q
  exact (ZMod.natCast_zmod_val (y k)).symm

private theorem cdist_eq_zero {P : ℕ} {a b : ZMod P} : cdist a b = 0 ↔ a = b := by
  simp only [cdist, min_eq_zero, ZMod.val_eq_zero, sub_eq_zero, eq_comm (a := b), or_self]

private theorem blockAvg_one (N : ℕ) [NeZero N] :
    blockAvg 1 N = (1 : Matrix (TorusSite (1 * N)) (TorusSite (1 * N)) ℝ).submatrix
      (refSiteEquiv (Nat.one_mul N).symm) id := by
  classical
  ext y x
  have hs : scaleSite 1 y = refSiteEquiv (Nat.one_mul N).symm y := by
    funext k
    simp only [scaleSite, Nat.mul_one, refSiteEquiv_apply_cast]
  have hb : inBlock 1 y x ↔ x = scaleSite 1 y := by
    unfold inBlock torusDistInf
    norm_num only [Nat.cast_one]
    have hzero (n : ℕ) : (n : ℝ) < 1 / 2 ↔ n = 0 := by
      rcases n with _ | n
      · norm_num
      · have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        simp only [Nat.succ_ne_zero, iff_false]
        linarith
    rw [hzero]
    change Finset.univ.sup _ = ⊥ ↔ _
    rw [Finset.sup_eq_bot_iff]
    simp only [Finset.mem_univ, true_implies, Nat.bot_eq_zero, cdist_eq_zero, funext_iff]
  simp only [blockAvg, Matrix.of_apply, hb, hs, Nat.cast_one, one_pow, inv_one,
    Matrix.submatrix_apply, Matrix.one_apply, id_eq, eq_comm]

private theorem compress_one (s K : ℕ) [NeZero s] [NeZero K] (hs : s = 1) (ν u : ℝ) :
    blockAvg s K * (ν • (-laplacian (s * K) * (smoothing (s * K))⁻¹) +
      u • (1 : Matrix (TorusSite (s * K)) (TorusSite (s * K)) ℝ))⁻¹ * (blockAvg s K)ᵀ =
      (ν • (-laplacian K * (smoothing K)⁻¹) +
        u • (1 : Matrix (TorusSite K) (TorusSite K) ℝ))⁻¹ := by
  subst s
  let e := refSiteEquiv (Nat.one_mul K).symm
  have henergy (P Q : ℕ) [NeZero P] [NeZero Q] (h : P = Q) :
      (ν • (-laplacian Q * (smoothing Q)⁻¹) +
        u • (1 : Matrix (TorusSite Q) (TorusSite Q) ℝ)).submatrix
          (refSiteEquiv h) (refSiteEquiv h) =
        ν • (-laplacian P * (smoothing P)⁻¹) + u • 1 := by
    subst Q
    rfl
  rw [blockAvg_one, Matrix.transpose_submatrix, Matrix.transpose_one]
  let G := (ν • (-laplacian (1 * K) * (smoothing (1 * K))⁻¹) +
    u • (1 : Matrix (TorusSite (1 * K)) (TorusSite (1 * K)) ℝ))⁻¹
  change ((1 : Matrix (TorusSite (1 * K)) (TorusSite (1 * K)) ℝ).submatrix e id) * G *
    ((1 : Matrix (TorusSite (1 * K)) (TorusSite (1 * K)) ℝ).submatrix id e) = _
  have hleft := Matrix.one_submatrix_mul e (Equiv.refl _) G
  have hright := Matrix.mul_submatrix_one (Equiv.refl _) e (G.submatrix e id)
  simp only [Equiv.refl_symm, Equiv.coe_refl, Function.id_comp] at hleft hright
  rw [hleft, hright]
  simp only [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp]
  dsimp only [G]
  rw [← Matrix.inv_submatrix_equiv, henergy]

private theorem refCov_zero_eq (b K : ℕ) [NeZero b] [NeZero K] (ν u : ℝ) :
    refCov b 0 K ν u =
      (ν • (-laplacian K * (smoothing K)⁻¹) +
        u • (1 : Matrix (TorusSite K) (TorusSite K) ℝ))⁻¹ := by
  unfold refCov refEnergy
  simp only [pow_zero, one_pow, div_one, tau, Finset.range_zero, Finset.sum_empty, zero_smul, add_zero]
  exact compress_one (b ^ 0) K (pow_zero b) ν u

/-- The level-zero conditional mean is the fine covariance times the adjoint
block average times the level-m precision (paper line 647). -/
public theorem condMean_zero_eq (b m N : ℕ) [NeZero b] [NeZero N] (ν t : ℝ) :
    condMean b 0 m N ν t =
      (refEnergy b m N ν t)⁻¹ * (blockAvg (b ^ m) N)ᵀ * (refCov b m N ν t)⁻¹ := by
  simp only [condMean, Nat.sub_zero, refCov_zero_eq, refEnergy]

/-- Entrywise mass derivative of the level-m precision (paper line 652). -/
public theorem refPrecision_hasDerivAt_mass (b m N : ℕ) [NeZero b] [NeZero N]
    (ν t : ℝ) (hν : 0 < ν) (ht : 0 < t) (x y : TorusSite N) :
    HasDerivAt (fun r => (refCov b m N ν r)⁻¹ x y)
      ((((b : ℝ) ^ m) ^ 2)⁻¹ * ((condMean b 0 m N ν t)ᵀ * condMean b 0 m N ν t) x y) t := by
  let s := (((b : ℝ) ^ m) ^ 2)⁻¹
  let E := refEnergy b m N ν
  let T := blockAvg (b ^ m) N
  let C := refCov b m N ν
  have hpos := (referenceMatricesPosDef N).2 b m ν t hν ht
  have hE (i j : TorusSite (b ^ m * N)) :
      HasDerivAt (fun r => E r i j)
        ((s • (1 : Matrix (TorusSite (b ^ m * N)) (TorusSite (b ^ m * N)) ℝ)) i j) t := by
    simp only [E, refEnergy, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
    have hr := ((hasDerivAt_id t).mul_const s).mul_const
      ((1 : Matrix (TorusSite (b ^ m * N)) (TorusSite (b ^ m * N)) ℝ) i j)
    simpa only [s, id_eq, one_mul, Matrix.smul_apply, smul_eq_mul] using
      hr.const_add ((ν • (-laplacian (b ^ m * N) * (smoothing (b ^ m * N))⁻¹)) i j)
  have hG := entry_deriv_inv hE (Matrix.isUnit_iff_isUnit_det _ |>.1 hpos.1.isUnit)
  have hC := entry_deriv_add
    (entry_deriv_mul
      (entry_deriv_mul (A := fun _ => T) (dA := 0) (fun i j => hasDerivAt_const t (T i j)) hG)
      (B := fun _ => Tᵀ) (dB := 0) (fun i j => hasDerivAt_const t (Tᵀ i j)))
    (B := fun _ => tau b m • 1) (dB := 0) (fun i j => hasDerivAt_const t _)
  have hC' (i j : TorusSite N) :
      HasDerivAt (fun r => C r i j) ((-(s • (T * (E t)⁻¹ * (E t)⁻¹ * Tᵀ))) i j) t := by
    simpa only [C, refCov, T, E, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_apply,
      zero_add, add_zero, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_neg, Matrix.neg_mul, smul_neg, Matrix.mul_assoc] using hC i j
  have hInv := entry_deriv_inv hC' (Matrix.isUnit_iff_isUnit_det _ |>.1 hpos.2.isUnit) x y
  have hEt : (E t)⁻¹ᵀ = (E t)⁻¹ := hpos.1.isHermitian.inv.isSymm
  have hCt : (C t)⁻¹ᵀ = (C t)⁻¹ := hpos.2.isHermitian.inv.isSymm
  rw [condMean_zero_eq]
  change HasDerivAt (fun r => (C r)⁻¹ x y)
    (s * ((((E t)⁻¹ * Tᵀ * (C t)⁻¹)ᵀ * ((E t)⁻¹ * Tᵀ * (C t)⁻¹)) x y)) t
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hEt, hCt, Matrix.mul_neg,
    Matrix.neg_mul, smul_neg, neg_neg, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_assoc] using hInv

end Phi44.Proofs
