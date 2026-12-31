module

public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S7.ReferenceAlias
import Mathlib.Algebra.Order.Star.Real
import Phi44.Proofs.Foundations.Fnd.Fourier.Block
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Phi44.Proofs.S7.Ref.ConstantMode
import Phi44.Proofs.S7.RefPlaneWave
import Phi44.Proofs.Foundations.S7.RefChain.Chain
import Phi44.Proofs.Foundations.S7.RefMat.BlockAverage
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible

/-!
# The one-step Gaussian profile

The adjacent-level case of e.profile gives e.Jlink at paper lines 3872–3876.
The mass in e.profile is the coarse-level mass, so the adjacent fine-level
mass is its product with b⁻².
-/

open Finset
open scoped Matrix

namespace Phi44.Proofs

/-- The Gaussian link and its fine-site gradient have the absolute prefactors
of e.Jlink, uniformly in the torus and the block width. -/
public theorem metric_reference_profile (hRef : GaussianReference.Stmt) :
    ∃ c > (0 : ℝ), ∃ K > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N],
      3 ≤ b → Odd b → Even N → ∀ (j : ℕ) (ν t : ℝ), ν ∈ Set.Icc (1 / 2 : ℝ) 2 →
      0 < t → (b : ℝ) ^ 2 * t ≤ 1 → ∀ (x : TorusSite (b * N)) (y : TorusSite N),
        |refJ b j N ν t x y| + (b : ℝ) * ∑ k,
          |refJ b j N ν t (x + unitSite k) y - refJ b j N ν t x y| ≤
          K / b * Real.exp (-c * torusDist x (scaleSite b y) / b) := by
  obtain ⟨c, hc, K, hK, hprof⟩ := hRef
  refine ⟨c, hc, K, hK, ?_⟩
  intro b N _ _ hb hodd hN j ν t hν ht ht' x y
  let T := (b : ℝ) ^ 2 * t
  have hT : T ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨mul_pos (pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) _) ht, ht'⟩
  have hν₀ : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  let H (s : ℕ) [NeZero s] : Prop :=
    let J := refCov b j (s * N) ν (T / (s : ℝ) ^ 2) * (blockAvg s N)ᵀ *
      (refCov b (j + 1) N ν T)⁻¹
    ∀ x : TorusSite (s * N), |J x y| + (s : ℝ) * ∑ k, |J (x + unitSite k) y - J x y| ≤
      K / s * Real.exp (-c * torusDist x (scaleSite s y) / s)
  have hActual : H (b ^ (j + 1 - j)) := by
    intro w
    have hh := ((hprof b hb hodd).1 N hN (j + 1) ν hν T hT).2.2.2.2.2.2.1
      j (Nat.le_succ j) w y
    have hh' : |condMean b j (j + 1) N ν T w y| +
        (b : ℝ) ^ (j + 1 - j) *
          ∑ k, |condMean b j (j + 1) N ν T (w + unitSite k) y - condMean b j (j + 1) N ν T w y| ≤
        K * ((b : ℝ) ^ (j + 1 - j))⁻¹ *
          Real.exp (-c * torusDist w (scaleSite (b ^ (j + 1 - j)) y) / (b : ℝ) ^ (j + 1 - j)) := by
      linarith only [hh, abs_nonneg (deriv (fun ν' => condMean b j (j + 1) N ν' T w y) ν)]
    simpa only [condMean, Nat.cast_pow, div_eq_mul_inv] using hh'
  have hside : b ^ (j + 1 - j) = b := by rw [Nat.add_sub_cancel_left, pow_one]
  have htransport (s : ℕ) [NeZero s] (hs : b ^ (j + 1 - j) = s) : H s := by
    subst s
    exact hActual
  have h := htransport b hside x
  have hb₀ : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
  rw [show T / (b : ℝ) ^ 2 = t by dsimp [T]; field_simp] at h
  rw [← (referenceChain_of referenceMatricesPosDef blockAvgMulTranspose b hodd N j ν t hν₀ ht).2.2] at h
  exact h

private theorem metric_inverse_constant {X : Type*} [Fintype X] [DecidableEq X]
    (M : Matrix X X ℝ) (hM : IsUnit M.det) {a : ℝ} (ha : a ≠ 0)
    (h : M *ᵥ (fun _ => 1) = fun _ => a) :
    M⁻¹ *ᵥ (fun _ => 1) = fun _ => a⁻¹ := by
  let e : X → ℝ := fun _ => 1
  have he : M *ᵥ e = a • e := by
    funext x
    exact (congrFun h x).trans (mul_one a).symm
  have h' := congrArg (fun z => M⁻¹ *ᵥ z) he
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec, Matrix.mulVec_smul] at h'
  have hz : M⁻¹ *ᵥ e = a⁻¹ • e := by
    have hh := congrArg (fun z : X → ℝ => a⁻¹ • z) h'
    rwa [smul_smul, inv_mul_cancel₀ ha, one_smul, eq_comm] at hh
  funext x
  exact (congrFun hz x).trans (mul_one _)

/-- The two constant-field eigenvector equations in paper lines 3877 and
3994. The column sum is b⁴ times the row sum. -/
public theorem metric_reference_constant (hAlias : GaussianReference.alias.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] (hb : 3 ≤ b) (hodd : Odd b) (hN : Even N)
    (j : ℕ) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ (b : ℝ)⁻¹ ∧
      refJ b j N ν t *ᵥ (fun _ => 1) = (fun _ => a) ∧
      (refJ b j N ν t)ᵀ *ᵥ (fun _ => 1) = (fun _ => (b : ℝ) ^ 4 * a) := by
  let T := blockAvg b N
  let C := refCov b j (b * N) ν t
  let Θ := C⁻¹ + Tᵀ * T
  let Γ := refGamma b j N ν t
  let a := tau b j + ∑ k : Fin 4 → Fin (b ^ j),
    aliasF (b ^ j) (torusMomentum (0 : TorusSite (b * N))) k ^ 2 /
      aliasA (b ^ j) ν t (torusMomentum (0 : TorusSite (b * N))) k
  have hν₀ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  have hCpos : C.PosDef := ((referenceMatricesPosDef (b * N)).2 b j ν t hν₀ ht).2
  have hGram : (Tᵀ * T).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self T
  have hΘ : Θ.PosDef := hCpos.inv.add_posSemidef hGram
  have hC : C *ᵥ (fun _ => 1) = fun _ => a := by
    funext x
    have hh := hAlias b hb hodd (b * N) (hN.mul_left b) j ν hν t ht 0 x
    have hp (z : TorusSite (b * N)) : wavePhase 0 z = 0 := by simp [wavePhase, ZMod.val_zero]
    simp only [hp, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at hh
    simpa only [Matrix.mulVec, dotProduct, mul_one, Complex.re_sum, Complex.ofReal_re, C, a] using
      congrArg Complex.re hh
  have ha₀ : 0 < a := by
    let e : TorusSite (b * N) → ℝ := fun _ => 1
    have he : e ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    have h := hCpos.dotProduct_mulVec_pos he
    change 0 < e ⬝ᵥ (C *ᵥ e) at h
    rw [show C *ᵥ e = _ from hC] at h
    by_contra! hle
    exact h.not_ge (sum_nonpos fun x _ => by simpa only [e, one_mul] using hle)
  have hCi := metric_inverse_constant C (Matrix.isUnit_iff_isUnit_det _ |>.1 hCpos.isUnit) ha₀.ne' hC
  have hp := gaussianReferencePlaneWave_of torusFourier blockAverageAdjointPlaneWave
  have hT := blockAvg_const hp b N hodd
  have hTt := blockAvg_transpose_const hp b N hodd
  have hTT (u : TorusSite (b * N)) :
      ((Tᵀ * T) *ᵥ (fun _ => 1)) u = ((b : ℝ) ^ 2)⁻¹ := by
    simpa only [T, Matrix.mulVec, dotProduct, mul_one] using blockAvg_gram_row_sum hp b N hodd u
  let d := a⁻¹ + ((b : ℝ) ^ 2)⁻¹
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hd : 0 < d := add_pos (inv_pos.mpr ha₀) (inv_pos.mpr (pow_pos hb₀ _))
  have hΘe : Θ *ᵥ (fun _ => 1) = fun _ => d := by
    unfold Θ
    rw [Matrix.add_mulVec, hCi]
    funext u
    rw [Pi.add_apply, hTT]
  have hΓe : Γ *ᵥ (fun _ => 1) = fun _ => d⁻¹ :=
    metric_inverse_constant Θ (Matrix.isUnit_iff_isUnit_det _ |>.1 hΘ.isUnit) hd.ne' hΘe
  let k := ((b : ℝ) ^ 3)⁻¹ * d⁻¹
  have hk₀ : 0 ≤ k := by dsimp [k]; positivity
  refine ⟨k, hk₀, ?_, ?_, ?_⟩
  · have h : d⁻¹ ≤ (b : ℝ) ^ 2 := by
      rw [← inv_inv ((b : ℝ) ^ 2)]
      exact inv_anti₀ (inv_pos.mpr (pow_pos hb₀ _)) (le_add_of_nonneg_left (inv_nonneg.mpr ha₀.le))
    calc
      _ ≤ ((b : ℝ) ^ 3)⁻¹ * (b : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by field_simp
  · change (Γ * Tᵀ) *ᵥ (fun _ => 1) = _
    rw [← Matrix.mulVec_mulVec, hTt]
    rw [show (fun _ : TorusSite (b * N) => ((b : ℝ) ^ 3)⁻¹) =
      ((b : ℝ) ^ 3)⁻¹ • (fun _ => 1) from funext fun _ => (mul_one _).symm,
      Matrix.mulVec_smul, hΓe]
    funext x
    rfl
  · have hSym : Γᵀ = Γ := (Matrix.isHermitian_iff_isSymm.mp hΘ.inv.isHermitian).eq
    change (Γ * Tᵀ)ᵀ *ᵥ (fun _ => 1) = _
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hSym, ← Matrix.mulVec_mulVec, hΓe]
    rw [show (fun _ : TorusSite (b * N) => d⁻¹) =
      d⁻¹ • (fun _ => 1) from funext fun _ => (mul_one _).symm,
      Matrix.mulVec_smul, hT]
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, k]
    field_simp

end Phi44.Proofs
