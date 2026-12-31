module

public import Phi44.Statements.S7.BlockAveragePlaneWave
import Phi44.Proofs.Foundations.S7.RefMat.BlockAverage
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Phi44.Proofs.S7.Ref.MassDerivative

/-!
# The constant mode of the level-zero conditional mean

Paper line 652. The zero-momentum plane wave gives the row sum of the block
average, and orthogonality of its rows gives the column sum.
-/

open scoped Matrix

namespace Phi44.Proofs

private theorem torusSite_card (N : ℕ) [NeZero N] : Fintype.card (TorusSite N) = N ^ 4 := by
  simp [TorusSite, ZMod.card]

/-- A block average multiplies the constant field by its block width. -/
public theorem blockAvg_const (h : GaussianReference.planeWave.Stmt)
    (s N : ℕ) [NeZero s] [NeZero N] (hs : Odd s) :
    blockAvg s N *ᵥ (fun _ => 1) = fun _ => (s : ℝ) := by
  funext y
  have hw := h s hs N 0 0 y
  have hphase : wavePhase (0 : TorusSite N) y = 0 := by
    simp [wavePhase, ZMod.val_zero]
  have hfactor : aliasF s (torusMomentum (0 : TorusSite N)) 0 = 1 := by
    simp [aliasF, aliasFactor, aliasMomentum, torusMomentum, ZMod.val_zero]
  simp [hphase, hfactor, ZMod.val_zero] at hw
  change (∑ x, blockAvg s N y x * 1) = _
  simpa only [mul_one, Complex.re_sum, Complex.ofReal_re, Complex.natCast_re] using
    congrArg Complex.re hw

/-- The block matrix has nonnegative entries. -/
public theorem blockAvg_nonneg (s N : ℕ) (y : TorusSite N) (x : TorusSite (s * N)) :
    0 ≤ blockAvg s N y x := by
  simp only [blockAvg, Matrix.of_apply]
  split_ifs
  · positivity
  · exact le_rfl

/-- Each column of the block matrix has total weight equal to the inverse cube of its width. -/
public theorem blockAvg_transpose_const (h : GaussianReference.planeWave.Stmt)
    (s N : ℕ) [NeZero s] [NeZero N] (hs : Odd s) :
    (blockAvg s N)ᵀ *ᵥ (fun _ => 1) = fun _ => ((s : ℝ) ^ 3)⁻¹ := by
  classical
  let T := blockAvg s N
  let r := ((s : ℝ) ^ 3)⁻¹
  have hr : 0 < r := inv_pos.mpr (pow_pos (Nat.cast_pos.mpr (NeZero.pos s)) _)
  have hTT := blockAvgMulTranspose s hs N
  have hdisj (x : TorusSite (s * N)) {y z : TorusSite N} (hyz : y ≠ z)
      (hy : inBlock s y x) : ¬ inBlock s z x := by
    intro hz
    have hsum : (∑ u, T y u * T z u) = 0 := by
      simpa only [T, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply_ne hyz, smul_zero] using
        congrArg (fun M : Matrix (TorusSite N) (TorusSite N) ℝ => M y z) hTT
    have hterm : r * r ≤ ∑ u, T y u * T z u := by
      have hyx : T y x = r := ite_eq_left hy
      have hzx : T z x = r := ite_eq_left hz
      calc
        r * r = T y x * T z x := congrArg₂ (· * ·) hyx.symm hzx.symm
        _ ≤ _ := Finset.single_le_sum (fun u _ => mul_nonneg (blockAvg_nonneg s N y u)
          (blockAvg_nonneg s N z u)) (Finset.mem_univ x)
    rw [hsum] at hterm
    exact (mul_pos hr hr).not_ge hterm
  have hcol (x : TorusSite (s * N)) : ∑ y, T y x ≤ r := by
    by_cases hx : ∃ y, inBlock s y x
    · obtain ⟨y, hy⟩ := hx
      rw [Finset.sum_eq_single y]
      · exact le_of_eq (ite_eq_left hy)
      · intro z _ hzy
        exact ite_eq_right (hdisj x hzy.symm hy)
      · simp only [Finset.mem_univ, not_true_eq_false, false_implies]
    · have hnot (y : TorusSite N) : T y x = 0 := ite_eq_right fun hy => hx ⟨y, hy⟩
      simp only [hnot, Finset.sum_const_zero, hr.le]
  have hrow (y : TorusSite N) : ∑ x, T y x = (s : ℝ) := by
    simpa only [T, Matrix.mulVec, dotProduct, mul_one] using
      congrFun (blockAvg_const h s N hs) y
  have hsum : (∑ x : TorusSite (s * N), ∑ y : TorusSite N, T y x) = ∑ _ : TorusSite (s * N), r := by
    rw [Finset.sum_comm]
    simp only [hrow, Finset.sum_const, Finset.card_univ, torusSite_card, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_mul, r]
    have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
    field_simp
  funext x
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one]
  apply le_antisymm (hcol x)
  by_contra! hlt
  exact (Finset.sum_lt_sum (fun u _ => hcol u) ⟨x, Finset.mem_univ x, hlt⟩).ne hsum

private theorem inv_mulVec_eigen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A.det) {f : ι → ℝ} {a : ℝ} (ha : a ≠ 0)
    (h : A *ᵥ f = a • f) :
    A⁻¹ *ᵥ f = a⁻¹ • f := by
  apply_fun (fun g => A⁻¹ *ᵥ g) at h
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec, Matrix.mulVec_smul] at h
  calc
    A⁻¹ *ᵥ f = a⁻¹ • (a • (A⁻¹ *ᵥ f)) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
    _ = a⁻¹ • f := by rw [← h]

private theorem laplacian_const (N : ℕ) [NeZero N] :
    laplacian N *ᵥ (fun _ => 1) = 0 := by
  funext x
  simp only [laplacian_mulVec_apply, mul_one, one_add_one_eq_two, sub_self,
    Finset.sum_const_zero, Pi.zero_apply]

/-- The averaged covariance and the conditional mean act explicitly on the
constant field (paper lines 603 and 652). -/
public theorem condMean_zero_mulVec_const (h : GaussianReference.planeWave.Stmt)
    (b m N : ℕ) [NeZero b] [NeZero N] (hb : Odd b)
    (ν t : ℝ) (hν : 0 < ν) (ht : 0 < t) :
    (condMean b 0 m N ν t *ᵥ fun _ => 1) =
      fun _ => ((b : ℝ) ^ m)⁻¹ * (1 + tau b m * t)⁻¹ := by
  let s := b ^ m
  let μ := t / ((s : ℝ) ^ 2)
  let E := refEnergy b m N ν t
  let T := blockAvg s N
  let C := refCov b m N ν t
  let u : TorusSite (s * N) → ℝ := fun _ => 1
  let v : TorusSite N → ℝ := fun _ => 1
  have hs : Odd s := hb.pow
  have hμ : 0 < μ := div_pos ht (pow_pos (Nat.cast_pos.mpr (NeZero.pos s)) _)
  have hτ : 0 ≤ tau b m := Finset.sum_nonneg fun _ _ => by positivity
  have hpos := (referenceMatricesPosDef N).2 b m ν t hν ht
  have hEsmooth : (smoothing (s * N))⁻¹ *ᵥ u = u := by
    have he : smoothing (s * N) *ᵥ u = (1 : ℝ) • u := by
      simp only [smoothing, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        u, laplacian_const, smul_zero, add_zero, one_smul]
    simpa only [inv_one, one_smul] using inv_mulVec_eigen
      (Matrix.isUnit_iff_isUnit_det _ |>.1 (referenceMatricesPosDef (s * N)).1.isUnit) one_ne_zero he
  have hE : E *ᵥ u = μ • u := by
    unfold E refEnergy
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hEsmooth,
      Matrix.neg_mulVec, show laplacian (s * N) *ᵥ u = 0 from laplacian_const _, neg_zero,
      smul_zero, zero_add, Matrix.one_mulVec, μ, s, Nat.cast_pow]
  have hEi := inv_mulVec_eigen (Matrix.isUnit_iff_isUnit_det _ |>.1 hpos.1.isUnit) hμ.ne' hE
  change E⁻¹ *ᵥ u = μ⁻¹ • u at hEi
  have hT : T *ᵥ u = (s : ℝ) • v := by
    rw [blockAvg_const h s N hs]
    ext x
    simp [v]
  have hTT : Tᵀ *ᵥ v = ((s : ℝ) ^ 3)⁻¹ • u := by
    rw [blockAvg_transpose_const h s N hs]
    ext x
    simp [u]
  have hC : C *ᵥ v = (t⁻¹ + tau b m) • v := by
    change (T * E⁻¹ * Tᵀ + tau b m • 1) *ᵥ v = _
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hTT, Matrix.mulVec_smul, hEi, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hT, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, smul_smul, ← add_smul]
    have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
    congr 1
    dsimp [μ]
    field_simp
  have hCi := inv_mulVec_eigen (Matrix.isUnit_iff_isUnit_det _ |>.1 hpos.2.isUnit)
    (add_pos_of_pos_of_nonneg (inv_pos.mpr ht) hτ).ne' hC
  rw [condMean_zero_eq]
  change (E⁻¹ * Tᵀ * C⁻¹) *ᵥ v = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hCi, Matrix.mulVec_smul, hTT,
    Matrix.mulVec_smul, Matrix.mulVec_smul, hEi]
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, u, mul_one]
  have hpow : ((b : ℝ) ^ m) = (s : ℝ) := (Nat.cast_pow b m).symm
  rw [hpow]
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  have htτ : 0 < 1 + tau b m * t := by positivity
  dsimp [μ]
  field_simp [ht.ne', htτ.ne', (add_pos_of_pos_of_nonneg (inv_pos.mpr ht) hτ).ne']

/-- The nonnegative block Gram matrix has constant row sum `s⁻²`. -/
public theorem blockAvg_gram_row_sum (h : GaussianReference.planeWave.Stmt)
    (s N : ℕ) [NeZero s] [NeZero N] (hs : Odd s) (x : TorusSite (s * N)) :
    ∑ y, ((blockAvg s N)ᵀ * blockAvg s N) x y = ((s : ℝ) ^ 2)⁻¹ := by
  let T := blockAvg s N
  have hh : (Tᵀ * T) *ᵥ (fun _ => 1) = fun _ => ((s : ℝ) ^ 2)⁻¹ := by
    rw [← Matrix.mulVec_mulVec, blockAvg_const h s N hs]
    have hfun : (fun _ : TorusSite N => (s : ℝ)) = (s : ℝ) • (fun _ => 1) := by
      funext y
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    rw [hfun]
    rw [Matrix.mulVec_smul, blockAvg_transpose_const h s N hs]
    funext y
    simp only [Pi.smul_apply, smul_eq_mul]
    have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
    field_simp
  simpa only [T, Matrix.mulVec, dotProduct, mul_one] using congrFun hh x

/-- Every centered block of odd width has exactly the fourth power of the
width many sites. -/
public theorem blockAvg_block_card (h : GaussianReference.planeWave.Stmt)
    (s N : ℕ) [NeZero s] [NeZero N] (hs : Odd s) (y : TorusSite N) :
    (Finset.univ.filter (inBlock s y)).card = s ^ 4 := by
  have hh := congrFun (blockAvg_const h s N hs) y
  simp only [Matrix.mulVec, dotProduct, mul_one, blockAvg, Matrix.of_apply,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hh
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  have he : (((Finset.univ.filter (inBlock s y)).card : ℕ) : ℝ) = (s : ℝ) ^ 4 := by
    have hh' := (mul_inv_eq_iff_eq_mul₀ (pow_ne_zero 3 hs0)).mp hh
    exact hh'.trans (by ring)
  exact_mod_cast he

end Phi44.Proofs
