module

public import Phi44.Proofs.S7.RefZ4Kernels.Fourier
public import Phi44.Statements.S7.ReferenceAlias
public import Phi44.Statements.S7.BlockAveragePlaneWave
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Phi44.Proofs.Foundations.Fnd.Fourier.Block
import Phi44.Proofs.Foundations.S7.RefZ4.Aliases
import Phi44.Proofs.Foundations.S7.RefChain.Chain
import Phi44.Proofs.Foundations.S7.RefMat.BlockAverage
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceSmooth
import Phi44.Proofs.S7.Ref.ProfileFourier
import Phi44.Proofs.S7.RefZ4Kernels.MassLimit
import Mathlib.Algebra.Order.Star.Real

/-!
# Sampling the lattice symbols on the finite torus

These are the finite Fourier formulas in paper lines 608, 643–652 and 675,
written using the shortest lifts of the sites.
-/

open Complex Matrix
open scoped Matrix ComplexConjugate

namespace Phi44.Proofs.RefZ4Fourier

private theorem phase_lift {N : ℕ} [NeZero N] (j x : TorusSite N) :
    phase (torusMomentum j) (torusLift x) = formWave j x := by
  rw [formWave_char]
  have hx : (∑ k, j k * x k) = ((∑ k, ((j k).val : ℤ) * (torusLift x k) : ℤ) : ZMod N) := by
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
      torusLift, ZMod.coe_valMinAbs]
  rw [hx, ZMod.stdAddChar_coe]
  unfold phase torusMomentum momentumDot
  apply congrArg exp
  push_cast
  rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem phase_neg_lift {N : ℕ} [NeZero N] (j x : TorusSite N) :
    phase (torusMomentum j) (-torusLift x) = exp (-(wavePhase j x * I)) := by
  have h := phase_lift j x
  have he : momentumDot (torusMomentum j) (-torusLift x) =
      -momentumDot (torusMomentum j) (torusLift x) := by
    simp only [momentumDot, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]
  simpa only [phase, he, ofReal_neg, neg_mul, formWave, exp_neg] using congrArg Inv.inv h

private theorem entryFromWave {ι : Type*} {N : ℕ} [NeZero N]
    (A : Matrix ι (TorusSite N) ℝ) (x : ι) (y : TorusSite N) :
    (A x y : ℂ) = ((N : ℂ) ^ 4)⁻¹ *
      ∑ j : TorusSite N, (A.map ofRealHom *ᵥ formWave j) x * phase (torusMomentum j) (-torusLift y) := by
  have hF (j : TorusSite N) : Phi44.torusFourier (fun y => (A x y : ℂ)) j =
      conj ((A.map ofRealHom *ᵥ formWave j) x) := by
    simp only [Phi44.torusFourier, Matrix.mulVec, dotProduct, Matrix.map_apply, ofRealHom_eq_coe,
      map_sum, map_mul, conj_ofReal, formWave, ← exp_conj, conj_I, mul_neg]
  have hm : (A x y : ℂ) = ((N : ℂ) ^ 4)⁻¹ *
      ∑ j, Phi44.torusFourier (fun y => (A x y : ℂ)) j * formWave j y := by
    exact (torusFourier N).2.1 (fun z => (A x z : ℂ)) y
  have h := congrArg (fun z : ℂ => conj z) hm
  simpa only [map_mul, map_inv₀, map_pow, map_natCast, map_sum, hF,
    starRingEnd_self_apply, conj_ofReal, formWave, ← exp_conj, conj_I, mul_neg, phase_neg_lift] using h

private theorem covWave (ha : GaussianReference.alias.Stmt) {b N : ℕ} [NeZero b] [NeZero N]
    (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t) (j : TorusSite N) :
    (refCov b m N ν t).map ofRealHom *ᵥ formWave j =
      (refSymbol b m ν t (torusMomentum j) : ℂ) • formWave j :=
  funext (ha b hb ho N hN m ν hν t ht j)

private theorem invWave (ha : GaussianReference.alias.Stmt) {b N : ℕ} [NeZero b] [NeZero N]
    (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t) (j : TorusSite N) :
    ((refCov b m N ν t)⁻¹).map ofRealHom *ᵥ formWave j =
      (((refSymbol b m ν t (torusMomentum j))⁻¹ : ℝ) : ℂ) • formWave j := by
  have hν' := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  have hA := (isUnit_iff_isUnit_det _).mp ((referenceMatricesPosDef N).2 b m ν t hν' ht).2.isUnit
  have hC := (refZ4_cov_pos (b := b) m hν'.le ht (torusMomentum j)).ne'
  change ((refCov b m N ν t)⁻¹).map ofRealHom *ᵥ formWave j =
    (((refSymbol b m ν t (torusMomentum j))⁻¹ : ℝ) : ℂ) • formWave j
  exact funext (inv_formWave _ hA _ _ hC (ha b hb ho N hN m ν hν t ht j))

/-- The covariance matrix is the sampled covariance symbol. -/
public theorem covEntry (ha : GaussianReference.alias.Stmt) {b N : ℕ} [NeZero b] [NeZero N]
    (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t) (x y : TorusSite N) :
    (refCov b m N ν t x y : ℂ) = ((N : ℂ) ^ 4)⁻¹ * ∑ j : TorusSite N,
      (refSymbol b m ν t (torusMomentum j) : ℂ) * phase (torusMomentum j) (torusLift x - torusLift y) := by
  rw [entryFromWave]
  simp only [covWave ha hb ho hN m hν ht, Pi.smul_apply, smul_eq_mul, phase_sub, phase_lift, mul_assoc]

/-- The precision matrix is the sampled inverse covariance symbol. -/
public theorem invEntry (ha : GaussianReference.alias.Stmt) {b N : ℕ} [NeZero b] [NeZero N]
    (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t) (x y : TorusSite N) :
    ((refCov b m N ν t)⁻¹ x y : ℂ) = ((N : ℂ) ^ 4)⁻¹ * ∑ j : TorusSite N,
      ((refSymbol b m ν t (torusMomentum j))⁻¹ : ℝ) *
        phase (torusMomentum j) (torusLift x - torusLift y) := by
  rw [entryFromWave]
  simp only [invWave ha hb ho hN m hν ht, Pi.smul_apply, smul_eq_mul, phase_sub, phase_lift, mul_assoc]

private theorem adjointWave {s N : ℕ} [NeZero s] [NeZero N] (hs : Odd s) (j : TorusSite N) :
    (blockAvg s N)ᵀ.map ofRealHom *ᵥ formWave j =
      ((s : ℂ) ^ 3)⁻¹ • ∑ k : Fin 4 → Fin s,
        (aliasF s (torusMomentum j) k : ℂ) • formWave (profileAliasIndex s N (j, k)) := by
  funext x
  simpa only [Matrix.transpose_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, ofRealHom_eq_coe,
    formWave, wavePhase, profileAliasIndex_val, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    ofReal_inv, ofReal_pow, ofReal_natCast, Nat.cast_mul] using blockAverageAdjointPlaneWave s N hs j x

private theorem fineEven {s N : ℕ} (hN : Even N) : Even (s * N) := by
  obtain ⟨k, rfl⟩ := hN
  exact ⟨s * k, Nat.mul_add ..⟩

private theorem blockWave (hp : GaussianReference.planeWave.Stmt)
    {s N : ℕ} [NeZero s] [NeZero N] (hs : Odd s) (j : TorusSite N) (k : Fin 4 → Fin s) :
    (blockAvg s N).map ofRealHom *ᵥ formWave (profileAliasIndex s N (j, k)) =
      ((s : ℂ) * aliasF s (torusMomentum j) k) • formWave j := by
  funext y
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, ofRealHom_eq_coe,
    formWave, wavePhase, profileAliasIndex_val, Pi.smul_apply, smul_eq_mul,
    ofReal_mul, ofReal_natCast, Nat.cast_mul] using hp s hs N j k y

private theorem meanProductWave (ha : GaussianReference.alias.Stmt)
    {b s N : ℕ} [NeZero b] [NeZero s] [NeZero N] (hb : 3 ≤ b) (ho : Odd b)
    (hs : Odd s) (hN : Even N) (i m : ℕ) {ν u t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hu : 0 < u) (ht : 0 < t) (j : TorusSite N) (x : TorusSite (s * N)) :
    (((refCov b i (s * N) ν u * (blockAvg s N)ᵀ * (refCov b m N ν t)⁻¹).map ofRealHom) *ᵥ
      formWave j) x = ((s : ℂ) ^ 3)⁻¹ *
      ∑ k : Fin 4 → Fin s,
        ((aliasF s (torusMomentum j) k * refSymbol b i ν u (aliasMomentum s (torusMomentum j) k) /
          refSymbol b m ν t (torusMomentum j) : ℝ) : ℂ) *
          formWave (profileAliasIndex s N (j, k)) x := by
  rw [Matrix.map_mul (f := ofRealHom), Matrix.map_mul (f := ofRealHom),
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, invWave ha hb ho hN m hν ht,
    Matrix.mulVec_smul, adjointWave hs]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, covWave ha hb ho (fineEven hN) i hν hu,
    Pi.smul_apply, smul_eq_mul, Finset.sum_apply, profileAliasIndex_momentum, Finset.mul_sum,
    ofReal_mul, ofReal_inv, div_eq_mul_inv]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The conditional mean matrix is the sample of the folded multiplier. -/
public theorem meanEntry (ha : GaussianReference.alias.Stmt) {b N : ℕ} [NeZero b] [NeZero N]
    (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (i m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t)
    (x : TorusSite (b ^ (m - i) * N)) (y : TorusSite N) :
    (condMean b i m N ν t x y : ℂ) = ((N : ℂ) ^ 4)⁻¹ * ∑ j : TorusSite N,
      meanMultiplier b i m ν t (torusLift x) (torusLift y) (torusMomentum j) := by
  let s := b ^ (m - i)
  have hu : 0 < t / ((b : ℝ) ^ (m - i)) ^ 2 :=
    div_pos ht (pow_pos (pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) _) _)
  rw [entryFromWave]
  refine congrArg (((N : ℂ) ^ 4)⁻¹ * ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [condMean, meanProductWave ha hb ho (s := s) ho.pow hN i m hν hu ht]
  simp only [meanMultiplier, condMeanSymbol, s, Nat.cast_pow]
  simp only [← profileAliasIndex_momentum, phase_lift]

private theorem linkWave (ha : GaussianReference.alias.Stmt) {b N : ℕ} [NeZero b] [NeZero N]
    (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t) (j : TorusSite N) (x : TorusSite (b * N)) :
    ((refJ b m N ν t).map ofRealHom *ᵥ formWave j) x = (b : ℂ)⁻¹ *
      ∑ k : Fin 4 → Fin b, (linkSymbol b m ν t (torusMomentum j) k : ℂ) *
        formWave (profileAliasIndex b N (j, k)) x := by
  have hν' := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  have hchain := referenceChain_of referenceMatricesPosDef blockAvgMulTranspose b ho N m ν t hν' ht
  have ht' : 0 < (b : ℝ) ^ 2 * t := mul_pos (pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) _) ht
  rw [hchain.2.2, meanProductWave ha hb ho ho hN m (m + 1) hν ht ht']
  simp only [Finset.mul_sum, linkSymbol, referenceChain_linkDenom b ho, ofReal_div, ofReal_mul,
    ofReal_pow, ofReal_natCast]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The one-step conditional mean is the sample of the folded multiplier. -/
public theorem linkEntry (ha : GaussianReference.alias.Stmt) {b N : ℕ} [NeZero b] [NeZero N]
    (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t)
    (x : TorusSite (b * N)) (y : TorusSite N) :
    (refJ b m N ν t x y : ℂ) = ((N : ℂ) ^ 4)⁻¹ * ∑ j : TorusSite N,
      linkMultiplier b m ν t (torusLift x) (torusLift y) (torusMomentum j) := by
  rw [entryFromWave]
  simp only [linkWave ha hb ho hN m hν ht, linkMultiplier, ← profileAliasIndex_momentum, phase_lift]

private theorem gamma_woodbury {b N : ℕ} [NeZero b] [NeZero N] (m : ℕ) {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 < t) :
    refGamma b m N ν t = refCov b m (b * N) ν t -
      refJ b m N ν t * blockAvg b N * refCov b m (b * N) ν t := by
  let C := refCov b m (b * N) ν t
  let T := blockAvg b N
  let P := C⁻¹ + Tᵀ * T
  have hC := ((referenceMatricesPosDef (b * N)).2 b m ν t hν ht).2
  have hP : P.PosDef := hC.inv.add_posSemidef (by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self T)
  have hc := (Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit
  have hp := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  apply eq_sub_of_add_eq
  change P⁻¹ + (P⁻¹ * Tᵀ) * T * C = C
  have he : P * C = 1 + Tᵀ * T * C := by
    simp only [P, Matrix.add_mul, Matrix.nonsing_inv_mul _ hc]
  calc
    _ = P⁻¹ * (1 + Tᵀ * T * C) := by
      simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
    _ = C := by rw [← he, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hp, Matrix.one_mul]

private theorem gammaWave (hp : GaussianReference.planeWave.Stmt) (ha : GaussianReference.alias.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t)
    (j : TorusSite N) (l : Fin 4 → Fin b) (x : TorusSite (b * N)) :
    ((refGamma b m N ν t).map ofRealHom *ᵥ formWave (profileAliasIndex b N (j, l))) x =
      ∑ k : Fin 4 → Fin b, (gammaSymbol b m ν t (torusMomentum j) k l : ℂ) *
        formWave (profileAliasIndex b N (j, k)) x := by
  classical
  have hν' := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  rw [gamma_woodbury m hν' ht, Matrix.map_sub (f := ofRealHom) (map_sub ofRealHom),
    Matrix.map_mul (f := ofRealHom), Matrix.map_mul (f := ofRealHom), Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, covWave ha hb ho (fineEven hN) m hν ht,
    Matrix.mulVec_smul, blockWave hp ho, Matrix.mulVec_smul]
  simp only [Pi.sub_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, linkWave ha hb ho hN m hν ht,
    profileAliasIndex_momentum, gammaSymbol, ofReal_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single l]
    · simp
    · intro k _ hkl
      simp [hkl]
    · simp
  · simp only [Finset.mul_sum, linkSymbol, ofReal_div, ofReal_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hbn : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
    rw [div_eq_mul_inv, div_eq_mul_inv]
    field_simp [hbn]

/-- The conditioned covariance samples the matrix of alias coefficients. -/
public theorem gammaEntry (hp : GaussianReference.planeWave.Stmt) (ha : GaussianReference.alias.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t) (x y : TorusSite (b * N)) :
    (refGamma b m N ν t x y : ℂ) = ((N : ℂ) ^ 4)⁻¹ * ∑ j : TorusSite N,
      gammaMultiplier b m ν t (torusLift x) (torusLift y) (torusMomentum j) := by
  rw [entryFromWave, ← (profileAliasIndex b N).sum_comp, Fintype.sum_prod_type, Nat.cast_mul,
    mul_pow, mul_inv, mul_comm (((b : ℂ) ^ 4)⁻¹), mul_assoc]
  simp only [gammaWave hp ha hb ho hN m hν ht, profileAliasIndex_momentum, gammaMultiplier]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
    simp only [← profileAliasIndex_momentum, phase_lift]

end Phi44.Proofs.RefZ4Fourier
