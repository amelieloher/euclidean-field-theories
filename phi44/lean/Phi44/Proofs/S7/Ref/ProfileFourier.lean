module

public import Phi44.Proofs.S7.Ref.Form
public import Phi44.Proofs.S7.Ref.PeriodicPrecision
import Phi44.Proofs.S7.Ref.MassDerivative
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Finite Fourier representation of the level-zero conditional mean

Paper lines 641–652. The adjoint block average unfolds the coarse wave
into its aliases. The fine covariance and coarse precision act by
multiplication on their respective waves.
-/

open Matrix Complex
open scoped Matrix ComplexConjugate

namespace Phi44.Proofs

/-- Fine frequency index `j + N k` over the coarse frequency `j`. -/
@[expose] public def profileAliasIndex (s N : ℕ) [NeZero s] [NeZero N] :
    (TorusSite N × (Fin 4 → Fin s)) ≃ TorusSite (s * N) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans <|
    Equiv.piCongrRight fun _ =>
      ((Equiv.prodCongr (ZMod.finEquiv N).symm (Equiv.refl (Fin s))).trans
        (Equiv.prodComm _ _)).trans (finProdFinEquiv.trans (ZMod.finEquiv (s * N)).toEquiv)

/-- The coordinate representatives in the fine alias index. -/
public theorem profileAliasIndex_val {s N : ℕ} [NeZero s] [NeZero N]
    (j : TorusSite N) (k : Fin 4 → Fin s) (c : Fin 4) :
    (profileAliasIndex s N (j, k) c).val = (j c).val + N * (k c : ℕ) := by
  have h (n : ℕ) [NeZero n] (a : Fin n) : ((ZMod.finEquiv n) a).val = a.val := by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => rfl
  change ((ZMod.finEquiv (s * N)) (finProdFinEquiv (k c, (ZMod.finEquiv N).symm (j c)))).val = _
  rw [h, finProdFinEquiv_apply_val, ← h N ((ZMod.finEquiv N).symm (j c)),
    RingEquiv.apply_symm_apply]

/-- Fine alias momentum in the paper's coordinates. -/
public theorem profileAliasIndex_momentum {s N : ℕ} [NeZero s] [NeZero N]
    (j : TorusSite N) (k : Fin 4 → Fin s) :
    torusMomentum (profileAliasIndex s N (j, k)) = aliasMomentum s (torusMomentum j) k := by
  funext c
  rw [torusMomentum, aliasMomentum, torusMomentum, profileAliasIndex_val]
  push_cast
  have hs : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp [hs, hN]

private theorem profile_conj_wave {N : ℕ} (j x : TorusSite N) :
    conj (formWave j x) = exp (-(wavePhase j x * I)) := by
  simp only [formWave, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]

private theorem profile_block_wave (hp : GaussianReference.planeWave.Stmt)
    {s N : ℕ} [NeZero s] [NeZero N] (hs : Odd s) (j : TorusSite N) (k : Fin 4 → Fin s) :
    (blockAvg s N).map ofRealHom *ᵥ formWave (profileAliasIndex s N (j, k)) =
      ((s : ℂ) * aliasF s (torusMomentum j) k) • formWave j := by
  funext y
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, ofRealHom_eq_coe,
    formWave, wavePhase, profileAliasIndex_val, Pi.smul_apply, smul_eq_mul, Nat.cast_mul,
    ofReal_natCast] using hp s hs N j k y

private theorem profile_adjoint_coefficient (hp : GaussianReference.planeWave.Stmt)
    (hf : TorusFourier.Stmt) {s N : ℕ} [NeZero s] [NeZero N]
    (hs : Odd s) (j l : TorusSite N) (k : Fin 4 → Fin s) :
    torusFourier ((blockAvg s N)ᵀ.map ofRealHom *ᵥ formWave j) (profileAliasIndex s N (l, k)) =
      ((s : ℂ) * aliasF s (torusMomentum l) k) * (if j = l then (N : ℂ)^4 else 0) := by
  classical
  let a := profileAliasIndex s N (l, k)
  have hw (y : TorusSite N) :
      ∑ x, (blockAvg s N y x : ℂ) * conj (formWave a x) =
        ((s : ℂ) * aliasF s (torusMomentum l) k) * conj (formWave l y) := by
    have hh := congrArg (fun v : TorusSite N → ℂ => conj (v y)) (profile_block_wave hp hs l k)
    simpa only [a, Matrix.mulVec, dotProduct, Matrix.map_apply, ofRealHom_eq_coe,
      Pi.smul_apply, smul_eq_mul, map_sum, map_mul, conj_ofReal, conj_natCast] using hh
  calc
    _ = ∑ y, formWave j y * ∑ x, (blockAvg s N y x : ℂ) * conj (formWave a x) := by
      simp only [torusFourier, ← profile_conj_wave, Matrix.mulVec, dotProduct,
        Matrix.map_apply, Matrix.transpose_apply, ofRealHom_eq_coe, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
    _ = ((s : ℂ) * aliasF s (torusMomentum l) k) * (∑ y, formWave j y * conj (formWave l y)) := by
      simp_rw [hw, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    _ = _ := by
      rw [show (∑ y, formWave j y * conj (formWave l y)) =
        if j = l then (N : ℂ)^4 else 0 by
          simp only [profile_conj_wave]
          simpa only [formWave] using (hf N).1 j l]

private theorem profile_adjoint_wave (hp : GaussianReference.planeWave.Stmt)
    (hf : TorusFourier.Stmt) {s N : ℕ} [NeZero s] [NeZero N] (hs : Odd s) (j : TorusSite N) :
    (blockAvg s N)ᵀ.map ofRealHom *ᵥ formWave j =
      ∑ k : Fin 4 → Fin s,
        (((s : ℂ)^3)⁻¹ * aliasF s (torusMomentum j) k) • formWave (profileAliasIndex s N (j, k)) := by
  classical
  funext x
  rw [(hf (s * N)).2.1 ((blockAvg s N)ᵀ.map ofRealHom *ᵥ formWave j) x]
  change ((↑(s * N) : ℂ)^4)⁻¹ * (∑ i, torusFourier _ i * formWave i x) = _
  rw [← (profileAliasIndex s N).sum_comp]
  simp only [Fintype.sum_prod_type, profile_adjoint_coefficient hp hf hs, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ite_eq_left rfl]
    push_cast
    have hs0 : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    field_simp
  · intro l _ hl
    simp [Ne.symm hl]
  · simp

private theorem profile_energy_wave {b : ℕ} [NeZero b] (m N : ℕ) [NeZero N]
    (ν t : ℝ) (hν : 0 < ν) (ht : 0 < t) (j : TorusSite N) (k : Fin 4 → Fin (b ^ m)) :
    ((refEnergy b m N ν t)⁻¹).map ofRealHom *ᵥ formWave (profileAliasIndex (b ^ m) N (j, k)) =
      (((b ^ m : ℕ) : ℂ)^2 / aliasA (b ^ m) ν t (torusMomentum j) k) •
        formWave (profileAliasIndex (b ^ m) N (j, k)) := by
  let s := b ^ m
  let l := profileAliasIndex s N (j, k)
  let v := formWave l
  let ω := omegaSymbol (torusMomentum l)
  let B := 1 - ω / 64
  let A := aliasA s ν t (torusMomentum j) k
  have hω : 0 ≤ ω := Finset.sum_nonneg fun c _ =>
    mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))
  have hω' : ω ≤ 16 := by
    calc
      _ ≤ ∑ _ : Fin 4, (4 : ℝ) := Finset.sum_le_sum fun c _ => by
        linarith only [Real.neg_one_le_cos (torusMomentum l c)]
      _ = _ := by norm_num
  have hB : 0 < B := by dsimp only [B]; linarith only [hω']
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos _)
  have hAeq : A = ν * (s : ℝ)^2 * ω / B + t := by
    dsimp only [A, ω, B, l, aliasA]
    rw [profileAliasIndex_momentum]
  have hA : 0 < A := by rw [hAeq]; positivity
  have hOne : (1 : Matrix (TorusSite (s * N)) (TorusSite (s * N)) ℝ).map ofRealHom = 1 :=
    Matrix.map_one (ofRealHom : ℝ → ℂ) (map_zero ofRealHom) (map_one ofRealHom)
  have hLap : (laplacian (s * N)).map ofRealHom *ᵥ v = (-(ω : ℂ)) • v :=
    funext (laplacian_formWave l)
  have hSmooth : (smoothing (s * N)).map ofRealHom *ᵥ v = (B : ℂ) • v := by
    rw [smoothing, Matrix.map_add (ofRealHom : ℝ → ℂ) (map_add ofRealHom), Matrix.map_smulₛₗ (ofRealHom : ℝ → ℂ) (ofRealHom : ℝ → ℂ)
      (64 : ℝ)⁻¹ (fun _ => ofReal_mul _ _), hOne, add_mulVec, smul_mulVec, one_mulVec, hLap,
      smul_smul]
    conv_lhs =>
      lhs
      rw [← one_smul ℂ v]
    rw [← add_smul]
    congr 1
    simp only [B, ofReal_sub, ofReal_div, ofReal_ofNat, ofReal_one, ofReal_inv, ofRealHom_eq_coe]
    ring
  have hBinv : ((smoothing (s * N))⁻¹).map ofRealHom *ᵥ v = ((B⁻¹ : ℝ) : ℂ) • v :=
    funext (inv_formWave _ ((isUnit_iff_isUnit_det _).mp (referenceMatricesPosDef (s * N)).1.isUnit)
      v B hB.ne' (congrFun hSmooth))
  have hNeg : (-laplacian (s * N)).map ofRealHom *ᵥ v = (ω : ℂ) • v := by
    rw [Matrix.map_neg (ofRealHom : ℝ → ℂ) (map_neg ofRealHom), neg_mulVec, hLap, ← neg_smul, neg_neg]
  have hE : (refEnergy b m N ν t).map ofRealHom *ᵥ v = ((A / (s : ℝ)^2 : ℝ) : ℂ) • v := by
    rw [refEnergy, Matrix.map_add (ofRealHom : ℝ → ℂ) (map_add ofRealHom), Matrix.map_smulₛₗ (ofRealHom : ℝ → ℂ) (ofRealHom : ℝ → ℂ) ν
      (fun _ => ofReal_mul _ _), Matrix.map_mul (f := ofRealHom), add_mulVec, smul_mulVec,
      ← mulVec_mulVec, hBinv, mulVec_smul, hNeg, Matrix.map_smulₛₗ (ofRealHom : ℝ → ℂ) (ofRealHom : ℝ → ℂ)
      (t / ((b : ℝ) ^ m) ^ 2) (fun _ => ofReal_mul _ _), hOne, smul_mulVec, one_mulVec,
      smul_smul, smul_smul, ← add_smul]
    have hscast : (s : ℝ) = (b : ℝ)^m := Nat.cast_pow b m
    congr 1
    simp only [ofRealHom_eq_coe, ← ofReal_mul, ← ofReal_add]
    apply congrArg Complex.ofReal
    rw [hAeq, ← hscast]
    field_simp [hB.ne', hs.ne']
  have hEi := inv_formWave (refEnergy b m N ν t)
    ((isUnit_iff_isUnit_det _).mp ((referenceMatricesPosDef N).2 b m ν t hν ht).1.isUnit)
    v (A / (s : ℝ)^2) (div_pos hA (pow_pos hs 2)).ne' (congrFun hE)
  change ((refEnergy b m N ν t)⁻¹).map ofRealHom *ᵥ v = ((s : ℂ)^2 / (A : ℂ)) • v
  exact funext fun x => by
    simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, ofRealHom_eq_coe,
      Pi.smul_apply, smul_eq_mul, inv_div, ofReal_div, ofReal_pow, ofReal_natCast] using hEi x

/-- Exact finite Fourier formula for the level-zero conditional mean. -/
public theorem condMean_zero_fourier (hp : GaussianReference.planeWave.Stmt)
    (ha : GaussianReference.alias.Stmt) (hf : TorusFourier.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] (hb : 3 ≤ b) (hodd : Odd b) (hN : Even N) (m : ℕ)
    {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (x : TorusSite (b ^ m * N)) (y : TorusSite N) :
    (condMean b 0 m N ν t x y : ℂ) =
      (((b ^ m : ℕ) : ℂ))⁻¹ * ((N : ℂ)^4)⁻¹ *
        ∑ j : TorusSite N, (∑ k : Fin 4 → Fin (b ^ m),
          ((aliasF (b ^ m) (torusMomentum j) k : ℂ) / aliasA (b ^ m) ν t (torusMomentum j) k) *
            formWave (profileAliasIndex (b ^ m) N (j, k)) x) *
          periodicRefPrecision (b ^ m) (tau b m) ν t (fun k => (torusMomentum j k : ℂ)) *
          conj (formWave j y) := by
  classical
  let s := b ^ m
  let P := (refCov b m N ν t)⁻¹
  let G := (refEnergy b m N ν t)⁻¹
  let T := blockAvg s N
  let J := condMean b 0 m N ν t
  let S (j : TorusSite N) := tau b m + ∑ k : Fin 4 → Fin s,
    aliasF s (torusMomentum j) k ^ 2 / aliasA s ν t (torusMomentum j) k
  let H (j : TorusSite N) := periodicRefPrecision s (tau b m) ν t (fun k => (torusMomentum j k : ℂ))
  have hνpos : 0 < ν := lt_of_lt_of_le (by norm_num) hν.1
  have hS (j : TorusSite N) : 0 < S j := by
    apply (lt_of_lt_of_le _ (refCov_symbol_bounds hp hf hb hodd m hν ht j).1)
    apply div_pos (by norm_num)
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k _ => mul_nonneg (by norm_num)
      (sub_nonneg.mpr (Real.cos_le_one _))) ht.1
  have hInv (j : TorusSite N) : P.map ofRealHom *ᵥ formWave j = H j • formWave j := by
    dsimp only [H]
    rw [periodicRefPrecision_ofReal hodd.pow _ ν t hνpos.le ht.1]
    exact funext (inv_formWave _ ((isUnit_iff_isUnit_det _).mp
      ((referenceMatricesPosDef N).2 b m ν t hνpos ht.1).2.isUnit) _ _ (hS j).ne'
      (ha b hb hodd N hN m ν hν t ht.1 j))
  have hJ (j : TorusSite N) :
      (J.map ofRealHom *ᵥ formWave j) x =
        (s : ℂ)⁻¹ * (∑ k : Fin 4 → Fin s, (aliasF s (torusMomentum j) k : ℂ) /
          aliasA s ν t (torusMomentum j) k * formWave (profileAliasIndex s N (j, k)) x) * H j := by
    have he : J = G * Tᵀ * P := condMean_zero_eq b m N ν t
    rw [he, Matrix.map_mul (f := ofRealHom), Matrix.map_mul (f := ofRealHom),
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hInv, Matrix.mulVec_smul,
      profile_adjoint_wave hp hf (s := s) hodd.pow]
    have hG (k : Fin 4 → Fin s) : G.map ofRealHom *ᵥ formWave (profileAliasIndex s N (j, k)) =
        ((s : ℂ) ^ 2 / aliasA s ν t (torusMomentum j) k) •
          formWave (profileAliasIndex s N (j, k)) := profile_energy_wave m N ν t hνpos ht.1 j k
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hG, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hs0 : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
    rw [div_eq_mul_inv, div_eq_mul_inv]
    field_simp [hs0]
  have hF (j : TorusSite N) : torusFourier (fun y => (J x y : ℂ)) j =
      conj ((J.map ofRealHom *ᵥ formWave j) x) := by
    simp only [torusFourier, Matrix.mulVec, dotProduct, Matrix.map_apply, ofRealHom_eq_coe,
      map_sum, map_mul, conj_ofReal, profile_conj_wave]
  have hm : (J x y : ℂ) = ((N : ℂ) ^ 4)⁻¹ *
      ∑ j, torusFourier (fun y => (J x y : ℂ)) j * formWave j y := by
    simpa only [formWave] using (hf N).2.1 (fun z => (J x z : ℂ)) y
  have h := congrArg (fun z : ℂ => conj z) hm
  simp only [map_mul, map_inv₀, map_pow, map_natCast, map_sum, hF,
    starRingEnd_self_apply, conj_ofReal] at h
  change (J x y : ℂ) = _
  rw [h]
  simp only [hJ, mul_assoc]
  rw [← Finset.mul_sum]
  ring

end Phi44.Proofs
