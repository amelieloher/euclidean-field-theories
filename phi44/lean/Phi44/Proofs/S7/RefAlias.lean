module

public import Phi44.Statements.S7.ReferenceAlias
public import Phi44.Statements.S7.BlockAveragePlaneWave
public import Phi44.Statements.Foundations.Fnd.Fourier
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The finite-torus covariance alias formula

Fourier inversion yields the adjoint block-average formula of paper line 643.
Applying the massive fine-torus covariance to each alias gives line 601.
-/

open scoped Matrix ComplexConjugate
open Complex Matrix

namespace Phi44.Proofs

private noncomputable def wave {N : ℕ} (j x : TorusSite N) : ℂ :=
  exp (wavePhase j x * I)

private theorem wave_char {N : ℕ} [NeZero N] (j x : TorusSite N) :
    wave j x = ZMod.stdAddChar (∑ c, j c * x c) := by
  have hc : (∑ c, j c * x c) =
      ((∑ c, (j c).val * (x c).val : ℕ) : ZMod N) := by
    simp only [Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [hc, ← Int.cast_natCast, ZMod.stdAddChar_coe]
  unfold wave wavePhase
  push_cast
  ring_nf

private theorem wave_add {N : ℕ} [NeZero N] (j x y : TorusSite N) :
    wave j (x + y) = wave j x * wave j y := by
  simp only [wave_char, Pi.add_apply, mul_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul]

private theorem char_unit {N : ℕ} [NeZero N] (j : TorusSite N) (c : Fin 4) :
    (∑ d, j d * unitSite c d) = j c := by
  classical
  simp [unitSite, Pi.single_apply, mul_ite]

private theorem wave_unit {N : ℕ} [NeZero N] (j : TorusSite N) (c : Fin 4) :
    wave j (unitSite c) = exp (torusMomentum j c * I) := by
  rw [wave_char, char_unit, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  unfold torusMomentum
  push_cast
  ring_nf

private theorem wave_neg_unit {N : ℕ} [NeZero N] (j : TorusSite N) (c : Fin 4) :
    wave j (-unitSite c) = exp (-(torusMomentum j c : ℂ) * I) := by
  rw [wave_char]
  have h : (∑ d, j d * (-unitSite c) d) = -j c := by
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, char_unit]
  rw [h, AddChar.map_neg_eq_inv]
  have hu : ZMod.stdAddChar (j c) = exp (torusMomentum j c * I) := by
    rw [← char_unit j c, ← wave_char, wave_unit]
  rw [hu, ← exp_neg, neg_mul]

private noncomputable def complexMatrix {ι κ : Type*} (A : Matrix ι κ ℝ) : Matrix ι κ ℂ :=
  A.map ofRealHom

private theorem complex_mul {ι κ η : Type*} [Fintype κ]
    (A : Matrix ι κ ℝ) (B : Matrix κ η ℝ) :
    complexMatrix (A * B) = complexMatrix A * complexMatrix B :=
  Matrix.map_mul (f := ofRealHom)

private theorem complex_smul {ι κ : Type*} (r : ℝ) (A : Matrix ι κ ℝ) :
    complexMatrix (r • A) = (r : ℂ) • complexMatrix A := by
  ext i j
  exact ofReal_mul _ _

private theorem complex_add {ι κ : Type*} (A B : Matrix ι κ ℝ) :
    complexMatrix (A + B) = complexMatrix A + complexMatrix B := by
  ext i j
  exact ofReal_add _ _

private theorem complex_one {ι : Type*} [DecidableEq ι] :
    complexMatrix (1 : Matrix ι ι ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [complexMatrix, Matrix.one_apply, h]

private theorem inverse_wave {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : IsUnit A.det) (v : ι → ℂ) (a : ℂ)
    (ha : a ≠ 0) (h : complexMatrix A *ᵥ v = a • v) :
    complexMatrix A⁻¹ *ᵥ v = a⁻¹ • v := by
  have hh := congrArg (complexMatrix A⁻¹).mulVec h
  rw [mulVec_mulVec, ← complex_mul, nonsing_inv_mul A hA, complex_one, one_mulVec,
    mulVec_smul] at hh
  calc
    _ = a⁻¹ • (a • (complexMatrix A⁻¹ *ᵥ v)) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
    _ = a⁻¹ • v := congrArg (a⁻¹ • ·) hh.symm

private theorem laplacian_complex {N : ℕ} [NeZero N] (v : TorusSite N → ℂ) (x : TorusSite N) :
    (complexMatrix (laplacian N) *ᵥ v) x =
      ∑ c, (v (x + unitSite c) + v (x - unitSite c) - 2 * v x) := by
  classical
  have hc (y : TorusSite N) : complexMatrix (laplacian N) x y =
      (∑ c, ((if y = x + unitSite c then (1 : ℂ) else 0) +
        (if y = x - unitSite c then 1 else 0))) - (if y = x then 8 else 0) := by
    change ((laplacian N x y : ℝ) : ℂ) = _
    simp only [laplacian, Matrix.of_apply, ofReal_sub, ofReal_sum, ofReal_add]
    congr 1
    · apply Finset.sum_congr rfl
      intro c _
      simp only [apply_ite Complex.ofReal, ofReal_one, ofReal_zero]
    · by_cases h : y = x <;> simp [h]
  simp only [Matrix.mulVec, dotProduct, hc, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin 4))),
    Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin 4)))]
  simp [Finset.sum_ite_eq', Finset.sum_const]
  ring

private theorem laplacian_wave {N : ℕ} [NeZero N] (j : TorusSite N) :
    complexMatrix (laplacian N) *ᵥ wave j =
      (-(omegaSymbol (torusMomentum j) : ℂ)) • wave j := by
  funext x
  rw [laplacian_complex]
  simp only [sub_eq_add_neg, wave_add, wave_unit, wave_neg_unit, Pi.smul_apply, smul_eq_mul,
    omegaSymbol, ofReal_sum, ofReal_mul, ofReal_add, ofReal_neg, ofReal_one, ofReal_ofNat,
    ← Finset.sum_neg_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  have h := (Complex.two_cos (torusMomentum j c)).symm
  rw [← ofReal_cos] at h
  linear_combination wave j x * h

private def aliasIndexEquiv (s N : ℕ) [NeZero s] [NeZero N] :
    (TorusSite N × (Fin 4 → Fin s)) ≃ TorusSite (s * N) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans <|
    Equiv.piCongrRight fun _ =>
      ((Equiv.prodCongr (ZMod.finEquiv N).symm (Equiv.refl (Fin s))).trans
        (Equiv.prodComm _ _)).trans (finProdFinEquiv.trans (ZMod.finEquiv (s * N)).toEquiv)

private theorem aliasIndex_val {s N : ℕ} [NeZero s] [NeZero N]
    (j : TorusSite N) (k : Fin 4 → Fin s) (c : Fin 4) :
    (aliasIndexEquiv s N (j, k) c).val = (j c).val + N * (k c : ℕ) := by
  have h (n : ℕ) [NeZero n] (a : Fin n) : ((ZMod.finEquiv n) a).val = a.val := by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => rfl
  change ((ZMod.finEquiv (s * N)) (finProdFinEquiv (k c, (ZMod.finEquiv N).symm (j c)))).val = _
  rw [h, finProdFinEquiv_apply_val, ← h N ((ZMod.finEquiv N).symm (j c)),
    RingEquiv.apply_symm_apply]

private theorem aliasIndex_momentum {s N : ℕ} [NeZero s] [NeZero N]
    (j : TorusSite N) (k : Fin 4 → Fin s) :
    torusMomentum (aliasIndexEquiv s N (j, k)) = aliasMomentum s (torusMomentum j) k := by
  funext c
  unfold torusMomentum aliasMomentum
  rw [aliasIndex_val]
  push_cast
  have hs : (s : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp

private theorem block_wave (h4 : GaussianReference.planeWave.Stmt)
    {s N : ℕ} [NeZero s] [NeZero N] (hs : Odd s) (j : TorusSite N) (k : Fin 4 → Fin s) :
    complexMatrix (blockAvg s N) *ᵥ wave (aliasIndexEquiv s N (j, k)) =
      ((s : ℂ) * aliasF s (torusMomentum j) k) • wave j := by
  funext y
  simpa only [Matrix.mulVec, dotProduct, complexMatrix, Matrix.map_apply, ofRealHom_eq_coe,
    wave, wavePhase, aliasIndex_val, Pi.smul_apply, smul_eq_mul, Nat.cast_mul, ofReal_natCast] using h4 s hs N j k y

private theorem conj_wave {N : ℕ} (j x : TorusSite N) :
    conj (wave j x) = exp (-(wavePhase j x * I)) := by
  simp only [wave, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]

private theorem adjoint_coefficient (h1 : TorusFourier.Stmt)
    (h4 : GaussianReference.planeWave.Stmt) {s N : ℕ} [NeZero s] [NeZero N]
    (hs : Odd s) (j l : TorusSite N) (k : Fin 4 → Fin s) :
    torusFourier (complexMatrix (blockAvg s N)ᵀ *ᵥ wave j)
        (aliasIndexEquiv s N (l, k)) =
      ((s : ℂ) * aliasF s (torusMomentum l) k) * (if j = l then (N : ℂ)^4 else 0) := by
  classical
  let a := aliasIndexEquiv s N (l, k)
  have hpair (y : TorusSite N) :
      ∑ x, (blockAvg s N y x : ℂ) * conj (wave a x) =
        ((s : ℂ) * aliasF s (torusMomentum l) k) * conj (wave l y) := by
    have hl := congrArg (fun v : TorusSite N → ℂ => conj (v y)) (block_wave h4 hs l k)
    simpa only [a, Matrix.mulVec, dotProduct, complexMatrix, Matrix.map_apply, ofRealHom_eq_coe,
      Pi.smul_apply, smul_eq_mul, map_sum, map_mul, conj_ofReal, ← ofReal_natCast] using hl
  calc
    _ = ∑ y, wave j y * ∑ x, (blockAvg s N y x : ℂ) * conj (wave a x) := by
      simp only [torusFourier, ← conj_wave, Matrix.mulVec, dotProduct, complexMatrix,
        Matrix.map_apply, Matrix.transpose_apply, ofRealHom_eq_coe, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = ((s : ℂ) * aliasF s (torusMomentum l) k) * (∑ y, wave j y * conj (wave l y)) := by
      simp_rw [hpair, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = _ := by
      have hortho : (∑ y, wave j y * conj (wave l y)) =
          if j = l then (N : ℂ)^4 else 0 := by
        simp only [conj_wave]
        exact (h1 N).1 j l
      rw [hortho]

private theorem adjoint_wave (h1 : TorusFourier.Stmt) (h4 : GaussianReference.planeWave.Stmt)
    {s N : ℕ} [NeZero s] [NeZero N] (hs : Odd s) (j : TorusSite N) :
    complexMatrix (blockAvg s N)ᵀ *ᵥ wave j =
      ∑ k : Fin 4 → Fin s,
        (((s : ℂ)^3)⁻¹ * aliasF s (torusMomentum j) k) • wave (aliasIndexEquiv s N (j, k)) := by
  classical
  funext x
  rw [(h1 (s * N)).2.1 (complexMatrix (blockAvg s N)ᵀ *ᵥ wave j) x]
  change ((↑(s * N) : ℂ)^4)⁻¹ * (∑ i, torusFourier _ i * wave i x) = _
  rw [← (aliasIndexEquiv s N).sum_comp]
  simp only [Fintype.sum_prod_type, adjoint_coefficient h1 h4 hs, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [ite_eq_left rfl]
    push_cast
    have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne s
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
    field_simp
  · intro l _ hl
    simp [Ne.symm hl]
  · simp

private theorem smoothing_symbol_pos (p : Fin 4 → ℝ) :
    0 < 1 - omegaSymbol p / 64 := by
  have hω : omegaSymbol p ≤ 16 := calc
    _ ≤ ∑ _ : Fin 4, (4 : ℝ) := by
      apply Finset.sum_le_sum
      intro c _
      linarith only [Real.neg_one_le_cos (p c)]
    _ = _ := by norm_num
  linarith only [hω]

private theorem smoothing_wave {N : ℕ} [NeZero N] (j : TorusSite N) :
    complexMatrix (smoothing N) *ᵥ wave j =
      ((1 - omegaSymbol (torusMomentum j) / 64 : ℝ) : ℂ) • wave j := by
  rw [smoothing, complex_add, complex_smul, complex_one, add_mulVec, one_mulVec, smul_mulVec,
    laplacian_wave]
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_sub, ofReal_div, ofReal_inv,
    ofReal_ofNat, ofReal_one]
  ring

private theorem fine_covariance_wave {b : ℕ} [NeZero b] (m N : ℕ) [NeZero N]
    (ν t : ℝ) (hν : 0 < ν) (ht : 0 < t)
    (j : TorusSite N) (k : Fin 4 → Fin (b ^ m)) :
    complexMatrix (refEnergy b m N ν t)⁻¹ *ᵥ wave (aliasIndexEquiv (b ^ m) N (j, k)) =
      (((b ^ m : ℕ) : ℂ)^2 / aliasA (b ^ m) ν t (torusMomentum j) k) •
        wave (aliasIndexEquiv (b ^ m) N (j, k)) := by
  let s := b ^ m
  let l := aliasIndexEquiv s N (j, k)
  let ω := omegaSymbol (torusMomentum l)
  let B := 1 - ω / 64
  let A := aliasA s ν t (torusMomentum j) k
  have hB : 0 < B := smoothing_symbol_pos _
  have hω : 0 ≤ ω := Finset.sum_nonneg fun c _ =>
    mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one (torusMomentum l c)))
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have hAeq : A = ν * (s : ℝ)^2 * ω / B + t := by
    dsimp only [A, ω, B, l, aliasA]
    rw [aliasIndex_momentum]
  have hA : 0 < A := by
    rw [hAeq]
    positivity
  have hBinv := inverse_wave (smoothing (s * N))
    ((isUnit_iff_isUnit_det _).mp (referenceMatricesPosDef (s * N)).1.isUnit)
    (wave l) (B : ℂ) (by exact_mod_cast hB.ne') (smoothing_wave l)
  have hneg : complexMatrix (-laplacian (s * N)) *ᵥ wave l = (ω : ℂ) • wave l := by
    have hmat : complexMatrix (-laplacian (s * N)) =
        -(complexMatrix (laplacian (s * N))) := by
      ext x y
      exact ofReal_neg _
    rw [hmat, neg_mulVec, laplacian_wave, ← neg_smul, neg_neg]
  have hE : complexMatrix (refEnergy b m N ν t) *ᵥ wave l =
      ((A / (s : ℝ)^2 : ℝ) : ℂ) • wave l := by
    rw [refEnergy, complex_add, complex_smul, complex_mul, add_mulVec, smul_mulVec,
      ← mulVec_mulVec, hBinv, mulVec_smul, hneg, complex_smul, smul_mulVec, complex_one, one_mulVec]
    have hscalar : (ν : ℝ) * (B⁻¹ * ω) + t / ((b : ℝ)^m)^2 = A / (s : ℝ)^2 := by
      rw [hAeq]
      have hscast : (s : ℝ) = (b : ℝ)^m := Nat.cast_pow b m
      rw [← hscast]
      field_simp [hB.ne', hs.ne']
    rw [smul_smul, smul_smul, ← add_smul]
    exact congrArg (fun r : ℂ => r • wave l) (by
      exact_mod_cast (show ν * B⁻¹ * ω + t / ((b : ℝ)^m)^2 = A / (s : ℝ)^2 by
        simpa only [mul_assoc] using hscalar))
  have hEinv := inverse_wave (refEnergy b m N ν t)
    ((isUnit_iff_isUnit_det _).mp ((referenceMatricesPosDef N).2 b m ν t hν ht).1.isUnit)
    (wave l) ((A / (s : ℝ)^2 : ℝ) : ℂ)
    (by exact_mod_cast (div_pos hA (pow_pos hs 2)).ne') hE
  change complexMatrix (refEnergy b m N ν t)⁻¹ *ᵥ wave l =
    ((s : ℂ)^2 / (A : ℂ)) • wave l
  simpa only [ofReal_div, ofReal_pow, ofReal_natCast, inv_div] using hEinv

/-- The covariance eigenvalue is the sum over aliases in paper equation `e.alias`. -/
public theorem gaussianReferenceAlias_of (h1 : Phi44.TorusFourier.Stmt)
    (_h2 : Phi44.TorusPoissonSummation.Stmt) (_h3 : Phi44.ContourShift.periodic.Stmt)
    (h4 : Phi44.GaussianReference.planeWave.Stmt) : Phi44.GaussianReference.alias.Stmt := by
  classical
  intro b _ _ hb N _ _ m ν hν t ht j x
  let s := b ^ m
  have hs : Odd s := hb.pow
  have hνpos : 0 < ν := lt_of_lt_of_le (by norm_num) hν.1
  change (complexMatrix (refCov b m N ν t) *ᵥ wave j) x = _
  rw [refCov, complex_add, complex_mul, complex_mul, complex_smul, complex_one, add_mulVec,
    smul_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, adjoint_wave h1 h4 hs]
  have hFine (k : Fin 4 → Fin s) :
      complexMatrix (refEnergy b m N ν t)⁻¹ *ᵥ wave (aliasIndexEquiv s N (j, k)) =
        ((s : ℂ)^2 / aliasA s ν t (torusMomentum j) k) • wave (aliasIndexEquiv s N (j, k)) :=
    fine_covariance_wave m N ν t hνpos ht j k
  have hBlock (k : Fin 4 → Fin s) :
      complexMatrix (blockAvg (b ^ m) N) *ᵥ wave (aliasIndexEquiv s N (j, k)) =
        ((s : ℂ) * aliasF s (torusMomentum j) k) • wave j :=
    block_wave h4 hs j k
  simp only [mulVec_sum, mulVec_smul, hFine, hBlock, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change _ = (↑(tau b m + ∑ k : Fin 4 → Fin s,
    aliasF s (torusMomentum j) k ^ 2 / aliasA s ν t (torusMomentum j) k) : ℂ) * wave j x
  simp only [ofReal_add, ofReal_sum, ofReal_div, ofReal_pow, add_mul, Finset.sum_mul]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne s
  rw [div_eq_mul_inv, div_eq_mul_inv]
  calc
    _ = ((s : ℂ)^3)⁻¹ * (s : ℂ)^3 *
        ((aliasF s (torusMomentum j) k : ℂ)^2 *
          (aliasA s ν t (torusMomentum j) k : ℂ)⁻¹ * wave j x) := by ring
    _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero _ hs0), one_mul]

end Phi44.Proofs
