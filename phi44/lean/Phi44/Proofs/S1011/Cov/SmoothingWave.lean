module

public import Phi44.Defs.S7.Reference
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! Smoothing of a plane wave by the first-observation matrix, as used in paper line 3065.
The Fourier calculation is adapted from `Phi44.Proofs.S7.RefAlias`. -/

open scoped Matrix ComplexConjugate
open Complex Matrix

namespace Phi44.Proofs

@[expose] public noncomputable def covariance_planeWave {N : ℕ} (j x : TorusSite N) : ℂ :=
  exp (wavePhase j x * I)

private theorem wave_char {N : ℕ} [NeZero N] (j x : TorusSite N) :
    covariance_planeWave j x = ZMod.stdAddChar (∑ c, j c * x c) := by
  have hc : (∑ c, j c * x c) =
      ((∑ c, (j c).val * (x c).val : ℕ) : ZMod N) := by
    simp only [Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [hc, ← Int.cast_natCast, ZMod.stdAddChar_coe]
  unfold covariance_planeWave wavePhase
  push_cast
  ring_nf

public theorem covariance_planeWave_add {N : ℕ} [NeZero N] (j x y : TorusSite N) :
    covariance_planeWave j (x + y) = covariance_planeWave j x * covariance_planeWave j y := by
  simp only [wave_char, Pi.add_apply, mul_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul]

private theorem char_unit {N : ℕ} [NeZero N] (j : TorusSite N) (c : Fin 4) :
    (∑ d, j d * unitSite c d) = j c := by
  classical
  simp [unitSite, Pi.single_apply, mul_ite]

private theorem wave_unit {N : ℕ} [NeZero N] (j : TorusSite N) (c : Fin 4) :
    covariance_planeWave j (unitSite c) = exp (torusMomentum j c * I) := by
  rw [wave_char, char_unit, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  unfold torusMomentum
  push_cast
  ring_nf

private theorem wave_neg_unit {N : ℕ} [NeZero N] (j : TorusSite N) (c : Fin 4) :
    covariance_planeWave j (-unitSite c) = exp (-(torusMomentum j c : ℂ) * I) := by
  rw [wave_char]
  have h : (∑ d, j d * (-unitSite c) d) = -j c := by
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, char_unit]
  rw [h, AddChar.map_neg_eq_inv]
  have hu : ZMod.stdAddChar (j c) = exp (torusMomentum j c * I) := by
    rw [← char_unit j c, ← wave_char, wave_unit]
  rw [hu, ← exp_neg, neg_mul]

@[expose] public noncomputable def covariance_complexMatrix {ι κ : Type*} (A : Matrix ι κ ℝ) : Matrix ι κ ℂ :=
  A.map ofRealHom

private theorem complex_smul {ι κ : Type*} (r : ℝ) (A : Matrix ι κ ℝ) :
    covariance_complexMatrix (r • A) = (r : ℂ) • covariance_complexMatrix A := by
  ext i j
  exact ofReal_mul _ _

private theorem complex_add {ι κ : Type*} (A B : Matrix ι κ ℝ) :
    covariance_complexMatrix (A + B) = covariance_complexMatrix A + covariance_complexMatrix B := by
  ext i j
  exact ofReal_add _ _

private theorem complex_one {ι : Type*} [DecidableEq ι] :
    covariance_complexMatrix (1 : Matrix ι ι ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [covariance_complexMatrix, Matrix.one_apply, h]

private theorem laplacian_complex {N : ℕ} [NeZero N] (v : TorusSite N → ℂ) (x : TorusSite N) :
    (covariance_complexMatrix (laplacian N) *ᵥ v) x =
      ∑ c, (v (x + unitSite c) + v (x - unitSite c) - 2 * v x) := by
  classical
  have hc (y : TorusSite N) : covariance_complexMatrix (laplacian N) x y =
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
    covariance_complexMatrix (laplacian N) *ᵥ covariance_planeWave j =
      (-(omegaSymbol (torusMomentum j) : ℂ)) • covariance_planeWave j := by
  funext x
  rw [laplacian_complex]
  simp only [sub_eq_add_neg, covariance_planeWave_add, wave_unit, wave_neg_unit, Pi.smul_apply, smul_eq_mul,
    omegaSymbol, ofReal_sum, ofReal_mul, ofReal_add, ofReal_neg, ofReal_one, ofReal_ofNat,
    ← Finset.sum_neg_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  have h := (Complex.two_cos (torusMomentum j c)).symm
  rw [← ofReal_cos] at h
  linear_combination covariance_planeWave j x * h

public theorem covariance_smoothing_planeWave {N : ℕ} [NeZero N] (j : TorusSite N) :
    covariance_complexMatrix (smoothing N) *ᵥ covariance_planeWave j =
      ((1 - omegaSymbol (torusMomentum j) / 64 : ℝ) : ℂ) • covariance_planeWave j := by
  rw [smoothing, complex_add, complex_smul, complex_one, add_mulVec, one_mulVec, smul_mulVec,
    laplacian_wave]
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_sub, ofReal_div, ofReal_inv,
    ofReal_ofNat, ofReal_one]
  ring

end Phi44.Proofs
