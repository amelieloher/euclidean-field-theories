module

public import Phi44.Statements.S7.ReferenceAlias
import Phi44.Proofs.S7.Ref.ProfileFourier
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Phi44.Proofs.Foundations.Fnd.Fourier.Block
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Phi44.Proofs.S7.RefPlaneWave

/-!
# Translation of the reference energy

The reference matrices have the symmetries used for the force
remainder in Proposition 8.22, paper line 2612.
-/

open Matrix Complex Finset
open scoped Matrix ComplexConjugate

namespace Phi44.Proofs

private theorem exports_reference_formWave_add {N : ℕ} [NeZero N]
    (j x y : TorusSite N) :
    formWave j (x + y) = formWave j x * formWave j y := by
  simp only [formWave_char, Pi.add_apply, mul_add, sum_add_distrib, AddChar.map_add_eq_mul]

private theorem exports_formWave_norm {N : ℕ} (j x : TorusSite N) : ‖formWave j x‖ = 1 := by
  simp [formWave, Complex.norm_exp, Complex.mul_re]

private theorem exports_formWave_conj {N : ℕ} (j x : TorusSite N) :
    conj (formWave j x) = Complex.exp (-(wavePhase j x * Complex.I)) := by
  simp only [formWave, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]

private theorem exports_formWave_unit_mul {N : ℕ} (j x : TorusSite N) :
    formWave j x * conj (formWave j x) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, exports_formWave_norm]
  norm_num

private theorem exports_matrix_translate_of_wave {N : ℕ} [NeZero N]
    (A : Matrix (TorusSite N) (TorusSite N) ℝ) (eig : TorusSite N → ℂ)
    (he : ∀ j x, ∑ y, (A x y : ℂ) * formWave j y = eig j * formWave j x)
    (a x y : TorusSite N) :
    A (x + a) (y + a) = A x y := by
  have hh := ((torusFourier N).2.2.2 A eig he).1
  apply Complex.ofReal_injective
  rw [hh, hh]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  change eig j * formWave j (x + a) * _ = eig j * formWave j x * _
  simp only [← exports_formWave_conj, exports_reference_formWave_add, map_mul]
  calc
    _ = (eig j * formWave j x * conj (formWave j y)) *
          (formWave j a * conj (formWave j a)) := by ring
    _ = _ := by rw [exports_formWave_unit_mul, mul_one]

/-- Covariance and precision commute with all coarse translations. -/
public theorem exports_refCov_translate (ha : GaussianReference.alias.Stmt) {b N : ℕ} [NeZero b] [NeZero N]
    (hb : 3 ≤ b) (hodd : Odd b) (hN : Even N) (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (a x y : TorusSite N) :
    refCov b m N ν t (x + a) (y + a) = refCov b m N ν t x y ∧
      (refCov b m N ν t)⁻¹ (x + a) (y + a) = (refCov b m N ν t)⁻¹ x y := by
  let S (p : TorusSite N) : ℝ := tau b m + ∑ k : Fin 4 → Fin (b ^ m),
    aliasF (b ^ m) (torusMomentum p) k ^ 2 / aliasA (b ^ m) ν t (torusMomentum p) k
  let C := refCov b m N ν t
  have hC (j x : TorusSite N) : ∑ y, (C x y : ℂ) * formWave j y = (S j : ℂ) * formWave j x :=
    ha b hb hodd N hN m ν hν t ht.1 j x
  have hνpos : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  have hUnit : IsUnit C.det := (isUnit_iff_isUnit_det _).mp
    ((referenceMatricesPosDef N).2 b m ν t hνpos ht.1).2.isUnit
  have hS (j : TorusSite N) : S j ≠ 0 := by
    intro hz
    have hzero (x : TorusSite N) : ∑ y, (C x y : ℂ) * formWave j y = 0 := by
      simpa only [hz, ofReal_zero, zero_mul] using hC j x
    have hzero' : (C.map Complex.ofRealHom) *ᵥ formWave j = 0 := by
      funext x
      exact hzero x
    have hi := congrArg (fun w : TorusSite N → ℂ => C⁻¹.map Complex.ofRealHom *ᵥ w) hzero'
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ hUnit,
      Matrix.map_one (Complex.ofRealHom : ℝ → ℂ) (map_zero Complex.ofRealHom) (map_one Complex.ofRealHom),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hi
    have hn := congrFun hi (0 : TorusSite N)
    have hw : formWave j 0 = 1 := by simp [formWave, wavePhase]
    rw [hw, Pi.zero_apply] at hn
    exact one_ne_zero hn
  exact ⟨exports_matrix_translate_of_wave C (fun j => (S j : ℂ)) hC a x y,
    exports_matrix_translate_of_wave C⁻¹ (fun j => ((S j)⁻¹ : ℝ))
      (fun j => inv_formWave C hUnit (formWave j) (S j) (hS j) (hC j)) a x y⟩

private theorem exports_scaleSite_val {s N : ℕ} [NeZero s] [NeZero N] (y : TorusSite N) (k : Fin 4) :
    (scaleSite s y k).val = (y k).val * s := by
  rw [scaleSite, ZMod.val_natCast, Nat.mod_eq_of_lt]
  rw [Nat.mul_comm s N]
  exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt (y k)) (NeZero.pos s)

private theorem exports_alias_scale_wave {s N : ℕ} [NeZero s] [NeZero N]
    (j a : TorusSite N) (k : Fin 4 → Fin s) :
    formWave (profileAliasIndex s N (j, k)) (scaleSite s a) = formWave j a := by
  let n : ℕ := ∑ d, (k d).val * (a d).val
  have he : wavePhase (profileAliasIndex s N (j, k)) (scaleSite s a) = wavePhase j a + 2 * Real.pi * n := by
    simp only [wavePhase, profileAliasIndex_val, exports_scaleSite_val, n]
    push_cast
    have h : (∑ d : Fin 4, ((j d).val + N * (k d).val : ℝ) * ((a d).val * s)) =
        (s : ℝ) * (∑ d : Fin 4, ((j d).val : ℝ) * (a d).val) +
          (s : ℝ) * N * (∑ d : Fin 4, ((k d).val : ℝ) * (a d).val) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [h]
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne s), Nat.cast_ne_zero.mpr (NeZero.ne N)]
  unfold formWave
  rw [he, ofReal_add, add_mul, exp_add]
  have hphase : (((2 * Real.pi * n : ℝ) : ℂ) * I) = (n : ℂ) * (2 * Real.pi * I) := by push_cast; ring
  rw [hphase, exp_nat_mul, exp_two_pi_mul_I, one_pow, mul_one]

/-- The conditional mean has the combined fine and coarse translation
symmetry used to express the Wick kernel in relative coordinates. -/
public theorem exports_condMean_translate (ha : GaussianReference.alias.Stmt) {b N : ℕ} [NeZero b] [NeZero N]
    (hb : 3 ≤ b) (hodd : Odd b) (hN : Even N) (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (a y : TorusSite N) (x : TorusSite (b ^ m * N)) :
    condMean b 0 m N ν t (x + scaleSite (b ^ m) a) (y + a) = condMean b 0 m N ν t x y := by
  have h := condMean_zero_fourier (gaussianReferencePlaneWave_of torusFourier blockAverageAdjointPlaneWave)
    ha torusFourier hb hodd hN m hν ht
  apply Complex.ofReal_injective
  have h₁ := h (x + scaleSite (b ^ m) a) (y + a)
  have h₂ := h x y
  rw [h₁, h₂]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  simp only [exports_reference_formWave_add, exports_alias_scale_wave, map_mul]
  have hh : (∑ k : Fin 4 → Fin (b ^ m), ((aliasF (b ^ m) (torusMomentum j) k : ℂ) /
        aliasA (b ^ m) ν t (torusMomentum j) k) *
        (formWave (profileAliasIndex (b ^ m) N (j, k)) x * formWave j a)) =
      (∑ k : Fin 4 → Fin (b ^ m), ((aliasF (b ^ m) (torusMomentum j) k : ℂ) /
        aliasA (b ^ m) ν t (torusMomentum j) k) *
        formWave (profileAliasIndex (b ^ m) N (j, k)) x) * formWave j a := by
    simp only [Finset.sum_mul, mul_assoc]
  rw [hh]
  linear_combination
    (∑ k : Fin 4 → Fin (b ^ m), ((aliasF (b ^ m) (torusMomentum j) k : ℂ) /
      aliasA (b ^ m) ν t (torusMomentum j) k) * formWave (profileAliasIndex (b ^ m) N (j, k)) x) *
    periodicRefPrecision (b ^ m) (tau b m) ν t (fun k => (torusMomentum j k : ℂ)) *
    conj (formWave j y) * (exports_formWave_unit_mul j a)

end Phi44.Proofs
