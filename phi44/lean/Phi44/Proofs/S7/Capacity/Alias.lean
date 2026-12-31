module

public import Phi44.Statements.S7.BlockAveragePlaneWave
public import Phi44.Statements.Foundations.Fnd.Fourier
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The Fourier equation for the extension

Paper lines 1058–1062. The central alias is separated before dividing
by the other eigenvalues, allowing the central eigenvalue to vanish.
-/

open Matrix Finset
open scoped Matrix

namespace Phi44.Proofs

/-- The fine plane wave on alias `k` of the coarse wave `j`. -/
@[expose] public noncomputable def capacityAliasWave {b N : ℕ} [NeZero N]
    (j : TorusSite N) (k : Fin 4 → Fin b) (x : TorusSite (b * N)) : ℂ :=
  Complex.exp ((2 * Real.pi *
    (∑ c, (((j c).val + N * (k c : ℕ)) * (x c).val : ℕ) : ℝ) / (b * N) : ℝ) *
    Complex.I)

private theorem capacity_alias_wave_char {b N : ℕ} [NeZero b] [NeZero N]
    (j : TorusSite N) (k : Fin 4 → Fin b) (x : TorusSite (b * N)) :
    capacityAliasWave j k x =
      ∏ c, ZMod.stdAddChar
        (((j c).val + N * (k c : ℕ) : ℕ) * x c : ZMod (b * N)) := by
  unfold capacityAliasWave
  have he (c : Fin 4) :
      ZMod.stdAddChar (((j c).val + N * (k c : ℕ) : ℕ) * x c : ZMod (b * N)) =
      Complex.exp ((2 * Real.pi *
        ((((j c).val + N * (k c : ℕ)) * (x c).val : ℕ) : ℝ) / (b * N) : ℝ) *
        Complex.I) := by
    have hc : ((((j c).val + N * (k c : ℕ)) * (x c).val : ℕ) : ZMod (b * N)) =
        (((j c).val + N * (k c : ℕ) : ℕ) * x c : ZMod (b * N)) := by simp
    rw [← hc, ← Int.cast_natCast, ZMod.stdAddChar_coe]
    push_cast
    ring_nf
  simp_rw [he, ← Complex.exp_sum]
  congr 1
  push_cast
  simp only [sum_div, sum_mul, mul_sum]

private theorem capacity_alias_wave_add {b N : ℕ} [NeZero b] [NeZero N]
    (j : TorusSite N) (k : Fin 4 → Fin b) (x y : TorusSite (b * N)) :
    capacityAliasWave j k (x + y) = capacityAliasWave j k x * capacityAliasWave j k y := by
  simp only [capacity_alias_wave_char, Pi.add_apply, mul_add, AddChar.map_add_eq_mul,
    Finset.prod_mul_distrib]

/-- Every convolution is diagonal on the alias waves that enter (998). -/
public theorem capacity_alias_convolution {b N : ℕ} [NeZero b] [NeZero N]
    {S : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ} (hS : IsConvolution S)
    (j : TorusSite N) (k : Fin 4 → Fin b) :
    S.map Complex.ofRealHom *ᵥ capacityAliasWave j k =
      (∑ z, (S 0 z : ℂ) * capacityAliasWave j k z) • capacityAliasWave j k := by
  funext x
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Pi.smul_apply, smul_eq_mul]
  calc
    _ = ∑ z, (S x (z + x) : ℂ) * capacityAliasWave j k (z + x) :=
      (Equiv.sum_comp (Equiv.addRight x) (fun y => (S x y : ℂ) * capacityAliasWave j k y)).symm
    _ = _ := by
      rw [sum_mul]
      refine sum_congr rfl fun z _ => ?_
      simpa only [zero_add, capacity_alias_wave_add, mul_assoc] using
        congrArg (fun u : ℝ => (u : ℂ) * (capacityAliasWave j k z * capacityAliasWave j k x))
          (hS x 0 z)

/-- The coefficient of an alias in the extension of a coarse plane wave.
The central alias `k₀` need not have nonzero eigenvalue. -/
@[expose] public noncomputable def capacityAliasRatio {K : Type} [DecidableEq K]
    (s : K → ℂ) (k₀ k : K) : ℂ :=
  if k = k₀ then 1 else s k₀ / s k

/-- Equation (998) on the real Fourier grid, with the removable central
ratio evaluated as one. -/
public theorem capacity_alias_wave_of (hT : GaussianReference.planeWave.Stmt)
    (hTT : BlockAverage.adjointPlaneWave.Stmt) {b N : ℕ} [NeZero b] [NeZero N]
    (hb : Odd b) (j : TorusSite N) (k₀ : Fin 4 → Fin b)
    (S : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ) (s : (Fin 4 → Fin b) → ℂ)
    (hS : ∀ k, S.map Complex.ofRealHom *ᵥ capacityAliasWave j k = s k • capacityAliasWave j k)
    (hs : ∀ k ≠ k₀, s k ≠ 0)
    (hInv : IsUnit (S + (blockAvg b N)ᵀ * blockAvg b N).det) :
    let a := fun k => (aliasF b (torusMomentum j) k : ℂ)
    let r := capacityAliasRatio s k₀
    let d := (b : ℂ) ^ 2 * s k₀ + ∑ k, a k ^ 2 * r k
    d ≠ 0 →
    (((S + (blockAvg b N)ᵀ * blockAvg b N)⁻¹ * (blockAvg b N)ᵀ).map Complex.ofRealHom *ᵥ
      fun y => Complex.exp (wavePhase j y * Complex.I)) =
      ∑ k, ((a k * r k) / ((b : ℂ) * d)) • capacityAliasWave j k := by
  classical
  intro a r d hd
  let T := blockAvg b N
  let A := S + Tᵀ * T
  let wave : TorusSite N → ℂ := fun y => Complex.exp (wavePhase j y * Complex.I)
  let α := fun k => a k * r k / ((b : ℂ) * d)
  let v := ∑ k, α k • capacityAliasWave j k
  let m := ∑ k, a k ^ 2 * r k
  have hb₀ : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
  have hTv (k) : T.map Complex.ofRealHom *ᵥ capacityAliasWave j k = ((b : ℂ) * a k) • wave := by
    funext y
    simpa only [T, a, wave, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe, Pi.smul_apply,
      smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_natCast, capacityAliasWave] using
      hT b hb N j k y
  have hTt : Tᵀ.map Complex.ofRealHom *ᵥ wave =
      ∑ k, (((b : ℂ) ^ 3)⁻¹ * a k) • capacityAliasWave j k := by
    funext x
    simpa only [T, a, wave, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe, Matrix.transpose_apply,
      Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast, capacityAliasWave,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] using hTT b N hb j x
  have hTv' : T.map Complex.ofRealHom *ᵥ v = (m / d) • wave := by
    simp only [v, mulVec_sum, mulVec_smul, hTv, smul_smul, ← sum_smul]
    congr 1
    dsimp only [m]
    rw [sum_div]
    refine sum_congr rfl fun k _ => ?_
    dsimp only [α]
    field_simp [hd, hb₀]
  have hrs (k) : r k * s k = s k₀ := by
    by_cases h : k = k₀
    · simp [r, capacityAliasRatio, h]
    · simp [r, capacityAliasRatio, h, hs k h]
  have hAv : A.map Complex.ofRealHom *ᵥ v = Tᵀ.map Complex.ofRealHom *ᵥ wave := by
    have hmap (U V : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ) :
        (U + V).map Complex.ofRealHom = U.map Complex.ofRealHom + V.map Complex.ofRealHom :=
      Matrix.map_add _ Complex.ofReal_add U V
    dsimp only [A]
    rw [hmap, add_mulVec, Matrix.map_mul (f := Complex.ofRealHom), ← mulVec_mulVec, hTv',
      mulVec_smul, hTt]
    simp only [v, mulVec_sum, mulVec_smul, hS, smul_smul, smul_sum, ← sum_add_distrib, ← add_smul]
    refine sum_congr rfl fun k _ => ?_
    congr 1
    have he : α k * s k = a k * s k₀ / ((b : ℂ) * d) := by
      dsimp only [α]
      rw [div_mul_eq_mul_div, mul_assoc, hrs]
    rw [he]
    change a k * s k₀ / ((b : ℂ) * d) + (m / d) * (((b : ℂ) ^ 3)⁻¹ * a k) =
      ((b : ℂ) ^ 3)⁻¹ * a k
    have hdm : d = (b : ℂ) ^ 2 * s k₀ + m := rfl
    field_simp [hd, hb₀]
    rw [hdm]
    ring
  have hprod :
      A⁻¹.map Complex.ofRealHom * A.map Complex.ofRealHom = 1 := by
    rw [← Matrix.map_mul (f := Complex.ofRealHom), Matrix.nonsing_inv_mul _ hInv,
      Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)]
  change (A⁻¹ * Tᵀ).map Complex.ofRealHom *ᵥ wave = v
  rw [Matrix.map_mul (f := Complex.ofRealHom), ← mulVec_mulVec, ← hAv, mulVec_mulVec, hprod, one_mulVec]

end Phi44.Proofs
