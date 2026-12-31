module

public import SigmaModel.Proofs.Obs.Isometry.CurlKernel
public import SigmaModel.Proofs.Obs.Isometry.RowDivision
public import SigmaModel.Proofs.Obs.Isometry.CurlBounds
public import SigmaModel.Proofs.Obs.Isometry.CoefficientBounds
import Mathlib.Tactic.Ring

/-!
# Symbol of the curl Gram and linear symbol calculus for corrected lifts,
L988–L1000.
-/

public section

namespace SigmaModel.ObsIsometry

open Bg ObsEdgeLift Complex
open scoped Matrix

theorem edgeSymbol_add {A B : EdgeCoef} {a M N : ℝ} (ha : 0 < a)
    (hA : A.DistLe 0 a M) (hB : B.DistLe 0 a N)
    (p : Momentum) (hp : p ∈ momentumStrip (a / 2)) :
    edgeSymbol (A + B) p = edgeSymbol A p + edgeSymbol B p := by
  ext i j
  simp only [edgeSymbol, Matrix.of_apply, Matrix.add_apply, waveSymbol, Pi.add_apply,
    Complex.ofReal_add, add_mul]
  exact ((waveSymbol_weighted ha (entry_dist hA i j)).2.1 p hp).of_norm.tsum_add
    ((waveSymbol_weighted ha (entry_dist hB i j)).2.1 p hp).of_norm

theorem edgeSymbol_sub {A B : EdgeCoef} {a M N : ℝ} (ha : 0 < a)
    (hA : A.DistLe 0 a M) (hB : B.DistLe 0 a N)
    (p : Momentum) (hp : p ∈ momentumStrip (a / 2)) :
    edgeSymbol (A - B) p = edgeSymbol A p - edgeSymbol B p := by
  ext i j
  simp only [edgeSymbol, Matrix.of_apply, Matrix.sub_apply, waveSymbol, Pi.sub_apply,
    Complex.ofReal_sub, sub_mul]
  exact ((waveSymbol_weighted ha (entry_dist hA i j)).2.1 p hp).of_norm.tsum_sub
    ((waveSymbol_weighted ha (entry_dist hB i j)).2.1 p hp).of_norm

theorem edgeSymbol_smul (A : EdgeCoef) (t : ℝ) (p : Momentum) :
    edgeSymbol (t • A) p = (t : ℂ) • edgeSymbol A p := by
  ext i j
  simp only [edgeSymbol, Matrix.of_apply, Matrix.smul_apply, waveSymbol, Pi.smul_apply,
    smul_eq_mul, Complex.ofReal_mul, mul_assoc, tsum_mul_left]

private theorem curl_col_symbol (p : Momentum) (i : Fin 2) :
    waveSymbol (fun z => curlKer z (0, i)) p = curlRow (-p) i := by
  classical
  -- Each column contains two signed delta functions.
  fin_cases i
  · change waveSymbol (fun z => (if (0 : Lattice) = z then 1 else 0) -
      (if (0 : Lattice) = z + unitStep 1 then 1 else 0)) p = -forward (-p) 1
    have ht (z : Lattice) : (0 : Lattice) = z + unitStep 1 ↔ z = -unitStep 1 := by
      rw [eq_neg_iff_add_eq_zero, eq_comm]
    simp only [waveSymbol, ht, eq_comm (a := (0 : Lattice)), Complex.ofReal_sub,
      apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, sub_mul,
      ite_mul, one_mul, zero_mul]
    have hu : Summable (fun z : Lattice => if z = 0 then latticeWave p z else 0) :=
      summable_of_ne_finset_zero (s := {0}) (fun z hz => by
        have h : z ≠ 0 := by simpa using hz
        simp [h])
    have hv : Summable (fun z : Lattice => if z = -unitStep 1 then latticeWave p z else 0) :=
      summable_of_ne_finset_zero (s := {-unitStep 1}) (fun z hz => by
        have h : z ≠ -unitStep 1 := by simpa using hz
        simp [h])
    rw [hu.tsum_sub hv, tsum_eq_single 0, tsum_eq_single (-unitStep 1)]
    · simp only [ite_true, wave_at_zero, ← wave_neg, wave_step, forward]
      ring
    · intro z hz; simp [hz]
    · intro z hz; simp [hz]
  · change waveSymbol (fun z => (if (0 : Lattice) = z + unitStep 0 then 1 else 0) -
      (if (0 : Lattice) = z then 1 else 0)) p = forward (-p) 0
    have ht (z : Lattice) : (0 : Lattice) = z + unitStep 0 ↔ z = -unitStep 0 := by
      rw [eq_neg_iff_add_eq_zero, eq_comm]
    simp only [waveSymbol, ht, eq_comm (a := (0 : Lattice)), Complex.ofReal_sub,
      apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, sub_mul,
      ite_mul, one_mul, zero_mul]
    have hu : Summable (fun z : Lattice => if z = -unitStep 0 then latticeWave p z else 0) :=
      summable_of_ne_finset_zero (s := {-unitStep 0}) (fun z hz => by
        have h : z ≠ -unitStep 0 := by simpa using hz
        simp [h])
    have hv : Summable (fun z : Lattice => if z = 0 then latticeWave p z else 0) :=
      summable_of_ne_finset_zero (s := {0}) (fun z hz => by
        have h : z ≠ 0 := by simpa using hz
        simp [h])
    rw [hu.tsum_sub hv, tsum_eq_single (-unitStep 0), tsum_eq_single 0]
    · simp only [ite_true, wave_at_zero, ← wave_neg, wave_step, forward]
    · intro z hz; simp [hz]
    · intro z hz; simp [hz]

theorem curlCoef_symbol (p : Momentum) (i j : Fin 2) :
    edgeSymbol curlCoef p i j = curlRow (-p) i * curlRow p j := by
  have hfinite : ∀ l, Summable (fun z => (curlKer z (0, i) : ℂ) * latticeWave l z) := by
    intro l
    let S : Finset Lattice := {0, -unitStep 0, -unitStep 1}
    apply summable_of_ne_finset_zero (s := S)
    intro z hz
    have h₀ : z ≠ 0 := fun he => hz (by simp [S, he])
    have h₁ : z ≠ -unitStep 0 := fun he => hz (by simp [S, he])
    have h₂ : z ≠ -unitStep 1 := fun he => hz (by simp [S, he])
    have h (k : Fin 2) : (0 : Lattice) ≠ z + unitStep k := by
      intro he
      have hh : z = -unitStep k := by rw [eq_neg_iff_add_eq_zero, ← he]
      fin_cases k
      · exact h₁ hh
      · exact h₂ hh
    simp [curlKer, Ne.symm h₀, h]
  have hshift (k : Fin 2) :
      Summable (fun z => (curlKer (z - unitStep k) (0, i) : ℂ) * latticeWave p z) := by
    apply (Equiv.addRight (unitStep k)).summable_iff.mp
    convert (hfinite p).mul_right (phase p k) using 1
    funext z
    change (curlKer (z + unitStep k - unitStep k) (0, i) : ℂ) *
      latticeWave p (z + unitStep k) = _
    rw [add_sub_cancel_right, wave_add, wave_step, phase, mul_assoc]
  have hcol (z : Lattice) :
      curlCoef z i j = if j = 0 then curlKer z (0, i) - curlKer (z - unitStep 1) (0, i)
        else curlKer (z - unitStep 0) (0, i) - curlKer z (0, i) := curl_right _ _ _ _
  simp only [edgeSymbol, Matrix.of_apply, waveSymbol]
  simp_rw [hcol]
  fin_cases j
  · change (∑' z, ((curlKer z (0, i) - curlKer (z - unitStep 1) (0, i) : ℝ) : ℂ) *
      latticeWave p z) = curlRow (-p) i * (-forward p 1)
    simp only [Complex.ofReal_sub, sub_mul]
    rw [(hfinite p).tsum_sub (hshift 1)]
    change waveSymbol (fun z => curlKer z (0, i)) p -
      waveSymbol (fun z => curlKer (z - unitStep 1) (0, i)) p = _
    rw [wave_shift (fun z => curlKer z (0, i)), curl_col_symbol]
    unfold forward phase
    ring
  · change (∑' z, ((curlKer (z - unitStep 0) (0, i) - curlKer z (0, i) : ℝ) : ℂ) *
      latticeWave p z) = curlRow (-p) i * forward p 0
    simp only [Complex.ofReal_sub, sub_mul]
    rw [(hshift 0).tsum_sub (hfinite p)]
    change waveSymbol (fun z => curlKer (z - unitStep 0) (0, i)) p -
      waveSymbol (fun z => curlKer z (0, i)) p = _
    rw [wave_shift (fun z => curlKer z (0, i)), curl_col_symbol]
    unfold forward phase
    ring

theorem curlCoef_zero : edgeSymbol curlCoef (realMomentum 0) = 0 := by
  ext i j
  rw [curlCoef_symbol]
  fin_cases i <;> fin_cases j <;> simp [curlRow, forward, realMomentum]

end SigmaModel.ObsIsometry
