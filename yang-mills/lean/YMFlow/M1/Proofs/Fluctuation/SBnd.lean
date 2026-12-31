module

public import YMFlow.M1.Proofs.Fluctuation.Leg3
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Torus.Torus06

/-!
# Bounds on the conjugated symbol `S` of `C_K` (helper of Fluctuation)

On the complement of `h(k)`: `(η⁻¹+1)⁻¹ x*Gx ≤ x*Sx ≤ η⁻¹ x*Gx` with `G` the conjugated symbol of
`|h|⁻²` (Statement 4.5, `Green`), by `Proj` and the bounds on `C_K` at the aliases.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

theorem ellC_inv_pow (b : ℕ) : (ellC b 1)⁻¹ ^ 4 = ((((b : ℝ) ^ 4)⁻¹ : ℝ) : ℂ) := by
  simp [ellC]

/-- `T_z = T̂(k_z)`. -/
def Tz (b r : ℕ) (k : Dir → ℝ) (z : Pt ℤ) : Matrix Dir Dir ℂ := That b r 1 (realK (fineMom b 1 k z))

theorem qf_conjSymbol (b r : ℕ) (Y : (Dir → ℝ) → Matrix Dir Dir ℂ) (k : Dir → ℝ) (u : Dir → ℂ) :
    Lib.Torus.qf (conjSymbol b r 1 Y k) u =
      ((b : ℝ) ^ 4)⁻¹ * ∑ z ∈ centredCube b, Lib.Torus.qf (Y (fineMom b 1 k z)) ((Tz b r k z)ᴴ *ᵥ u) := by
  rw [conjSymbol, ellC_inv_pow, Lib.Torus.qf_smul, Lib.Torus.qf_sum, pow_one]
  simp only [Lib.Torus.qf_conj, Tz]

theorem proj_conj {b r : ℕ} (hb : Odd b) (hP : Symbols.Proj b r 1) (k : Dir → ℝ) {u : Dir → ℂ}
    (hu : piK k *ᵥ u = u) (z : Pt ℤ) :
    piK (fineMom b 1 k z) *ᵥ ((Tz b r k z)ᴴ *ᵥ u) = (Tz b r k z)ᴴ *ᵥ u := by
  have h := congrArg conjTranspose (hP (fineMom b 1 k z))
  rw [smul_fineMom' hb, Lib.Taylor.piK_add_int] at h
  simp only [conjTranspose_mul, piK, Lib.Misc.piOf_herm] at h
  rw [← hu, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mul_assoc]
  simp only [piK, Tz]
  rw [h]

/-- `G`, the conjugated symbol of `|h|⁻²`. -/
def Gsym (b r : ℕ) (k : Dir → ℝ) : Matrix Dir Dir ℂ :=
  conjSymbol b r 1 (fun u => ((hsq u : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) k

theorem qf_hinv (k : Dir → ℝ) (c : ℝ) (u : Dir → ℂ) :
    Lib.Torus.qf ((c : ℂ) • (((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ))) u = c * ((hsq k)⁻¹ * Lib.Torus.nsq u) := by
  rw [Lib.Torus.qf_smul, show ((hsq k : ℂ)⁻¹) = (((hsq k)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Lib.Torus.qf_smul, Lib.Torus.qf_one]

theorem qf_Gsym (b r : ℕ) (k : Dir → ℝ) (u : Dir → ℂ) :
    Lib.Torus.qf (Gsym b r k) u = ((b : ℝ) ^ 4)⁻¹ *
      ∑ z ∈ centredCube b, (hsq (fineMom b 1 k z))⁻¹ * Lib.Torus.nsq ((Tz b r k z)ᴴ *ᵥ u) := by
  rw [Gsym, qf_conjSymbol]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  have := qf_hinv (fineMom b 1 k z) 1 ((Tz b r k z)ᴴ *ᵥ u)
  rw [Complex.ofReal_one, one_smul, one_mul] at this
  exact this

theorem green_qf {b r : ℕ} {cG CG : ℝ} (hG : Symbols.Green b r 1 cG CG) {k : Dir → ℝ}
    (hk : hsq k ≠ 0) (u : Dir → ℂ) :
    cG * ((hsq k)⁻¹ * Lib.Torus.nsq u) ≤ Lib.Torus.qf (Gsym b r k) u ∧ Lib.Torus.qf (Gsym b r k) u ≤ CG * ((hsq k)⁻¹ * Lib.Torus.nsq u) := by
  obtain ⟨-, h2, h3, -⟩ := hG k hk
  have a2 := Lib.Torus.qf_le_of_le h2 u
  have a3 := Lib.Torus.qf_le_of_le h3 u
  rw [qf_hinv] at a2 a3
  exact ⟨a2, a3⟩

section Bounds

variable {b r : ℕ} (hb : Odd b) (hP : Symbols.Proj b r 1)
  {η ν : ℝ} (hη : 0 < η) (hν : 0 < ν) {K : Kern} (hK : InClass η ν K)
  (hL : _root_.YMFlow.Legendre.Stmt) {k : Dir → ℝ} (hk : k ∈ kbox) (hk0 : k ≠ 0)

include hb hη hν hK hL hk hk0

include hP

theorem S_le_G {u : Dir → ℂ} (hu : piK k *ᵥ u = u) :
    Lib.Torus.qf (conjSymbol b r 1 K.transInv k) u ≤ η⁻¹ * Lib.Torus.qf (Gsym b r k) u := by
  rw [qf_conjSymbol, qf_Gsym]
  have hs : ∑ z ∈ centredCube b, Lib.Torus.qf (K.transInv (fineMom b 1 k z)) ((Tz b r k z)ᴴ *ᵥ u) ≤
      ∑ z ∈ centredCube b, η⁻¹ * ((hsq (fineMom b 1 k z))⁻¹ * Lib.Torus.nsq ((Tz b r k z)ᴴ *ᵥ u)) :=
    Finset.sum_le_sum fun z hz => by
      have h := CK_upper hη hν hK hL (fineMom_mem hb hk hz) (fineMom_ne hb hk hk0 z)
        ((Tz b r k z)ᴴ *ᵥ u)
      rw [proj_conj hb hP k hu z] at h
      linarith
  rw [← Finset.mul_sum] at hs
  have hb4 : (0 : ℝ) ≤ ((b : ℝ) ^ 4)⁻¹ := by positivity
  linarith [mul_le_mul_of_nonneg_left hs hb4]

theorem G_le_S {u : Dir → ℂ} (hu : piK k *ᵥ u = u) :
    Lib.Torus.qf (Gsym b r k) u ≤ (η⁻¹ + 1) * Lib.Torus.qf (conjSymbol b r 1 K.transInv k) u := by
  rw [qf_conjSymbol, qf_Gsym]
  have hs : ∑ z ∈ centredCube b, (hsq (fineMom b 1 k z))⁻¹ * Lib.Torus.nsq ((Tz b r k z)ᴴ *ᵥ u) ≤
      ∑ z ∈ centredCube b, (η⁻¹ + 1) * Lib.Torus.qf (K.transInv (fineMom b 1 k z)) ((Tz b r k z)ᴴ *ᵥ u) :=
    Finset.sum_le_sum fun z hz => by
      have hm := fineMom_mem hb hk hz
      have hn := fineMom_ne hb hk hk0 z
      have h := CK_lower hη hν hK hL hm hn ((Tz b r k z)ᴴ *ᵥ u) (proj_conj hb hP k hu z)
      have hp := Lib.Misc.hsq_pos_of_ne (Lib.Misc.hvec_ne_zero hm hn)
      rw [inv_mul_le_iff₀ hp]
      linarith
  rw [← Finset.mul_sum] at hs
  have hb4 : (0 : ℝ) ≤ ((b : ℝ) ^ 4)⁻¹ := by positivity
  linarith [mul_le_mul_of_nonneg_left hs hb4]

end Bounds

end YMFlow.M1.Fluctuation
