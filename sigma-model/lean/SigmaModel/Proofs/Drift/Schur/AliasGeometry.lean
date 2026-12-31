module

public import SigmaModel.Proofs.Drift.Schur.Grid
public import SigmaModel.Proofs.Obs.FreeStep.Symbol
public import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Tactic.FieldSimp

/-!
# Centred aliases for an ordinary grid

Re-centering a fine momentum preserves its waves. The centred alias indices
remain distinct modulo the fine period, giving the lower bound away from the
principal alias in L2317–L2326.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftSchur

open FreeStep

@[expose] noncomputable def momentumPeriod (n : Lattice) : Fin 2 → ℂ :=
  fun i => (2 * Real.pi : ℝ) * (n i : ℂ)

theorem wave_periodic_shift (p : Fin 2 → ℂ) (n x : Lattice) :
    Bg.latticeWave (p + momentumPeriod n) x = Bg.latticeWave p x := by
  have h : Complex.I * (∑ i, (p + momentumPeriod n) i * (x i : ℂ)) =
      Complex.I * (∑ i, p i * (x i : ℂ)) + (∑ i, n i * x i : ℤ) * (2 * Real.pi * Complex.I) := by
    simp only [Fin.sum_univ_two, momentumPeriod, Pi.add_apply, Int.cast_add, Int.cast_mul,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [Bg.latticeWave, h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rfl

theorem waveSymbol_periodic_shift (κ : Lattice → ℝ) (p : Fin 2 → ℂ) (n : Lattice) :
    waveSymbol κ (p + momentumPeriod n) = waveSymbol κ p := by
  simp only [waveSymbol, wave_periodic_shift]

theorem momentum_center (p : Fin 2 → ℂ) :
    ∃ q : Fin 2 → ℂ, ∃ n : Lattice, (∀ i, |(q i).re| ≤ Real.pi) ∧
      p = q + momentumPeriod n := by
  let n : Lattice := fun i => toIocDiv Real.two_pi_pos (-Real.pi) (p i).re
  let q := p - momentumPeriod n
  refine ⟨q, n, fun i => ?_, (sub_add_cancel p (momentumPeriod n)).symm⟩
  have he : (q i).re = toIocMod Real.two_pi_pos (-Real.pi) (p i).re := by
    have h := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) (p i).re
    dsimp [q, momentumPeriod, n]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.intCast_re,
      Complex.ofReal_im, Complex.intCast_im, mul_zero, sub_zero]
    rw [zsmul_eq_mul] at h
    linarith only [h]
  rw [he]
  have h := toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) (p i).re
  exact abs_le.mpr ⟨h.1.le, by linarith only [h.2]⟩

theorem ordinaryMat_transpose (φ : ℝ → ℝ) (L : ℕ) :
    (ordinaryGrid φ L).matᵀ = (ordinaryGrid φ L).mat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ordinaryGrid, StepGrid.mat, Matrix.transpose_apply]

theorem ordinaryMat_det (φ : ℝ → ℝ) (L : ℕ) :
    (ordinaryGrid φ L).mat.det = (L : ℤ) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [StepGrid.mat, ordinaryGrid, pow_two]

theorem ordinaryBlockDigits (φ : ℝ → ℝ) {L : ℕ} (hg : (ordinaryGrid φ L).IsLawful) :
    Bg.IsDigitSet (ordinaryGrid φ L).mat (ordinaryGrid φ L).block := by
  let g := ordinaryGrid φ L
  let d := ordinaryDigits φ (L := L) hg.side_pos
  let e := (Equiv.prodComm g.block Lattice).trans
    ((Equiv.refl Lattice).prodCongr d.symm) |>.trans (ordinarySites φ hg)
  have he : (e : g.block × Lattice → Lattice) =
      fun t => g.mat *ᵥ t.2 + t.1.val := by
    funext t
    rcases t with ⟨k, Y⟩
    funext i
    change ordinarySites φ hg (Y, d.symm k) i = (g.mat *ᵥ Y + k.val) i
    rw [ordinarySites_apply φ hg, Pi.add_apply, ordinaryMat_apply]
    have h : (d (d.symm k)).val = k.val := congrArg Subtype.val (d.apply_symm_apply k)
    exact congrArg ((L : ℤ) * Y i + ·) (congrFun h i)
  unfold Bg.IsDigitSet
  rw [← he]
  exact e.bijective

theorem ordinaryBlock_card {φ : ℝ → ℝ} {L : ℕ} (hg : (ordinaryGrid φ L).IsLawful) :
    (ordinaryGrid φ L).block.card = L ^ 2 := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (ordinaryDigits φ (L := L) hg.side_pos)]
  simp

theorem ordinaryAlias_apply (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L)
    (p : Fin 2 → ℂ) (a : Lattice) (i : Fin 2) :
    Bg.aliasMomentum (ordinaryGrid φ L).mat p a i =
      (p i + momentumPeriod a i) / (L : ℂ) := by
  let T : Matrix (Fin 2) (Fin 2) ℂ :=
    ((ordinaryGrid φ L).matᵀ).map (fun n : ℤ => (n : ℂ))
  have ht : T.det ≠ 0 := by
    dsimp [T]
    rw [← Int.cast_det, ordinaryMat_transpose, ordinaryMat_det]
    exact_mod_cast pow_ne_zero 2 (show (L : ℤ) ≠ 0 by exact_mod_cast hL.ne')
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have he : Bg.aliasMomentum (ordinaryGrid φ L).mat p a =
      fun j => (p j + momentumPeriod a j) / (L : ℂ) := by
    apply Matrix.mulVec_injective_of_det_ne_zero ht
    change T *ᵥ (T⁻¹ *ᵥ _) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht),
      Matrix.one_mulVec]
    funext j
    fin_cases j <;>
      simp [T, ordinaryGrid, StepGrid.mat, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
        momentumPeriod] <;> field_simp
  exact congrFun he i

theorem centredAlias {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L) (p : Fin 2 → ℂ) (a : Lattice) :
    ∃ q : Fin 2 → ℂ, ∃ n : Lattice,
      (∀ i, |(q i).re| ≤ Real.pi) ∧
      Bg.aliasMomentum (ordinaryGrid φ L).mat p a = q + momentumPeriod n ∧
      ∀ i, (L : ℝ) * (q i).re = (p i).re + 2 * Real.pi * ((a i - (L : ℤ) * n i : ℤ) : ℝ) ∧
        (q i).im = (p i).im / L := by
  obtain ⟨q, n, hq, he⟩ := momentum_center (Bg.aliasMomentum (ordinaryGrid φ L).mat p a)
  refine ⟨q, n, hq, he, fun i => ?_⟩
  have hi := congrFun he i
  rw [ordinaryAlias_apply φ hL] at hi
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hmul := (div_eq_iff hLc).mp hi
  have hre := congrArg Complex.re hmul
  have him := congrArg Complex.im hmul
  simp only [Pi.add_apply, momentumPeriod, Complex.add_re, Complex.mul_re, Complex.add_im,
    Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, mul_zero, zero_mul, sub_zero,
    add_zero, zero_add] at hre him
  push_cast
  refine ⟨by linarith only [hre], (eq_div_iff hLr.ne').mpr him.symm⟩

theorem centredAlias_index_injective {φ : ℝ → ℝ} {L : ℕ} {D : Finset Lattice}
    (hD : Bg.IsDigitSet (ordinaryGrid φ L).mat D)
    (n : D → Lattice) :
    Function.Injective (fun a : D => a.val - (ordinaryGrid φ L).mat *ᵥ n a) := by
  intro a b h
  have he : (ordinaryGrid φ L).mat *ᵥ n b + a.val =
      (ordinaryGrid φ L).mat *ᵥ n a + b.val := by
    apply add_right_cancel (b := -((ordinaryGrid φ L).mat *ᵥ n a +
      (ordinaryGrid φ L).mat *ᵥ n b))
    convert h using 1 <;> abel
  exact congrArg Prod.fst (hD.injective (show
    (fun t : D × Lattice => (ordinaryGrid φ L).mat *ᵥ t.2 + t.1.val) (a, n b) =
    (fun t : D × Lattice => (ordinaryGrid φ L).mat *ᵥ t.2 + t.1.val) (b, n a) from he))

noncomputable def aliasCenter (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L)
    (p : Fin 2 → ℂ) (l : Lattice) : Fin 2 → ℂ :=
  (centredAlias (φ := φ) hL p l).choose

theorem aliasCenter_data (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L)
    (p : Fin 2 → ℂ) (l : Lattice) :
    let q := aliasCenter φ hL p l
    ∃ n : Lattice, (∀ i, |(q i).re| ≤ Real.pi) ∧
      Bg.aliasMomentum (ordinaryGrid φ L).mat p l = q + momentumPeriod n ∧
      ∀ i, (L : ℝ) * (q i).re = (p i).re + 2 * Real.pi * ((l i - (L : ℤ) * n i : ℤ) : ℝ) ∧
        (q i).im = (p i).im / L :=
  (centredAlias (φ := φ) hL p l).choose_spec

end SigmaModel.DriftSchur
