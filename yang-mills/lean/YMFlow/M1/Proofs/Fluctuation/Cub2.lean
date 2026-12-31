module

public import YMFlow.M1.Proofs.Fluctuation.Cub1
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc30
import YMFlow.Lib.Taylor.Taylor10
import YMFlow.Lib.Torus.Torus06

/-!
# The aliases: `Π(S - G)Π = O(|k|⁻¹)` (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

theorem card_centred {b : ℕ} (hb : Odd b) : ((centredCube b).card : ℝ) = (b : ℝ) ^ 4 := by
  rw [centredCube, Fintype.card_piFinset, card_Icc_odd hb]
  simp

theorem kEuc_div (k : Dir → ℝ) {c : ℝ} (hc : 0 < c) : kEuc (fun α => k α / c) = kEuc k / c := by
  unfold kEuc
  rw [← Real.sqrt_sq hc.le, ← Real.sqrt_div' _ (sq_nonneg c), Real.sqrt_sq hc.le]
  congr 1
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [div_pow]

theorem kz_lower {b r : ℕ} (hb : 0 < b) (hA : Symbols.Alias b r 1) {k : Dir → ℝ} (hk : k ∈ kbox)
    (z : Pt ℤ) : kEuc k / (2 * b) ≤ kEuc (fineMom b 1 k z) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have he := Lib.Misc.kEuc_nonneg k
  by_cases hz : z = 0
  · subst hz
    have e : fineMom b 1 k 0 = fun α => k α / b := by
      funext α; simp [fineMom]
    rw [e, kEuc_div k hb']
    exact div_le_div_of_nonneg_left he hb' (by linarith)
  · have h2 := (hA k hk).2.1 z
    obtain ⟨α, hα⟩ := Function.ne_iff.1 hz
    have hz1 : 1 ≤ Analytic.zsq z := by
      unfold Analytic.zsq
      have : (1 : ℝ) ≤ ((z α : ℤ) : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ z α ^ 2 := by
          have := sq_pos_of_ne_zero (show z α ≠ 0 from hα); omega
        exact_mod_cast this
      exact this.trans (Finset.single_le_sum (fun j _ => sq_nonneg (((z j : ℤ) : ℝ)))
        (Finset.mem_univ α))
    have hs : 1 ≤ Real.sqrt (Analytic.zsq z) := Real.one_le_sqrt.2 hz1
    have hpi := Real.pi_pos
    have hk2 := Lib.Misc.kEuc_le hk
    refine le_trans ?_ h2
    rw [pow_one, div_le_div_iff₀ (by positivity) hb']
    have h3 : 0 ≤ 2 * Real.pi * (b : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hk2 hb'.le, mul_le_mul_of_nonneg_left hs h3]

/-- The per-alias identity `Π T (1/|h_z|²) Tᴴ Π = Π T (Π_z/|h_z|²) Tᴴ Π`, by `Proj`. -/
theorem proj_sandwich {b r : ℕ} (hb : Odd b) (hP : Symbols.Proj b r 1) (k : Dir → ℝ) (z : Pt ℤ)
    (M : Matrix Dir Dir ℂ) (a : ℂ) :
    piK k * Tz b r k z * (M - a • 1) * (Tz b r k z)ᴴ * piK k =
      piK k * Tz b r k z * (M - a • piK (fineMom b 1 k z)) * (Tz b r k z)ᴴ * piK k := by
  have h := hP (fineMom b 1 k z)
  rw [smul_fineMom' hb, Lib.Taylor.piK_add_int] at h
  change piK k * Tz b r k z * piK (fineMom b 1 k z) = piK k * Tz b r k z at h
  simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one]
  rw [h]

theorem mnorm_mul5 (A B C D E : Matrix Dir Dir ℂ) :
    mnorm (A * B * C * D * E) ≤ 256 * mnorm A * mnorm B * mnorm C * mnorm D * mnorm E := by
  have nA := Lib.Torus.mnorm_nonneg A
  have nB := Lib.Torus.mnorm_nonneg B
  have nC := Lib.Torus.mnorm_nonneg C
  have nD := Lib.Torus.mnorm_nonneg D
  have nE := Lib.Torus.mnorm_nonneg E
  have h1 := Lib.Misc.mnorm_mul A B
  have h2 := Lib.Misc.mnorm_mul (A * B) C
  have h3 := Lib.Misc.mnorm_mul (A * B * C) D
  have h4 := Lib.Misc.mnorm_mul (A * B * C * D) E
  calc _ ≤ 4 * mnorm (A * B * C * D) * mnorm E := h4
    _ ≤ 4 * (4 * mnorm (A * B * C) * mnorm D) * mnorm E := by gcongr
    _ ≤ 4 * (4 * (4 * mnorm (A * B) * mnorm C) * mnorm D) * mnorm E := by gcongr
    _ ≤ 4 * (4 * (4 * (4 * mnorm A * mnorm B) * mnorm C) * mnorm D) * mnorm E := by gcongr
    _ = _ := by ring

theorem PSGP_eq {b r : ℕ} (hb : Odd b) (hP : Symbols.Proj b r 1) (Y : (Dir → ℝ) → Matrix Dir Dir ℂ)
    (k : Dir → ℝ) :
    piK k * (conjSymbol b r 1 Y k - Gsym b r k) * piK k =
      ((((b : ℝ) ^ 4)⁻¹ : ℝ) : ℂ) • ∑ z ∈ centredCube b, piK k * Tz b r k z *
        (Y (fineMom b 1 k z) - ((hsq (fineMom b 1 k z) : ℂ)⁻¹) • piK (fineMom b 1 k z)) *
          (Tz b r k z)ᴴ * piK k := by
  rw [Gsym, conjSymbol, conjSymbol, ellC_inv_pow, pow_one, ← smul_sub, ← Finset.sum_sub_distrib,
    Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← proj_sandwich hb hP k z]
  simp only [Tz, mul_sub, sub_mul, Matrix.mul_assoc]

theorem prod_inv_le (z : Pt ℤ) (r : ℕ) : ∏ α, ((1 + |((z α : ℤ) : ℝ)|)⁻¹) ^ r ≤ 1 :=
  Finset.prod_le_one (fun α _ => by positivity) fun α _ =>
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith [abs_nonneg ((z α : ℤ) : ℝ)]))

section Bounds

variable {b r : ℕ} (hb : Odd b) (hP : Symbols.Proj b r 1) (hA : Symbols.Alias b r 1)
  {η ν : ℝ} (hη : 0 < η) (hν : 0 < ν) {K : Kern} (hK : InClass η ν K)
  (hL : _root_.YMFlow.Legendre.Stmt) {k : Dir → ℝ} (hk : k ∈ kbox) (hk0 : k ≠ 0)
  (hcub : ∀ q, mnorm (K.symbolK q - symbolK0 q) ≤ η⁻¹ * kEuc q ^ 3)

include hb hP hA hη hν hK hL hk hk0 hcub

theorem PSGP_bound :
    mnorm (piK k * (conjSymbol b r 1 K.transInv k - Gsym b r k) * piK k) ≤
      256 * (2 ^ (4 * r) * b) ^ 2 * (η⁻¹ ^ 2 * Real.pi ^ 4) * (2 * b) * (kEuc k)⁻¹ := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb.pos
  have he := Lib.Misc.kEuc_pos hk0
  have hpi := Real.pi_pos
  set B := 256 * (2 ^ (4 * r) * (b : ℝ)) ^ 2 * (η⁻¹ ^ 2 * Real.pi ^ 4) * (2 * b) * (kEuc k)⁻¹
  have hterm : ∀ z ∈ centredCube b, mnorm (piK k * Tz b r k z *
      (K.transInv (fineMom b 1 k z) - ((hsq (fineMom b 1 k z) : ℂ)⁻¹) • piK (fineMom b 1 k z)) *
        (Tz b r k z)ᴴ * piK k) ≤ B := fun z hz => by
    have hm := fineMom_mem hb hk hz
    have hn := fineMom_ne hb hk hk0 z
    have hT : mnorm (Tz b r k z) ≤ 2 ^ (4 * r) * b := by
      have := (hA k hk).1 z hm
      rw [pow_one] at this
      refine this.trans ?_
      have := prod_inv_le z r
      have h0 : (0 : ℝ) ≤ 2 ^ (4 * r) * b := by positivity
      nlinarith
    have hT' := (Lib.Misc.mnorm_ct (Tz b r k z)).trans hT
    have hX := CK_diff hη hν hK hL hm hn hcub
    have hz' := kz_lower hb.pos hA hk z
    have hinv : (kEuc (fineMom b 1 k z))⁻¹ ≤ 2 * b * (kEuc k)⁻¹ := by
      have hpos : 0 < kEuc k / (2 * b) := by positivity
      calc (kEuc (fineMom b 1 k z))⁻¹ ≤ (kEuc k / (2 * b))⁻¹ := inv_anti₀ hpos hz'
        _ = 2 * b * (kEuc k)⁻¹ := by field_simp
    have hX' : mnorm (K.transInv (fineMom b 1 k z) -
        ((hsq (fineMom b 1 k z) : ℂ)⁻¹) • piK (fineMom b 1 k z)) ≤
        η⁻¹ ^ 2 * Real.pi ^ 4 * (2 * b * (kEuc k)⁻¹) :=
      hX.trans (mul_le_mul_of_nonneg_left hinv (by positivity))
    refine (mnorm_mul5 _ _ _ _ _).trans ?_
    have p1 := mnorm_piOf (hvec k)
    have := Lib.Torus.mnorm_nonneg (piK k)
    have := Lib.Torus.mnorm_nonneg (Tz b r k z)
    have := Lib.Torus.mnorm_nonneg (Tz b r k z)ᴴ
    have := Lib.Torus.mnorm_nonneg (K.transInv (fineMom b 1 k z) -
        ((hsq (fineMom b 1 k z) : ℂ)⁻¹) • piK (fineMom b 1 k z))
    calc _ ≤ 256 * 1 * (2 ^ (4 * r) * b) * (η⁻¹ ^ 2 * Real.pi ^ 4 * (2 * b * (kEuc k)⁻¹)) *
          (2 ^ (4 * r) * b) * 1 := by gcongr; exacts [p1, p1]
      _ = B := by ring
  rw [PSGP_eq hb hP]
  refine (Lib.Misc.mnorm_smul_Fluctuation _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hB : 0 ≤ B := by positivity
  calc _ ≤ ((b : ℝ) ^ 4)⁻¹ * ∑ z ∈ centredCube b, B := by
        gcongr
        exact (Lib.Misc.mnorm_sum _ _).trans (Finset.sum_le_sum hterm)
    _ = B := by rw [Finset.sum_const, nsmul_eq_mul, card_centred hb]; field_simp

end Bounds

end YMFlow.M1.Fluctuation
