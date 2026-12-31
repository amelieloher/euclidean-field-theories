module

public import YMFlow.M1.Proofs.Symbols.GreenReal
public import YMFlow.Lib.Haar.Haar01
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Misc.Misc13

/-!
# `Green`
-/

@[expose] public section

namespace YMFlow.M1.Symbols

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

/-- The bound on the terms `z ≠ 0`. -/
noncomputable def greenE (r : ℕ) : ℝ := 2 ^ (8 * r) / 4 * Lib.Haar.sumConst ^ 4

theorem greenE_nonneg (r : ℕ) : 0 ≤ greenE r := by
  have := Lib.Haar.sumConst_nonneg
  unfold greenE
  positivity

/-- The constant `c` of `Green`. -/
noncomputable def greenc (r : ℕ) : ℝ := (2 / Real.pi) ^ (2 * (4 * r + 1)) * (4 / Real.pi ^ 2)

/-- The constant `C` of the statement (also the constant of (e.conj)). -/
noncomputable def greenC (r : ℕ) : ℝ :=
  conjConst r + (Real.pi ^ 2 / 4 + 4 * Real.pi ^ 2 * greenE r) +
    ((2 + 2 * r) * Real.pi ^ 2 / 32 + Real.pi ^ 4 / 192 + greenE r) + 1

theorem conjConst_nonneg (r : ℕ) : 0 ≤ conjConst r := by
  have := Lib.Haar.sumConst_nonneg
  unfold conjConst
  positivity

theorem greenc_pos (r : ℕ) : 0 < greenc r := by unfold greenc; positivity

theorem gsum_decomp {b : ℕ} (hb : Odd b) (r : ℕ) (hr : 1 ≤ r) (j : ℕ) (i : Dir) (k : Dir → ℝ)
    (hk : k ∈ kbox) :
    ∃ R : ℝ, 0 ≤ R ∧ R ≤ greenE r ∧
      gsum b r j i k = aval b r j i k / (((b : ℝ) ^ j) ^ 2 * hsq (fineMom b j k 0)) + R := by
  have hbj : Odd (b ^ j) := hb.pow
  have hLpos : (0 : ℝ) < (b : ℝ) ^ j := by have := hb.pos; positivity
  have h0 := zero_mem_centredCube (ℓ := b ^ j) hbj.pos
  set C := centredCube (b ^ j) with hC
  set R : ℝ := (((b : ℝ) ^ j)⁻¹) ^ 4 * ∑ z ∈ C.erase 0,
    ‖tdiag b r j i (fineMom b j k z)‖ ^ 2 / hsq (fineMom b j k z) with hR
  refine ⟨R, ?_, ?_, ?_⟩
  · rw [hR]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ =>
      div_nonneg (by positivity) (Lib.Misc.hsq_nonneg _))
  · rw [hR]
    have h1 : ∑ z ∈ C.erase 0, ‖tdiag b r j i (fineMom b j k z)‖ ^ 2 / hsq (fineMom b j k z) ≤
        ∑ z ∈ C.erase 0, 2 ^ (8 * r) / 4 * ((b : ℝ) ^ j) ^ 4 *
          ∏ α, ((1 + |((z α : ℤ) : ℝ)|)⁻¹) ^ (2 * r) :=
      Finset.sum_le_sum fun z hz => term_le hb r j k hk (Finset.mem_of_mem_erase hz)
        (Finset.ne_of_mem_erase hz) i
    have h2 : ∑ z ∈ C.erase 0, ∏ α, ((1 + |((z α : ℤ) : ℝ)|)⁻¹) ^ (2 * r) ≤ Lib.Haar.sumConst ^ 4 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun z _ _ => by positivity)).trans (Lib.Haar.sum_alias_le hbj r hr)
    calc (((b : ℝ) ^ j)⁻¹) ^ 4 * ∑ z ∈ C.erase 0, ‖tdiag b r j i (fineMom b j k z)‖ ^ 2 / hsq (fineMom b j k z)
        ≤ (((b : ℝ) ^ j)⁻¹) ^ 4 * ∑ z ∈ C.erase 0, 2 ^ (8 * r) / 4 * ((b : ℝ) ^ j) ^ 4 *
          ∏ α, ((1 + |((z α : ℤ) : ℝ)|)⁻¹) ^ (2 * r) := by gcongr
      _ = 2 ^ (8 * r) / 4 * ∑ z ∈ C.erase 0, ∏ α, ((1 + |((z α : ℤ) : ℝ)|)⁻¹) ^ (2 * r) := by
          rw [← Finset.mul_sum]
          field_simp
      _ ≤ greenE r := by
          unfold greenE
          gcongr
  · unfold gsum
    rw [← Finset.add_sum_erase C _ h0, mul_add, hR]
    congr 1
    rw [norm_tdiag_zero_sq hb r j i k]
    field_simp

theorem green_kbox {b : ℕ} (hb : Odd b) (r : ℕ) (hr : 1 ≤ r) (j : ℕ) (i : Dir) (k : Dir → ℝ)
    (hk : k ∈ kbox) (hpos : 0 < hsq k) :
    greenc r / hsq k ≤ gsum b r j i k ∧ gsum b r j i k ≤ greenC r / hsq k ∧
      |gsum b r j i k - 1 / hsq k| ≤ greenC r := by
  have hbj : Odd (b ^ j) := hb.pow
  have hLpos : (0 : ℝ) < (b : ℝ) ^ j := by have := hb.pos; positivity
  have hL1 : (1 : ℝ) ≤ (b : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast hb.pos)
  obtain ⟨R, hR0, hRE, hg⟩ := gsum_decomp hb r hr j i k hk
  have hκ : fineMom b j k 0 ∈ kbox := Lib.Haar.fineMom_mem_kbox hbj (zero_mem_centredCube hbj.pos) hk
  have hs : 0 < Lib.Misc.sqn k := lt_of_lt_of_le hpos (hsq_le k)
  have hsκ := sqn_fineMom_zero b j k
  have h1 := hsq_ge hκ
  have h2 := hsq_le (fineMom b j k 0)
  have h3 := hsq_ge_fourth (fineMom b j k 0)
  have h4 := hsq_ge_fourth k
  have hL2 : 0 < ((b : ℝ) ^ j) ^ 2 := by positivity
  have hL2' : 1 ≤ ((b : ℝ) ^ j) ^ 2 := one_le_pow₀ hL1
  rw [hsκ] at h1 h2 h3
  have ha1 : 4 / Real.pi ^ 2 * Lib.Misc.sqn k ≤ ((b : ℝ) ^ j) ^ 2 * hsq (fineMom b j k 0) := by
    calc 4 / Real.pi ^ 2 * Lib.Misc.sqn k = ((b : ℝ) ^ j) ^ 2 * (4 / Real.pi ^ 2 * (Lib.Misc.sqn k / ((b : ℝ) ^ j) ^ 2)) := by
          field_simp
      _ ≤ _ := by gcongr
  have ha2 : ((b : ℝ) ^ j) ^ 2 * hsq (fineMom b j k 0) ≤ Lib.Misc.sqn k := by
    calc _ ≤ ((b : ℝ) ^ j) ^ 2 * (Lib.Misc.sqn k / ((b : ℝ) ^ j) ^ 2) := by gcongr
      _ = _ := by field_simp
  have ha3 : Lib.Misc.sqn k - Lib.Misc.sqn k ^ 2 / 12 ≤ ((b : ℝ) ^ j) ^ 2 * hsq (fineMom b j k 0) := by
    have : ((b : ℝ) ^ j) ^ 2 * (Lib.Misc.sqn k / ((b : ℝ) ^ j) ^ 2 - (Lib.Misc.sqn k / ((b : ℝ) ^ j) ^ 2) ^ 2 / 12) =
        Lib.Misc.sqn k - Lib.Misc.sqn k ^ 2 / (12 * ((b : ℝ) ^ j) ^ 2) := by field_simp
    have h5 : Lib.Misc.sqn k ^ 2 / 12 ≥ Lib.Misc.sqn k ^ 2 / (12 * ((b : ℝ) ^ j) ^ 2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
      nlinarith
    calc Lib.Misc.sqn k - Lib.Misc.sqn k ^ 2 / 12 ≤ Lib.Misc.sqn k - Lib.Misc.sqn k ^ 2 / (12 * ((b : ℝ) ^ j) ^ 2) := by linarith
      _ = _ := this.symm
      _ ≤ _ := by gcongr
  have hhd : |hsq k - ((b : ℝ) ^ j) ^ 2 * hsq (fineMom b j k 0)| ≤ Lib.Misc.sqn k ^ 2 / 12 := by
    have := hsq_le k
    rw [abs_le]
    constructor <;> linarith
  have key := green_real r (A := aval b r j i k) (R := R) (E := greenE r)
    (α0 := (2 / Real.pi) ^ (2 * (4 * r + 1))) hs (greenE_nonneg r) (aval_le_one hb r j i k)
    (aval_ge hb r j i k hk) (one_sub_aval_le hb r j i k) ha1 ha2 (hsq_ge hk) (hsq_le k) hhd
    (sqn_le_of_mem hk) hR0 hRE (by positivity)
  rw [← hg] at key
  obtain ⟨k1, k2, k3⟩ := key
  have hC1 : Real.pi ^ 2 / 4 + 4 * Real.pi ^ 2 * greenE r ≤ greenC r := by
    unfold greenC
    have := conjConst_nonneg r
    have : 0 ≤ (2 + 2 * (r : ℝ)) * Real.pi ^ 2 / 32 + Real.pi ^ 4 / 192 + greenE r := by
      have := greenE_nonneg r
      positivity
    linarith
  have hC2 : (2 + 2 * r) * Real.pi ^ 2 / 32 + Real.pi ^ 4 / 192 + greenE r ≤ greenC r := by
    unfold greenC
    have := conjConst_nonneg r
    have : 0 ≤ Real.pi ^ 2 / 4 + 4 * Real.pi ^ 2 * greenE r := by
      have := greenE_nonneg r
      positivity
    linarith
  refine ⟨k1, k2.trans (by gcongr), k3.trans hC2⟩

end YMFlow.M1.Symbols
