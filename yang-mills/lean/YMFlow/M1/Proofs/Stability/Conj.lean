module

public import YMFlow.M1.Proofs.Stability.Comp
public import YMFlow.M1.Statements.Kernels
import YMFlow.Lib.Haar.Haar01
import YMFlow.Lib.Misc.Misc09

/-!
# Stability: the aliases stay in the cube, the projections, the sandwich and the bound of the conjugated symbol
-/

public section

namespace YMFlow.M1.Stability

open YMFlow Matrix

theorem fineMom_mem_kbox (b j : ℕ) (hb : Odd b) {k : Dir → ℝ} (hk : k ∈ kbox) {z : Pt ℤ}
    (hz : z ∈ centredCube (b ^ j)) : fineMom b j k z ∈ kbox := by
  have hq : Odd (b ^ j) := hb.pow
  obtain ⟨S, hS⟩ := hq
  rw [mem_centredCube_iff _ ⟨S, hS⟩] at hz
  rw [Lib.Misc.mem_kbox_iff] at hk ⊢
  intro a
  have h1 := hz a
  have e2 : ((((b ^ j : ℕ) : ℤ) - 1) / 2) = S := by rw [hS]; push_cast; omega
  rw [e2] at h1
  have hS0 : ((b ^ j : ℕ) : ℝ) = 2 * S + 1 := by rw [hS]; push_cast; ring
  have hz1 : (-(S : ℝ)) ≤ (z a : ℝ) := by exact_mod_cast h1.1
  have hz2 : (z a : ℝ) ≤ S := by exact_mod_cast h1.2
  have hpos : (0 : ℝ) < 2 * S + 1 := by positivity
  simp only [fineMom]
  rw [hS0]
  have hk1 := hk a
  have hpi := Real.pi_pos
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

theorem fineMom_ne_zero (b j : ℕ) (hb : Odd b) {k : Dir → ℝ} (hk : k ∈ kbox) (hk0 : k ≠ 0)
    (z : Pt ℤ) : fineMom b j k z ≠ 0 := by
  intro h
  apply hk0
  have hq : Odd (b ^ j) := hb.pow
  obtain ⟨S, hS⟩ := hq
  have hS0 : ((b ^ j : ℕ) : ℝ) = 2 * S + 1 := by rw [hS]; push_cast; ring
  have hpos : (0 : ℝ) < 2 * S + 1 := by positivity
  rw [Lib.Misc.mem_kbox_iff] at hk
  have hpi := Real.pi_pos
  funext a
  have h1 : (k a + 2 * Real.pi * z a) / ((b ^ j : ℕ) : ℝ) = 0 := congrFun h a
  rw [hS0, div_eq_zero_iff] at h1
  have h2 : k a + 2 * Real.pi * z a = 0 := h1.resolve_right hpos.ne'
  have hka := hk a
  have hza : z a = 0 := by
    by_contra hne
    have hz1 : (1 : ℝ) ≤ |(z a : ℝ)| := by
      have : (1 : ℤ) ≤ |z a| := Int.one_le_abs hne
      exact_mod_cast this
    have : |k a| = 2 * Real.pi * |(z a : ℝ)| := by
      have : k a = -(2 * Real.pi * z a) := by linarith
      rw [this, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have hka' : |k a| ≤ Real.pi := abs_le.2 ⟨hka.1, hka.2⟩
    nlinarith
  simp [hza] at h2
  simpa using h2

theorem conj_norm_bound (b r j : ℕ) (C : ℝ) (hC : Symbols.Conj b r j C) (hb : Odd b)
    (Y : (Dir → ℝ) → Matrix Dir Dir ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hY : ∀ u ∈ kbox, u ≠ 0 → mnorm (Y u) ≤ M) {k : Dir → ℝ} (hk : k ∈ kbox) (hk0 : k ≠ 0) :
    mnorm (conjSymbol b r j Y k) ≤ C * (((b : ℝ) ^ j)⁻¹) ^ 2 * M := by
  classical
  have h1 := hC.2 (fun u => if u = 0 then 0 else Y u) M (by
    intro u hu
    by_cases h0 : u = 0
    · simp only [h0, if_true]
      have : mnorm (0 : Matrix Dir Dir ℂ) = 0 := by simp [mnorm]
      rw [this]; exact hM
    · simp only [h0, if_false]; exact hY u hu h0) k hk
  have h2 : conjSymbol b r j Y k = conjSymbol b r j (fun u => if u = 0 then 0 else Y u) k := by
    refine Lib.Haar.conjSymbol_congr b r j _ _ k fun z hz => ?_
    rw [if_neg (fineMom_ne_zero b j hb hk hk0 z)]
  rw [h2]
  exact h1

theorem piK_period (u k : Dir → ℝ) (h : ∀ a, ∃ n : ℤ, u a = k a + 2 * Real.pi * n) :
    piK u = piK k := by
  unfold piK
  rw [Lib.Haar.hvec_period u k h]

theorem sandwich (b r : ℕ) (hP : Symbols.Proj b r 1) (X : (Dir → ℝ) → Matrix Dir Dir ℂ)
    (k : Dir → ℝ) (hb0 : 0 < b) :
    piK k * conjSymbol b r 1 (fun u => piK u * X u * piK u) k * piK k =
      piK k * conjSymbol b r 1 X k * piK k := by
  unfold conjSymbol
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  set u := fineMom b 1 k z with hu
  set T := That b r 1 (realK u) with hT
  have hpk : piK (((b : ℝ) ^ 1) • u) = piK k := by
    refine piK_period _ _ fun a => ⟨z a, ?_⟩
    simp only [hu, fineMom, Pi.smul_apply, smul_eq_mul, pow_one]
    have : (b : ℝ) ≠ 0 := by positivity
    field_simp
  have h1 : piK k * T * piK u = piK k * T := by
    have := hP u
    rwa [hpk] at this
  have h2 : piK u * Tᴴ * piK k = Tᴴ * piK k := by
    have := congrArg Matrix.conjTranspose h1
    simpa [Matrix.conjTranspose_mul, Lib.Misc.piOf_herm, piK, Matrix.mul_assoc] using this
  calc piK k * (T * (piK u * X u * piK u) * Tᴴ) * piK k
      = (piK k * T * piK u) * X u * (piK u * Tᴴ * piK k) := by simp only [Matrix.mul_assoc]
    _ = (piK k * T) * X u * (Tᴴ * piK k) := by rw [h1, h2]
    _ = _ := by simp only [Matrix.mul_assoc]

end YMFlow.M1.Stability
