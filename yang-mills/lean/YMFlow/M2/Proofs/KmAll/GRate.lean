module

public import YMFlow.M2.Proofs.KmAll.Pre
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Defs.Aliases
public import YMFlow.M1.Defs.Fourier
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.LinearAlgebra.Matrix.IsDiag
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Taylor.Taylor36
import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.Torus06
import YMFlow.Lib.Torus.Torus11

/-!
# KmAll: the domain `𝒟_m` and the rate `|Ĝ_{m+n} - Ĝ_m| ≤ C b^{-2m}`

`D_z(k) = |h(k_z)|²` vanishes only if `k_z ∈ 2πℤ⁴`, which forces `k ∈ 2πℤ⁴` (`indm_of_hsq`). With
`S_m Y(k) = Σ_z t_{m,z}(k) Y(k_z)`, `S_1 S_m = S_{m+1}` and the recursion `Ĝ_{m+1} = 1 + S_1 Ĝ_m` give
`Ĝ_{m+n} - Ĝ_m = S_m(Ĝ_n - |h|⁻²)` (the symbol of `T^m(G_n - G_0)(T^*)^m`, 06:227), and the bound of
(e.conj) (`Symbols.Conj`) with `|Ĝ_n - |h|⁻²| ≤ C` (`Km`) gives the rate.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.KmAll

open YMFlow Matrix

theorem hsq_eq_zero_iff (κ : Dir → ℝ) :
    hsq κ = 0 ↔ ∀ i, ∃ n : ℤ, (n : ℝ) * (2 * Real.pi) = κ i := by
  rw [Lib.Misc.hsq_eq_Symbols]
  have hnn : ∀ i ∈ (Finset.univ : Finset Dir), 0 ≤ 2 - 2 * Real.cos (κ i) := fun i _ => by
    linarith [Real.cos_le_one (κ i)]
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  refine ⟨fun h i => ?_, fun h i _ => ?_⟩
  · have : Real.cos (κ i) = 1 := by linarith [h i (Finset.mem_univ i)]
    exact Real.cos_eq_one_iff _ |>.1 this
  · rw [(Real.cos_eq_one_iff _).2 (h i)]; ring

/-- Every real `k` with `|h(k)|² ≠ 0` is in `𝒟_m`. -/
theorem indm_of_hsq {b : ℕ} (hb : b ≠ 0) (m : ℕ) {k : Dir → ℝ} (hk : hsq k ≠ 0) :
    InDm b m (realK k) := by
  intro z _ hz
  rw [Lib.Torus.dz_eq, Complex.ofReal_eq_zero, hsq_eq_zero_iff] at hz
  apply hk
  rw [hsq_eq_zero_iff]
  intro i
  obtain ⟨n, hn⟩ := hz i
  refine ⟨n * (b ^ m : ℕ) - z i, ?_⟩
  have hB : ((b ^ m : ℕ) : ℝ) ≠ 0 := by positivity
  unfold fineMom at hn
  rw [eq_div_iff hB] at hn
  push_cast at hn ⊢
  linarith

theorem hsq_fineMom_ne {b : ℕ} (hb : b ≠ 0) (m : ℕ) {k : Dir → ℝ} (hk : hsq k ≠ 0) (z : Pt ℤ)
    (hz : z ∈ centredCube (b ^ m)) : hsq (fineMom b m k z) ≠ 0 := by
  have := indm_of_hsq hb m hk z hz
  rw [Lib.Torus.dz_eq] at this
  exact_mod_cast this

/-- `S_m Y(k) = Σ_z t_{m,z}(k) Y(k_z)`, the symbol (e.conj) of a diagonal `Y`. -/
def Sop (b r m : ℕ) (Y : (Dir → ℝ) → Matrix Dir Dir ℂ) (k : Dir → ℝ) : Matrix Dir Dir ℂ :=
  ∑ z ∈ centredCube (b ^ m), tjz b r m z (realK k) * Y (fineMom b m k z)

theorem Sop_succ {b : ℕ} (hb : Odd b) (r m : ℕ) (Y : (Dir → ℝ) → Matrix Dir Dir ℂ)
    (k : Dir → ℝ) : Sop b r 1 (Sop b r m Y) k = Sop b r (m + 1) Y k := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  unfold Sop
  simp only [Finset.mul_sum, ← Matrix.mul_assoc, Lib.Torus.tjz_mul hb, Lib.Torus.fineMom_alias b m hb0, pow_one]
  rw [Lib.Torus.sum_cc_mul hb (hb.pow (n := m))
    (fun z => tjz b r (m + 1) z (realK k) * Y (fineMom b (m + 1) k z)), ← pow_succ']

theorem Sop_sub (b r m : ℕ) (Y Z : (Dir → ℝ) → Matrix Dir Dir ℂ) (k : Dir → ℝ) :
    Sop b r m Y k - Sop b r m Z k = Sop b r m (fun u => Y u - Z u) k := by
  unfold Sop
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ => (Matrix.mul_sub _ _ _).symm

theorem fineMom_zero (b : ℕ) (k : Dir → ℝ) : fineMom b 0 k 0 = k := by
  funext α; simp [fineMom]

theorem Sop_zero (b r : ℕ) (Y : (Dir → ℝ) → Matrix Dir Dir ℂ) (k : Dir → ℝ) :
    Sop b r 0 Y k = Y k := by
  unfold Sop
  rw [pow_zero, Lib.Torus.centredCube_one, Finset.sum_singleton, Lib.Torus.tjz_zero_zero, fineMom_zero,
    Matrix.one_mul]

/-- `Ĝ_{m+n} - Ĝ_m = S_m(Ĝ_n - |h|⁻²)`. -/
theorem ghat_diff {b : ℕ} (hb : Odd b) (r n : ℕ) : ∀ (m : ℕ) (k : Dir → ℝ),
    Ghat b r (m + n) (realK k) - Ghat b r m (realK k) =
      Sop b r m (fun u => Ghat b r n (realK u) - ((hsq u : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) k
  | 0, k => by rw [Sop_zero, zero_add, Lib.Torus.ghat_zero]
  | m + 1, k => by
    rw [show m + 1 + n = (m + n) + 1 by ring, Lib.Torus.ghat_succ hb, Lib.Torus.ghat_succ hb,
      Lib.Torus.conjSymbol_diag hb r 1 _ (fun u => Lib.Torus.ghat_isDiag b r (m + n) u) k,
      Lib.Torus.conjSymbol_diag hb r 1 _ (fun u => Lib.Torus.ghat_isDiag b r m u) k, add_sub_add_left_eq_sub]
    have e := Sop_sub b r 1 (fun u => Ghat b r (m + n) (realK u)) (fun u => Ghat b r m (realK u)) k
    unfold Sop at e
    rw [e, ← Sop_succ hb]
    unfold Sop
    refine Finset.sum_congr rfl fun z _ => ?_
    have := ghat_diff hb r n m (fineMom b 1 k z)
    unfold Sop at this
    simp only
    rw [this]

/-- **The rate of `Ĝ_m`** at every real `k` with `|h(k)|² ≠ 0`. -/
theorem ghat_rate {b : ℕ} (hb : Odd b) (r m n : ℕ) {CS CK : ℝ} (hCK : 0 ≤ CK)
    (hconj : Symbols.Conj b r m CS)
    (hG : ∀ u : Dir → ℝ, hsq u ≠ 0 →
      mnorm (Ghat b r n (realK u) - ((hsq u : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) ≤ CK)
    {k : Dir → ℝ} (hk : hsq k ≠ 0) :
    mnorm (Ghat b r (m + n) (realK k) - Ghat b r m (realK k)) ≤
      CS * CK * ((b : ℝ)⁻¹) ^ (2 * m) := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  obtain ⟨q, hq⟩ := Lib.Misc.exists_reduce k
  set k' := k - Lib.Misc.shv q
  have hk' : hsq k' ≠ 0 := by
    have e : k' + (fun α => 2 * Real.pi * (q α : ℝ)) = k := by
      funext α; simp [k', Lib.Misc.shv]
    rw [← e, Lib.Taylor.hsq_add_int] at hk
    exact hk
  have hsh : ∀ j, Ghat b r j (realK k) = Ghat b r j (realK k') := fun j => by
    have e : k' + (fun α => 2 * Real.pi * (q α : ℝ)) = k := by
      funext α; simp [k', Lib.Misc.shv]
    rw [← Lib.Torus.ghat_shift hb r j k' q, e]
  rw [hsh, hsh, ghat_diff hb r n m k']
  set Y' : (Dir → ℝ) → Matrix Dir Dir ℂ := fun u => if hsq u = 0 then 0 else
    Ghat b r n (realK u) - ((hsq u : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)
  have hY : Sop b r m (fun u => Ghat b r n (realK u) - ((hsq u : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) k' =
      conjSymbol b r m Y' k' := by
    rw [Lib.Torus.conjSymbol_diag hb r m Y' ?_ k']
    · unfold Sop
      refine Finset.sum_congr rfl fun z hz => ?_
      simp only [Y', if_neg (hsq_fineMom_ne hb0 m hk' z hz)]
    · intro u
      simp only [Y']
      split_ifs
      · exact isDiag_zero
      · exact (Lib.Torus.ghat_isDiag b r n u).sub (isDiag_one.smul _)
  rw [hY]
  have hbd : ∀ u ∈ kbox, mnorm (Y' u) ≤ CK := fun u _ => by
    simp only [Y']
    split_ifs with h
    · simpa [mnorm] using hCK
    · exact hG u h
  have := hconj.2 Y' CK hbd k' hq
  rw [inv_pow, ← pow_mul, mul_comm m 2, ← inv_pow] at this
  calc _ ≤ _ := this
    _ = _ := by ring

end YMFlow.M2.Proofs.KmAll
