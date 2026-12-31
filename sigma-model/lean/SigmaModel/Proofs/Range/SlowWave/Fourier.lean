module

public import SigmaModel.Proofs.Bg.Kernels.Fourier.TorusFourier
public import SigmaModel.Proofs.Mob.UpperProfile.WaveAlgebra
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Orthogonality of distinct momenta and the convex combination (L154, P2:L141)

Let `v x`, `x ∈ (ℤ/R)²`, be vectors of a Hilbert space whose pairings `⟨v x, T v y⟩` depend on `y - x` only.
Then the Fourier modes of different momenta are orthogonal for `T`. So the pairing of a linear combination of the
`v x` is a combination of the pairings of the modes with nonnegative weights.
-/

public section

open scoped InnerProductSpace
open SigmaModel.MobUpperProfile

namespace SigmaModel.SlowWave

variable {R : ℕ} [NeZero R]

private theorem wavePhase_eq (k x : Site R R) : wavePhase k x = Bg.rectWave k x :=
  AddChar.map_add_eq_mul _ _ _

/-- Orthogonality of the waves in the site. -/
theorem wavePhase_orthogonal {k l : Site R R} (h : k ≠ l) :
    (∑ x, star (wavePhase k x) * wavePhase l x) = 0 := by
  classical
  simp only [wavePhase_eq]
  have hh := (Bg.TorusFourier.proof R R).2.1 k l
  rw [ite_eq_right h] at hh
  exact hh

/-- Orthogonality of the waves in the momentum. -/
theorem wavePhase_dual (x y : Site R R) : by classical exact
    (∑ k, star (wavePhase k y) * wavePhase k x) = if y = x then ((R * R : ℕ) : ℂ) else 0 := by
  classical
  have hs (k z : Site R R) : wavePhase k z = Bg.rectWave z k := by
    rw [wavePhase_eq]
    simp only [Bg.rectWave, mul_comm]
  simp only [hs]
  convert (Bg.TorusFourier.proof R R).2.1 y x

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The Fourier mode `∑_x e^{ip·x} v_x`. -/
@[expose] noncomputable def mode (v : Site R R → H) (k : Site R R) : H := ∑ x, wavePhase k x • v x

/-- Fourier inversion. -/
theorem mode_inversion (v : Site R R → H) (x : Site R R) :
    ((R * R : ℕ) : ℂ) • v x = ∑ k, star (wavePhase k x) • mode v k := by
  classical
  simp only [mode, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, wavePhase_dual]
  simp

theorem mode_translate (v : Site R R → H) (k z : Site R R) :
    mode v k = wavePhase k z • ∑ x, wavePhase k x • v (z + x) := by
  rw [mode, ← Equiv.sum_comp (Equiv.addLeft z), Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Equiv.coe_addLeft, wavePhase_add, smul_smul]

/-- Translation invariance makes distinct momenta orthogonal, also with the operator `T` in the pairing. -/
theorem mode_orthogonal (v : Site R R → H) (T : H →L[ℂ] H)
    (hT : ∀ z x y, ⟪v (z + x), T (v (z + y))⟫_ℂ = ⟪v x, T (v y)⟫_ℂ) {k l : Site R R}
    (h : k ≠ l) : ⟪mode v k, T (mode v l)⟫_ℂ = 0 := by
  have hz (z : Site R R) : ⟪mode v k, T (mode v l)⟫_ℂ =
      (star (wavePhase k z) * wavePhase l z) * ⟪mode v k, T (mode v l)⟫_ℂ := by
    conv_lhs => rw [mode_translate v k z, mode_translate v l z]
    rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc]
    congr 1
    simp only [mode, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hT]
  have hs : ((R * R : ℕ) : ℂ) * ⟪mode v k, T (mode v l)⟫_ℂ = 0 := by
    calc
      _ = ∑ _z : Site R R, ⟪mode v k, T (mode v l)⟫_ℂ := by
        simp [Finset.sum_const, Fintype.card_prod, ZMod.card]
      _ = (∑ z, star (wavePhase k z) * wavePhase l z) * ⟪mode v k, T (mode v l)⟫_ℂ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun z _ => hz z
      _ = 0 := by rw [wavePhase_orthogonal h, zero_mul]
  have hR : ((R * R : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (mul_ne_zero (NeZero.ne R) (NeZero.ne R))
  exact (mul_eq_zero.mp hs).resolve_left hR

/-- The pairing of a combination of the `v x` is a combination of those of the modes. The weights are
nonnegative and do not depend on `T`. -/
theorem pairing_modes (v : Site R R → H) (w : Site R R → ℂ) (T : H →L[ℂ] H)
    (hT : ∀ z x y, ⟪v (z + x), T (v (z + y))⟫_ℂ = ⟪v x, T (v y)⟫_ℂ) :
    ((R * R : ℕ) : ℝ) ^ 2 * (⟪∑ x, w x • v x, T (∑ x, w x • v x)⟫_ℂ).re =
      ∑ k, ‖∑ x, w x * star (wavePhase k x)‖ ^ 2 * (⟪mode v k, T (mode v k)⟫_ℂ).re := by
  let b (k : Site R R) : ℂ := ∑ x, w x * star (wavePhase k x)
  let S := ∑ x, w x • v x
  have hS : ((R * R : ℕ) : ℂ) • S = ∑ k, b k • mode v k := by
    calc
      _ = ∑ x, w x • ((R * R : ℕ) : ℂ) • v x := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun x _ => smul_comm _ _ _
      _ = ∑ x, ∑ k, (w x * star (wavePhase k x)) • mode v k := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mode_inversion, Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ => smul_smul _ _ _
      _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => (Finset.sum_smul).symm
  have hd : ⟪((R * R : ℕ) : ℂ) • S, T (((R * R : ℕ) : ℂ) • S)⟫_ℂ =
      ∑ k, ((‖b k‖ ^ 2 : ℝ) : ℂ) * ⟪mode v k, T (mode v k)⟫_ℂ := by
    rw [hS]
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · rw [← mul_assoc, Complex.mul_conj']
      push_cast
      rfl
    · intro l _ hl
      rw [mode_orthogonal v T hT hl, mul_zero]
    · simp
  have hr := congrArg Complex.re hd
  rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc] at hr
  simp only [Complex.re_sum, Complex.re_ofReal_mul] at hr
  rw [← hr, Complex.conj_natCast, ← Nat.cast_mul, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  push_cast
  ring

/-- If a combination with nonnegative weights keeps the fraction `c`, so does one of its terms. -/
theorem exists_term {ι : Type*} [Fintype ι] {w A B : ι → ℝ} {c : ℝ} (hw : ∀ k, 0 ≤ w k)
    (hB : ∀ k, 0 ≤ B k) (hAB : ∀ k, A k ≤ B k) (hpos : 0 < ∑ k, w k * B k)
    (h : c * ∑ k, w k * B k ≤ ∑ k, w k * A k) : ∃ k, 0 < B k ∧ c * B k ≤ A k := by
  by_contra hc
  push Not at hc
  refine absurd h (not_le.mpr ?_)
  rw [Finset.mul_sum]
  obtain ⟨k, _, hk⟩ := Finset.exists_lt_of_sum_lt (f := fun _ : ι => (0 : ℝ)) (g := fun k => w k * B k)
    (s := Finset.univ) (by simpa using hpos)
  have hwk : 0 < w k := lt_of_le_of_ne (hw k) fun h0 => by simp [← h0] at hk
  have hBk : 0 < B k := lt_of_le_of_ne (hB k) fun h0 => by simp [← h0] at hk
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩
  · rcases (hB j).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (hw j) (h0 ▸ hAB j)
    · nlinarith [mul_le_mul_of_nonneg_left (hc j h0).le (hw j)]
  · nlinarith [mul_lt_mul_of_pos_left (hc k hBk) hwk]

end SigmaModel.SlowWave
