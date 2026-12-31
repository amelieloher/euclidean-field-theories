module

public import SigmaModel.Statements.Bg.Kernels.TorusFourier

/-!
# Rectangular torus Fourier formulas and quotient characters

Proves `TorusFourier`, `QuotientFourierMultiplier` and `QuotientMomentum`.
See L804–L813, L2578–L2584 and L3134–L3150.
-/

public section

open scoped BigOperators Matrix

namespace SigmaModel.Bg

theorem QuotientFourierMultiplier.proof : QuotientFourierMultiplier.Stmt := by
  intro Z G _ _ _ q K χ hK
  classical
  have hs (x : G) : Summable (fun z => K z * χ (q z + x)) := by
    apply Summable.of_norm
    simpa only [norm_mul, AddChar.norm_apply, mul_one] using hK
  refine ⟨fun x y => hK.of_norm.subtype _, ?_, fun x => ?_⟩
  · simpa only [add_zero] using hs 0
  have hfib := ((hs x).hasSum.tsum_fiberwise (fun z => q z + x)).tsum_eq
  rw [tsum_fintype] at hfib
  calc
    _ = ∑ y : G, ∑' z : {z : Z // q z = y - x}, K z * χ (q z + x) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [← tsum_mul_right]
      apply tsum_congr
      intro z
      rw [z.property, sub_add_cancel]
    _ = ∑ y : G, ∑' z : ((fun z => q z + x) ⁻¹' {y} : Set Z),
        K z * χ (q z + x) := by
      apply Finset.sum_congr rfl
      intro y _
      let e : {z : Z // q z = y - x} ≃ ↑((fun z => q z + x) ⁻¹' {y} : Set Z) :=
        Equiv.subtypeEquivRight (fun z => by
          change q z = y - x ↔ q z + x = y
          exact ⟨fun h => by rw [h, sub_add_cancel], eq_sub_of_add_eq⟩)
      exact e.tsum_eq (fun z => K z * χ (q z + x))
    _ = ∑' z, K z * χ (q z + x) := hfib
    _ = _ := by simp_rw [AddChar.map_add_eq_mul, ← mul_assoc, tsum_mul_right]

theorem QuotientMomentum.proof : QuotientMomentum.Stmt := by
  intro G _ _ q χ
  have key : ∀ μ : Fin 2, χ (q (Pi.single μ 1)) =
      Complex.exp (Complex.I * ((χ (q (Pi.single μ 1))).arg : ℂ)) := fun μ => by
    have hn : ‖χ (q (Pi.single μ 1))‖ = 1 := AddChar.norm_apply _ _
    have := Complex.norm_mul_exp_arg_mul_I (χ (q (Pi.single μ 1)))
    rw [hn, Complex.ofReal_one, one_mul, mul_comm] at this
    exact this.symm
  refine ⟨fun μ => (χ (q (Pi.single μ 1))).arg,
    fun μ => ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩, fun z => ?_⟩
  have hz : z = z 0 • Pi.single (0 : Fin 2) (1 : ℤ) + z 1 • Pi.single (1 : Fin 2) (1 : ℤ) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hz]
  rw [map_add, map_zsmul, map_zsmul, AddChar.map_add_eq_mul, AddChar.map_zsmul_eq_zpow,
    AddChar.map_zsmul_eq_zpow, key 0, key 1, ← Complex.exp_int_mul, ← Complex.exp_int_mul,
    ← Complex.exp_add, latticeWave, Fin.sum_univ_two]
  congr 1
  ring

namespace TorusFourier

/-- Summing squared Fourier amplitudes from the orthogonality of the input waves. -/
theorem sum_norm_sq_of_orthogonal {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (v : ι → κ → ℂ) (c : ℝ)
    (h : ∀ i j, (∑ k, v i k * star (v j k)) = if i = j then (c : ℂ) else 0)
    (u : ι → ℂ) :
    (∑ k, ‖∑ i, u i * v i k‖ ^ 2) = c * ∑ i, ‖u i‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have he (i j : ι) (k : κ) :
      (u i * v i k) * (star (u j) * star (v j k)) =
        (u i * star (u j)) * (v i k * star (v j k)) := by ring
  simp only [← Complex.mul_conj', starRingEnd_apply]
  calc
    _ = ∑ k, ∑ i, ∑ j, (u i * star (u j)) * (v i k * star (v j k)) := by
      simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [← he, mul_comm (star (v j k))]
    _ = ∑ i, ∑ j, ∑ k, (u i * star (u j)) * (v i k * star (v j k)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
      simp only [← Finset.mul_sum, h, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end TorusFourier

private theorem centeredChar {m : ℕ} [NeZero m] (k : ZMod m) (x : ℤ) :
    ZMod.stdAddChar (k * (x : ZMod m)) =
      Complex.exp (Complex.I * (((2 * Real.pi * (k.valMinAbs : ℝ) / m : ℝ) : ℂ) *
        (x : ℂ))) := by
  have hcast : ((↑(k.valMinAbs * x) : ZMod m)) = k * (x : ZMod m) := by
    simp
  rw [← hcast, ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

private theorem rectWave_centered {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (k : RectTorus m₁ m₂) (x : Lattice) :
    rectWave k ((x 0 : ZMod m₁), (x 1 : ZMod m₂)) =
      latticeWave (fun μ => (torusMomentum k μ : ℂ)) x := by
  rw [rectWave, centeredChar, centeredChar, ← Complex.exp_add, latticeWave, Fin.sum_univ_two]
  simp only [torusMomentum, Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  ring

private theorem char_star {m : ℕ} [NeZero m] (x : ZMod m) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have hn : ‖ZMod.stdAddChar x‖ = 1 := AddChar.norm_apply _ _
  have h := Complex.mul_conj' (ZMod.stdAddChar x)
  rw [hn] at h
  rw [AddChar.map_neg_eq_inv]
  exact (eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using h))

private theorem rectWave_symm {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (k x : RectTorus m₁ m₂) : rectWave k x = rectWave x k := by
  simp only [rectWave, mul_comm k.1 x.1, mul_comm k.2 x.2]

private theorem rectWave_orthogonal {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (k l : RectTorus m₁ m₂) : by classical exact
    (∑ x, star (rectWave k x) * rectWave l x) = if k = l then ((m₁ * m₂ : ℕ) : ℂ) else 0 := by
  classical
  have hsum {m : ℕ} [NeZero m] (a : ZMod m) :
      (∑ x, ZMod.stdAddChar (a * x)) = if a = 0 then (m : ℂ) else 0 := by
    by_cases ha : a = 0
    · simp [ha, ZMod.card]
    · rw [ite_eq_right ha]
      exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m ha)
  have hterm (x : RectTorus m₁ m₂) :
      star (rectWave k x) * rectWave l x = rectWave (l - k) x := by
    change star (ZMod.stdAddChar (k.1 * x.1) * ZMod.stdAddChar (k.2 * x.2)) *
      (ZMod.stdAddChar (l.1 * x.1) * ZMod.stdAddChar (l.2 * x.2)) =
        ZMod.stdAddChar ((l.1 - k.1) * x.1) * ZMod.stdAddChar ((l.2 - k.2) * x.2)
    simp only [star_mul, char_star, sub_eq_add_neg, add_mul, neg_mul,
      AddChar.map_add_eq_mul]
    ac_rfl
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  change (∑ x : ZMod m₁, ∑ y : ZMod m₂,
    ZMod.stdAddChar ((l.1 - k.1) * x) * ZMod.stdAddChar ((l.2 - k.2) * y)) = _
  simp_rw [← Finset.mul_sum, hsum]
  rw [← Finset.sum_mul, hsum]
  by_cases h₁ : l.1 = k.1 <;> by_cases h₂ : l.2 = k.2 <;>
    simp [sub_eq_zero, Prod.ext_iff, eq_comm (a := k.1), eq_comm (a := k.2), h₁, h₂]

theorem TorusFourier.proof : TorusFourier.Stmt := by
  classical
  intro m₁ m₂ _ _
  dsimp only
  refine ⟨rectWave_centered, rectWave_orthogonal, fun f => ⟨?_, ?_⟩⟩
  · intro x
    have h (y : RectTorus m₁ m₂) :
        (∑ k, star (rectWave k y) * rectWave k x) =
          if y = x then ((m₁ * m₂ : ℕ) : ℂ) else 0 := by
      simp_rw [rectWave_symm _ y, rectWave_symm _ x]
      exact rectWave_orthogonal y x
    have hN : ((m₁ * m₂ : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_ne_zero (NeZero.ne m₁) (NeZero.ne m₂))
    have he (k y : RectTorus m₁ m₂) :
        star (rectWave k y) * f y * rectWave k x =
          f y * (star (rectWave k y) * rectWave k x) := by ring
    simp_rw [Finset.sum_mul, he]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, h, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [mul_comm (f x), ← mul_assoc, inv_mul_cancel₀ hN, one_mul]
  · simp_rw [mul_comm (star (rectWave _ _))]
    apply TorusFourier.sum_norm_sq_of_orthogonal
      (fun y k : RectTorus m₁ m₂ => star (rectWave k y))
      ((m₁ * m₂ : ℕ) : ℝ) ?_ f
    intro y x
    simp only [star_star, Complex.ofReal_natCast]
    simp_rw [rectWave_symm _ y, rectWave_symm _ x]
    exact rectWave_orthogonal y x

end SigmaModel.Bg
