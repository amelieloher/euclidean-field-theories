module

public import YMFlow.M3.Proofs.Kernels.ExtC

/-!
# l.kernels, helper: orthogonality on the box and the face condition `∫_B e^{ik·z} dk = (2π)⁴ δ_{z,0}` for `z ∈ ℤ⁴`, hence the extension of a constant symbol is `(2π)⁴cδ` plus a
polynomial at the integer points. Quasi-periodicity in `k_b` gives the face condition of (E3).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Complex

namespace YMFlow.M3.Proofs.Kernels

lemma Box_eq_pi : Box = Set.univ.pi fun _ : Dir => Icc (-π) π := by
  rw [Box, closedBall_pi _ Real.pi_pos.le]
  congr 1
  funext b
  rw [Real.closedBall_eq_Icc]
  simp

lemma integral_exp_Icc (m : ℤ) :
    ∫ x in Icc (-π) π, Complex.exp (I * (x * m : ℝ)) = if m = 0 then (2 * π : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  split_ifs with hm
  · subst hm
    simp only [Int.cast_zero, mul_zero, ofReal_zero, Complex.exp_zero, intervalIntegral.integral_const,
      sub_neg_eq_add, real_smul, mul_one]
    push_cast
    ring
  · have hc : I * (m : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hm)
    have e : (fun x : ℝ => Complex.exp (I * (x * m : ℝ))) = fun x : ℝ => Complex.exp (I * m * x) := by
      funext x
      push_cast
      ring_nf
    rw [e, integral_exp_mul_complex hc]
    have h1 : Complex.exp (I * m * π) = Complex.exp (I * m * (-π : ℝ)) * Complex.exp (m * (2 * π * I)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h1, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

/-- ** Orthogonality**: `∫_B e^{ik·z} = (2π)⁴ δ_{z,0}` on `ℤ⁴`. -/
theorem integral_exp_box (z : Dir → ℤ) :
    ∫ k in Box, Complex.exp (I * (M3.Extension.kdot k (fun a => (z a : ℝ)) : ℂ)) =
      if z = 0 then ((2 * π) ^ 4 : ℂ) else 0 := by
  have e : (fun k : Dir → ℝ => Complex.exp (I * (M3.Extension.kdot k (fun a => (z a : ℝ)) : ℂ))) =
      fun k => ∏ a : Dir, Complex.exp (I * (k a * z a : ℝ)) := by
    funext k
    rw [← Complex.exp_sum, M3.Extension.kdot]
    push_cast
    rw [Finset.mul_sum]
  rw [e, Box_eq_pi, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (f := fun (a : Dir) (x : ℝ) => Complex.exp (I * (x * z a : ℝ)))]
  simp only [integral_exp_Icc]
  split_ifs with hz
  · subst hz
    simp only [Pi.zero_apply, if_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · obtain ⟨a, ha⟩ : ∃ a, z a ≠ 0 := by
      by_contra h
      exact hz (funext fun a => by_contra fun h' => h ⟨a, h'⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ a) (if_neg ha)

lemma integrableOn_chiT_texp {χ : ℝ → ℝ} (hχ : Continuous χ) (n : ℕ) (d : Dir → ℝ) :
    IntegrableOn (fun k => (chiT χ k : ℂ) * Lib.Taylor.texp n (I * (M3.Extension.kdot k d : ℂ))) Box := by
  refine ContinuousOn.integrableOn_compact (isCompact_closedBall 0 π) (Continuous.continuousOn ?_)
  simp only [chiT, Lib.Taylor.texp, M3.Extension.kdot, esq]
  fun_prop

/-- The extension of a constant symbol at the integer points: `(2π)⁴cδ_{z,0}` plus a polynomial. -/
theorem ext_const {χ : ℝ → ℝ} (hχ : IsCutoff χ) (n : ℕ) (c : ℂ) :
    ∃ h : (Dir → ℝ) → ℂ, IsPolyD n h ∧ ∀ z : Dir → ℤ,
      ext χ n (fun _ => c) (fun a => (z a : ℝ)) = (if z = 0 then c * (2 * π) ^ 4 else 0) + h (fun a => (z a : ℝ)) := by
  have hc : Continuous χ := hχ.1.continuous
  refine ⟨fun d => -c * ∫ k in Box, (chiT χ k : ℂ) * Lib.Taylor.texp n (I * (M3.Extension.kdot k d : ℂ)),
    (isPolyD_integral (fun k => (isPolyD_texp k n).const_mul _) (integrableOn_chiT_texp hc n)).const_mul _,
    fun z => ?_⟩
  have h1 : IntegrableOn (fun k => Complex.exp (I * (M3.Extension.kdot k (fun a => (z a : ℝ)) : ℂ))) Box := by
    refine ContinuousOn.integrableOn_compact (isCompact_closedBall 0 π) (Continuous.continuousOn ?_)
    simp only [M3.Extension.kdot]
    fun_prop
  have e : (fun k => c * bk χ n k (fun a => (z a : ℝ))) = fun k =>
      c * Complex.exp (I * (M3.Extension.kdot k (fun a => (z a : ℝ)) : ℂ)) -
        c * ((chiT χ k : ℂ) * Lib.Taylor.texp n (I * (M3.Extension.kdot k (fun a => (z a : ℝ)) : ℂ))) := by
    funext k
    rw [bk_eq, chiT]
    ring
  rw [ext, e, integral_sub (h1.const_mul c) ((integrableOn_chiT_texp hc n _).const_mul c), integral_const_mul,
    integral_const_mul, integral_exp_box]
  split_ifs <;> ring

/-- Quasi-periodicity in `k_b` at the faces gives the face condition. -/
lemma face_of_shift {σ : (Dir → ℝ) → ℂ} {b : Dir} {d : Dir → ℝ}
    (h : ∀ k, σ (k + Pi.single b (2 * π)) = Complex.exp (-(2 * π * I * (d b : ℂ))) * σ k) : Face σ b d := by
  intro y
  have e : lineB b y π = lineB b y (-π) + Pi.single b (2 * π) := by
    funext c
    rcases eq_or_ne c b with rfl | hc
    · simp [lineB_apply_same]
      ring
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hc
      simp [lineB_apply_succAbove, hc]
  rw [e, h, mul_comm, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

end YMFlow.M3.Proofs.Kernels
