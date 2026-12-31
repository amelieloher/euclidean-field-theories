module

public import YMFlow.M3.Proofs.Slow.QAff
public import YMFlow.Lib.Laplace.Laplace08
public import YMFlow.Lib.Misc.Misc28
public import YMFlow.Lib.Taylor.Taylor25
public import YMFlow.Lib.Taylor.Taylor40
public import YMFlow.Lib.Taylor.Taylor31
public import YMFlow.Lib.Taylor.Taylor33

/-!
# l.slow, helper: `𝒦_f` at `t = 0`

`𝒦⁰ = c⁰ - DD*` (`c⁰` the order zero of the series `Φ = 𝒦 + 𝒟𝒟*` of Lib.Laplace): `c⁰` is a translate, row by row, of its rows at
the links `(0,i)`, dominated by `dom` (`RB`); the moments of order zero and one of `c⁰` vanish (`mom_real`, from the flow) and
`𝒟*` maps the affine fields to constants, so `𝒦⁰` kills the affine fields (B:463).
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Elementwise

namespace YMFlow.M3.Proofs.Slow

open YMFlow

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem norm_midpt_sub_end (e : Link ℤ) (x : Pt ℤ) (hx : e ∈ YMFlow.Lib.Misc.sL x) : ‖midpt e - ptR x‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a => ?_
  rcases YMFlow.Lib.Misc.mem_Sx_iff.1 hx with rfl | rfl
  · simp only [midpt, ptR, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> norm_num
  · simp only [midpt, ptR, Link.tgt, unit, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      Int.cast_add]
    split_ifs <;> norm_num

theorem DD_range (e e' : Link ℤ) (h : (2 : ℝ) < ‖midpt e - midpt e'‖) : Lib.Resolvent.DD (N := N) e e' = 0 := by
  have : YMFlow.Lib.Laplace.DDs e e' = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    by_contra hne
    have h1 : e' ∈ YMFlow.Lib.Misc.sL x := by
      by_contra h'; exact hne (by rw [YMFlow.Lib.Taylor.sg_eq_zero h', mul_zero])
    have h2 : e ∈ YMFlow.Lib.Misc.sL x := by
      by_contra h'; exact hne (by rw [YMFlow.Lib.Taylor.sg_eq_zero h', zero_mul])
    have := norm_sub_le_norm_sub_add_norm_sub (midpt e) (ptR x) (midpt e')
    rw [norm_sub_rev (ptR x)] at this
    linarith [norm_midpt_sub_end e x h2, norm_midpt_sub_end e' x h1]
  simp [Lib.Resolvent.DD, this]

theorem norm_DD_le (e e' : Link ℤ) : ‖Lib.Resolvent.DD (N := N) e e'‖ ≤ 2 * ‖(1 : LieEnd N)‖ := by
  rw [Lib.Resolvent.DD, norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun x _ => (show |YMFlow.Lib.Taylor.sg e x * YMFlow.Lib.Taylor.sg e' x| ≤ 1 by
    rw [abs_mul]; exact mul_le_one₀ (YMFlow.Lib.Laplace.abs_sg_le _ _) (abs_nonneg _)
      (YMFlow.Lib.Laplace.abs_sg_le _ _))).trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast Finset.card_le_two

theorem DD_RB : Lib.Resolvent.RB midpt midpt (Lib.Resolvent.DD (N := N)) :=
  RB_of_range (by simpa using count_link (r := 1) one_pos) (fun e e' => norm_DD_le e e')
    fun e e' h => DD_range e e' h

theorem abs_binv_le {ε : ℝ} (K : Construction N ε) : |(K.b : ℝ)⁻¹| ≤ 1 := by
  have : (1 : ℝ) ≤ K.b := by exact_mod_cast (by have := K.three_le_b; omega : 1 ≤ K.b)
  rw [abs_inv, abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ this

theorem Kf_RB {ε : ℝ} (K : Construction N ε) (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ = 1) :
    Lib.Resolvent.RB (fineLinkSites K.b).pos (fineLinkSites K.b).pos (Kker W (fineX K.b X) 0) := by
  rw [Lib.Resolvent.Kker_zero_eq W (Lib.Ward.norm_fineX_le K _ hX)]
  exact (RB.sub (Lib.Resolvent.RB_scale (Lib.Resolvent.Cf_RB W (Lib.Ward.norm_fineX_le K _ hX)) (abs_binv_le K))) (Lib.Resolvent.RB_scale DD_RB (abs_binv_le K))

/-- **`𝒦_f` kills the fine affine fields at `t = 0`.** -/
theorem app_Kf_affine {ε : ℝ} {K : Construction N ε} {q : ℕ} (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ = 1)
    (c : Dir → Lie N) (d : Dir → Dir → Lie N) :
    Lib.Resolvent.app (Kker (Fd.Winf 0).toLocalTerms (fineX K.b X) 0)
      (affineField (fineLinkSites K.b).pos (fun _ => (K.b : ℝ)⁻¹) Prod.snd c d) = 0 := by
  have hX' := Lib.Ward.norm_fineX_le K _ hX
  rw [Lib.Resolvent.Kker_zero_eq _ hX']
  have h := app_sub_ker (Lib.Resolvent.RB_scale (Lib.Resolvent.Cf_RB (Fd.Winf 0).toLocalTerms hX') (abs_binv_le K))
    (Lib.Resolvent.RB_scale DD_RB (abs_binv_le K)) (Lib.Resolvent.lin_affineField _ (K.b : ℝ)⁻¹ Prod.snd c d)
  refine (h.trans ?_)
  rw [Lib.Resolvent.app_Cf_affine Fd hX' (abs_binv_le K), Lib.Resolvent.app_DD_affine, sub_zero]

end YMFlow.M3.Proofs.Slow
