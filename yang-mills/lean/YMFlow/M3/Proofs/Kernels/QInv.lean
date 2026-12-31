module

public import YMFlow.M3.Proofs.Kernels.QCoer

/-!
# l.kernels, helper: the inverse of `q̂₀`

`Re x*q̂₀(k)x ≥ c|h(k)|²|x|²` on all of `ℝ⁴` (blocks of the helper QCoer), `|h|² > 0` on `Om`, `|h|² ≥ |k|²/4` for
`|k| ≤ 1`; so `q̂₀` is invertible on `Om` and `q̂₀⁻¹ ∈ S^{-2}`.
-/

@[expose] public section

noncomputable section

open Set Complex

open scoped ComplexOrder ContDiff

namespace YMFlow.M3.Proofs.Kernels

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

/-- `e^{-ik_i/2}`. -/
def phv (k : Dir → ℝ) (i : Dir) : ℂ := Complex.exp (-(I * ((k i / 2 : ℝ) : ℂ)))

lemma star_phv (k : Dir → ℝ) (i : Dir) : star (phv k i) = Complex.exp (I * ((k i / 2 : ℝ) : ℂ)) := by
  rw [phv, Complex.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

lemma phs_eq (k : Dir → ℝ) (i i' : Dir) : Lib.Laplace.phs k i i' = phv k i * star (phv k i') := by
  rw [star_phv, phv, Lib.Laplace.phs, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_phv (k : Dir → ℝ) (i : Dir) : ‖phv k i‖ = 1 := by
  rw [phv, Complex.norm_exp]
  simp

lemma quad_qh0 (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ ≤ 1) (k : Dir → ℝ) (x : Lib.Misc.Ix N → ℂ) :
    star x ⬝ᵥ Matrix.mulVec (qh (Fd.Winf 0).toLocalTerms X 0 k) x =
      ∑ α, star (fun i => star (phv k i) * x (i, α)) ⬝ᵥ Matrix.mulVec
        (kap (Fd.Winf 0).toLocalTerms α k + Matrix.vecMulVec (hvec k) (star (hvec k)))
        (fun i => star (phv k i) * x (i, α)) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.sum_eq_single α (fun β _ hβ => by rw [qh0_off Fd hX i i' (Ne.symm hβ)]; ring) (by simp),
    qh0_diag _ hX, phs_eq]
  simp only [Pi.star_apply, star_mul', star_star, Matrix.add_apply, Matrix.vecMulVec_apply]
  ring

lemma hsq_pos {k : Dir → ℝ} (hk : k ∈ Om) : 0 < hsq k := by
  rw [Lib.Misc.hsq_eq_Symbols]
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra h
    exact hk.1 (funext fun i => by_contra fun h' => h ⟨i, h'⟩)
  refine Finset.sum_pos' (fun i _ => by linarith [Real.cos_le_one (k i)]) ⟨i, Finset.mem_univ _, ?_⟩
  have hb : |k i| < 2 * Real.pi := by
    have := (norm_le_pi_norm k i).trans hk.2.le
    rw [Real.norm_eq_abs] at this
    linarith [Real.pi_gt_three]
  have hne : Real.cos (k i) ≠ 1 := fun h =>
    hi ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [neg_abs_le (k i)]) (by linarith [le_abs_self (k i)])).1 h)
  have := Real.cos_le_one (k i)
  have : Real.cos (k i) < 1 := lt_of_le_of_ne this hne
  linarith

lemma hsq_ge {k : Dir → ℝ} (hk1 : ‖k‖ ≤ 1) : ‖k‖ ^ 2 / 4 ≤ hsq k := by
  rw [Lib.Misc.hsq_eq_Symbols]
  have hpi : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  have h1 : ∀ i, k i ^ 2 / 4 ≤ 2 - 2 * Real.cos (k i) := fun i => by
    have hi : |k i| ≤ Real.pi := by
      have := (norm_le_pi_norm k i).trans hk1
      rw [Real.norm_eq_abs] at this
      linarith [Real.pi_gt_three]
    have := Real.cos_le_one_sub_mul_cos_sq hi
    have h2 : k i ^ 2 / 4 ≤ 4 / Real.pi ^ 2 * k i ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (k i)]
    have h3 : 4 / Real.pi ^ 2 * k i ^ 2 = 2 * (2 / Real.pi ^ 2 * k i ^ 2) := by ring
    linarith
  have h2 : ‖k‖ ^ 2 ≤ esq k := by
    have := Lib.Poly.norm_le_enorm4 k
    have h0 : 0 ≤ esq k := Finset.sum_nonneg fun i _ => sq_nonneg _
    calc ‖k‖ ^ 2 ≤ enorm4 k ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
      _ = esq k := Real.sq_sqrt h0
  calc ‖k‖ ^ 2 / 4 ≤ esq k / 4 := by linarith
    _ = ∑ i, k i ^ 2 / 4 := by rw [esq, Finset.sum_div]
    _ ≤ _ := Finset.sum_le_sum fun i _ => h1 i

/-- **Coercivity of `q̂₀`**. -/
theorem coercive_qh0 (hK : M2.KmAll.Stmt N ε K) (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ ≤ 1) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ (k : Dir → ℝ) (x : Lib.Misc.Ix N → ℂ),
      c0 * hsq k * ∑ p, ‖x p‖ ^ 2 ≤ (star x ⬝ᵥ Matrix.mulVec (qh (Fd.Winf 0).toLocalTerms X 0 k) x).re := by
  obtain ⟨c0, hc0, hc1, hge⟩ := kap_ge hK Fd
  refine ⟨c0, hc0, fun k x => ?_⟩
  rw [quad_qh0 Fd hX, Complex.re_sum, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  refine le_trans (le_of_eq ?_) (block_ge hc1 k _ (hge α k _))
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_mul, norm_star, norm_phv, one_mul]

section Inv

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

end Inv

end YMFlow.M3.Proofs.Kernels
