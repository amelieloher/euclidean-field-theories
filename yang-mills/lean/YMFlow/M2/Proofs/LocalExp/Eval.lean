module

public import YMFlow.Lib.Poly.PJ4
public import YMFlow.Lib.Poly.Poly01

/-!
# p.local: values of the polynomials on `ℤ⁴`

* `abs_zeval_le`: `|R(A)| ≤ C(1+M)^D` for `R` of degree at most `D` with `‖R‖°_ν ≤ C` and `|A| ≤ M`.
* `eval_lin`: the value of `Σ_j c_j R_j`; `eval_split`: `R(A) = R(0) + (R - R(0))(A)`.
-/

public section

namespace YMFlow.M2.Proofs.LocalExp

open YMFlow M2 YMFlow.Lib.Poly

variable {N : ℕ}

/-- `|R(A)| ≤ C(1+M)^D`. -/
theorem abs_zeval_le {R : ZPoly N} {D : ℕ} (hD : R.DegLE D) (hS : R.IsSymm) {ν C : ℝ} (hν : 0 ≤ ν)
    (hC : 0 ≤ C) (hn : ZPoly.wnorm ν R ≤ ENNReal.ofReal C) {A : Field ℤ (Lie N)}
    (hA : {e | A e ≠ 0}.Finite) {M : ℝ} (hM : ∀ e, ‖A e‖ ≤ M) : |R.eval A| ≤ C * (1 + M) ^ D := by
  have h0 : (YMFlow.Lib.Taylor.toPoly R hD hS).wnorm 0 ≤ ENNReal.ofReal C :=
    (YMFlow.Lib.Taylor.wnorm_toPoly R hD hS 0).trans ((wnorm_mono hν R).trans hn)
  have hne : (YMFlow.Lib.Taylor.toPoly R hD hS).wnorm 0 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h0
  have h1 := eval_toZ (YMFlow.Lib.Taylor.toPoly R hD hS) le_rfl hne hA
  rw [toZ_toPoly] at h1
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ((0 : Pt ℤ), 0))
  rw [h1]
  refine (YMFlow.Lib.Poly.abs_eval_le hne hM).trans ?_
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h0
  rw [ENNReal.toReal_ofReal hC] at h2
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

theorem eval_zero_poly (A : Field ℤ (Lie N)) : (0 : ZPoly N).eval A = 0 := by
  simp [ZPoly.eval]

/-- The value of a linear combination at a field of finite support. -/
theorem eval_lin {ι : Type} (s : Finset ι) (c : ι → ℝ) (f : ι → ZPoly N) {D : ℕ}
    (h : ∀ i ∈ s, (f i).DegLE D) {A : Field ℤ (Lie N)} (hA : {e | A e ≠ 0}.Finite) :
    (∑ i ∈ s, c i • f i).eval A = ∑ i ∈ s, c i * (f i).eval A := by
  classical
  have hdeg : ∀ t ⊆ s, (∑ i ∈ t, c i • f i).DegLE D := fun t ht d hd => by
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i hi => by rw [Pi.smul_apply, h i (ht hi) d hd, smul_zero]
  have key : ∀ t ⊆ s, (∑ i ∈ t, c i • f i).eval A = ∑ i ∈ t, c i * (f i).eval A := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simpa using eval_zero_poly A
    | insert a t ha ih =>
      intro ht
      have hta : t ⊆ s := (Finset.subset_insert a t).trans ht
      rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_add_fin _ _ hA (D := D) ?_ (hdeg t hta),
        eval_smul_LocalCoeff, ih hta]
      intro d hd
      rw [Pi.smul_apply, h a (ht (Finset.mem_insert_self a t)) d hd, smul_zero]
  exact key s subset_rfl

theorem nonConst_degLE {R : ZPoly N} {D : ℕ} (hD : R.DegLE D) : (nonConst R).DegLE D := fun d hd => by
  unfold nonConst; split_ifs with h
  · rfl
  · exact hD d hd

theorem nonConst_symm {R : ZPoly N} (hS : R.IsSymm) : (nonConst R).IsSymm := fun d s σ => by
  unfold nonConst; split_ifs with h
  · rfl
  · exact hS d s σ

/-- A polynomial whose forms of positive degree vanish has the value `R(0)`. -/
theorem eval_of_deg0 {R : ZPoly N} (hD : R.DegLE 0) (A : Field ℤ (Lie N)) : R.eval A = constTerm R := by
  unfold ZPoly.eval constTerm
  rw [tsum_eq_single 0 fun d hd => by rw [hD d (Nat.pos_of_ne_zero hd)]; simp]
  rw [tsum_eq_single (Fin.elim0 : Fin 0 → Link ℤ × LieIdx N) fun s hs =>
    absurd (funext fun i => i.elim0) hs]
  simp

/-- `R(A) = R(0) + (R - R(0))(A)`. -/
theorem eval_split {R : ZPoly N} {D : ℕ} (hD : R.DegLE D) {A : Field ℤ (Lie N)}
    (hA : {e | A e ≠ 0}.Finite) : R.eval A = constTerm R + (nonConst R).eval A := by
  have hc : (R - nonConst R).DegLE 0 := fun d hd => by
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [Pi.sub_apply, nonConst_succ, sub_self]
  have h1 := eval_add_fin (R - nonConst R) (nonConst R) hA (D := D) (fun d hd => hc d (by omega))
    (nonConst_degLE hD)
  rw [sub_add_cancel, eval_of_deg0 hc, constTerm_sub] at h1
  have h0 : constTerm (nonConst R) = 0 := by unfold constTerm nonConst; simp
  rw [h1, h0, sub_zero]

end YMFlow.M2.Proofs.LocalExp
