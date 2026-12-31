module

public import YMFlow.M2.Proofs.Start.Line
public import YMFlow.M2.Proofs.Start.Fam
public import YMFlow.M2.Statements.Contraction
import YMFlow.Lib.Misc.Misc12

/-!
# l.start: absolute convergence of the termwise derivatives from (e.everyfield)

For a family of terms each of which depends on the links of a finite set and has six continuous derivatives
along the slices, the derivative in the directions `R Y_i` is `R^j` times that in the directions `Y_i`
(`dirDeriv_smul_dirs`). With (e.everyfield) at `R = 0` (x.remainder `EveryFieldRem`), the sums over the terms
of the absolute values of the derivatives of order `j ≤ 4`, at every field and in every direction, converge.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Start

open YMFlow Set
open scoped ENNReal NNReal

variable {N : ℕ}

/-- `D^j r(A)[R Y_1, …, R Y_j] = R^j D^j r(A)[Y_1, …, Y_j]`. -/
theorem dirDeriv_smul_dirs {r : Field ℤ (Lie N) → ℝ} {Y : Finset (Link ℤ)}
    (hr : DependsOn r (Y : Set (Link ℤ))) (hs : SmoothSlices 6 r) {j : ℕ} (hj : j ≤ 4)
    (A : Field ℤ (Lie N)) (es : Fin j → Link ℤ) (Ys : Fin j → Lie N) (R : ℝ) :
    dirDeriv r A es (fun i => R • Ys i) = R ^ j * dirDeriv r A es Ys := by
  rw [dirDeriv_eq_rho hr hs hj, dirDeriv_eq_rho hr hs hj]
  have h : (fun i => Lib.Misc.rT Y (atLink (es i) (R • Ys i))) = fun i => R • Lib.Misc.rT Y (atLink (es i) (Ys i)) := by
    funext i
    rw [← resY_smul]
    congr 1
    unfold atLink
    rw [Pi.single_smul']
  rw [h, ContinuousMultilinearMap.map_smul_univ]
  simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- `|D^j r(A)[X]| ≤ R^j sup_{|Y| ≤ 1} |D^j r(A)[Y]|` if `|X_i| ≤ R`, `R > 0`. -/
theorem enorm_dirDeriv_le_sup {r : Field ℤ (Lie N) → ℝ} {Y : Finset (Link ℤ)}
    (hr : DependsOn r (Y : Set (Link ℤ))) (hs : SmoothSlices 6 r) {j : ℕ} (hj : j ≤ 4)
    (A : Field ℤ (Lie N)) (es : Fin j → Link ℤ) (Xs : Fin j → Lie N) {R : ℝ} (hR : 0 < R)
    (hXs : ∀ i, ‖Xs i‖ ≤ R) :
    ‖dirDeriv r A es Xs‖ₑ ≤ ENNReal.ofReal (R ^ j) * dirDerivSup r A es := by
  have hX : Xs = fun i => R • (R⁻¹ • Xs i) := by
    funext i; rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  rw [hX, dirDeriv_smul_dirs hr hs hj, enorm_mul, Real.enorm_eq_ofReal_abs,
    abs_of_pos (pow_pos hR j)]
  refine mul_le_mul' le_rfl (YMFlow.Lib.OneStep.enorm_le_dirDerivSup _ _ _ _ fun i => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]
  calc R⁻¹ * ‖Xs i‖ ≤ R⁻¹ * R := by gcongr; exact hXs i
    _ = 1 := inv_mul_cancel₀ hR.ne'

/-- A term which does not depend on the link `e` has derivative `0` at a tuple beginning with `e`. -/
theorem dirDeriv_eq_zero_of_not_dep {r : Field ℤ (Lie N) → ℝ} {e : Link ℤ} (h : ¬ DependsOnLink r e)
    {j : ℕ} (A : Field ℤ (Lie N)) (es : Fin j → Link ℤ) (Xs : Fin (j + 1) → Lie N) :
    dirDeriv r A (Fin.cons e es) Xs = 0 := by
  have hd : DependsOn r ({e}ᶜ : Set (Link ℤ)) := fun A A' hA => by
    by_contra hne
    exact h ⟨A, A', fun e' he' => hA e' he', hne⟩
  exact dirDeriv_eq_zero_of_dep hd A _ Xs 0 (by simp)

/-- **Absolute convergence** of the sums over the terms of the derivatives of order `j' + 1 ≤ 4`, at every
field and in every direction, from (e.everyfield) at `R = 0`. -/
theorem summable_of_EF {ι : Type} {c C β : ℝ} {r : ι → Field ℤ (Lie N) → ℝ} (hEF : EveryFieldFam c C β r)
    {Y : ι → Finset (Link ℤ)} (hdep : ∀ i, DependsOn (r i) (Y i : Set (Link ℤ))) {j' : ℕ} (hj : j' < 4)
    (A : Field ℤ (Lie N)) (es : Fin (j' + 1) → Link ℤ) (Xs : Fin (j' + 1) → Lie N) :
    Summable fun i => |dirDeriv (r i) A es Xs| := by
  classical
  set e := es 0 with he
  set P : ι → Prop := fun i => DependsOnLink (r i) e ∧ ∃ f, DependsOnLink (r i) f ∧ (0 : ℝ) ≤ (ldist e f : ℝ)
    with hP
  have hes : es = Fin.cons e (Fin.tail es) := (Fin.cons_self_tail es).symm
  have hT := hEF.2 A e 0 le_rfl j' (by omega)
  set g : ι → ℝ≥0∞ := fun i => if P i then dirDerivSup (r i) A es else 0 with hg
  have hsub : ∑' i, g i = ∑' i : {i // P i}, dirDerivSup (r i.1) A es := by
    have := tsum_subtype {i | P i} (fun i => dirDerivSup (r i) A es)
    refine Eq.trans ?_ this.symm
    refine tsum_congr fun i => ?_
    rw [Set.indicator_apply]
    rfl
  have hgT : ∑' i, g i ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans ?_ hT)
    rw [hsub]
    unfold everyFieldSumFam
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [hes]
    exact ENNReal.le_tsum (f := fun es' : Fin j' → Link ℤ =>
      dirDerivSup (r i.1) A (Fin.cons e es' : Fin (j' + 1) → Link ℤ)) (Fin.tail es)
  set R : ℝ := 1 + ∑ k, ‖Xs k‖ with hR
  have hR0 : 0 < R := by positivity
  have hXs : ∀ k, ‖Xs k‖ ≤ R := fun k => by
    have := Finset.single_le_sum (fun k _ => norm_nonneg (Xs k)) (Finset.mem_univ k)
    linarith
  have hb : ∀ i, |dirDeriv (r i) A es Xs| ≤ (ENNReal.ofReal (R ^ (j' + 1)) * g i).toReal := by
    intro i
    have hne : ENNReal.ofReal (R ^ (j' + 1)) * g i ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top hgT (ENNReal.le_tsum i))
    rw [← ENNReal.ofReal_le_iff_le_toReal hne, ← Real.enorm_eq_ofReal_abs]
    by_cases hPi : P i
    · rw [hg]; simp only [hPi, if_true]
      exact enorm_dirDeriv_le_sup (hdep i) (hEF.1 i) (by omega) A es Xs hR0 hXs
    · have hnd : ¬ DependsOnLink (r i) e := fun hd => hPi ⟨hd, e, hd, Nat.cast_nonneg _⟩
      rw [hes, dirDeriv_eq_zero_of_not_dep hnd, enorm_zero]
      exact bot_le
  refine Summable.of_nonneg_of_le (fun i => abs_nonneg _) hb (ENNReal.summable_toReal ?_)
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgT

/-- The sums `Σ_i Σ_{e_2..e_j} sup |D^j r_i(A)(e, e_2, …)|` are finite, by (e.everyfield) at `R = 0`. -/
theorem tsum_dirDerivSup_ne_top {ι : Type} {c C β : ℝ} {r : ι → Field ℤ (Lie N) → ℝ}
    (hEF : EveryFieldFam c C β r) (A : Field ℤ (Lie N)) (e : Link ℤ) {j' : ℕ} (hj : j' < 6) :
    ∑' i, ∑' fs : Fin j' → Link ℤ, dirDerivSup (r i) A (Fin.cons e fs : Fin (j' + 1) → Link ℤ) ≠ ⊤ := by
  set P : ι → Prop := fun i => DependsOnLink (r i) e ∧ ∃ f, DependsOnLink (r i) f ∧ (0 : ℝ) ≤ (ldist e f : ℝ)
    with hP
  have hsupp : Function.support (fun i => ∑' fs : Fin j' → Link ℤ,
      dirDerivSup (r i) A (Fin.cons e fs : Fin (j' + 1) → Link ℤ)) ⊆ {i | P i} := by
    intro i hi
    by_contra hPi
    have hnd : ¬ DependsOnLink (r i) e := fun hd => hPi ⟨hd, e, hd, Nat.cast_nonneg _⟩
    apply hi
    refine ENNReal.tsum_eq_zero.2 fun fs => ?_
    unfold dirDerivSup
    simp [dirDeriv_eq_zero_of_not_dep hnd]
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hEF.2 A e 0 le_rfl j' hj)

end YMFlow.M2.Proofs.Start
