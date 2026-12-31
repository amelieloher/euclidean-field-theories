module

public import Phi44Eps.Statements.Foundations.FndB.ForcedEquation
import Phi44Eps.Proofs.Foundations.Forced.Calculus
import Phi44Eps.Proofs.Foundations.Forced.Compare
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Linear equations with nonnegative entries off the diagonal

Proofs of `LinearFlowOrder.Stmt` and `LinearFlowOrder.partMajorant.Stmt`. Both follow from the comparison `compare_on`, applied to the columns of the solution:
* `J ≥ 0` by comparison with the solution `0`;
* `J ≤ J̄` for `M ≤ M̄`, by comparison for the drifts `φ ↦ M φ⁺` and `φ ↦ M̄ φ⁺`, which give the same equations since `J, J̄ ≥ 0`;
* `J(t)(x,x) exp(-∫₀ᵗ M(x,x))` is nondecreasing, since the terms off the diagonal are nonnegative.
-/

public section

open MeasureTheory Set
open scoped NNReal Matrix

namespace Phi44Eps.Proofs

namespace Forced

variable {X : Type*} [Fintype X]

private theorem norm_mulVec_le {A : Matrix X X ℝ} {m : ℝ} (hA : ∀ x y, |A x y| ≤ m) (hm : 0 ≤ m) (v : X → ℝ) :
    ‖A *ᵥ v‖ ≤ Fintype.card X * m * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => ?_
  calc ‖(A *ᵥ v) x‖ ≤ ∑ y, ‖A x y * v y‖ := norm_sum_le _ _
    _ ≤ ∑ _y : X, m * ‖v‖ := Finset.sum_le_sum fun y _ => by
      rw [norm_mul]
      exact mul_le_mul (hA x y) (norm_le_pi_norm v y) (norm_nonneg _) hm
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

private theorem exists_entry_bound {T : ℝ} {M : ℝ → Matrix X X ℝ} (hM : ContinuousOn M (Icc 0 T)) :
    ∃ m : ℝ, 0 ≤ m ∧ ∀ t ∈ Icc 0 T, ∀ x y, |M t x y| ≤ m := by
  obtain ⟨m, hm⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) (f := fun t => fun p : X × X => M t p.1 p.2)
    (continuousOn_pi.2 fun p => (Continuous.matrix_elem continuous_id p.1 p.2).comp_continuousOn hM)
  exact ⟨max m 0, le_max_right _ _, fun t ht x y => ((norm_le_pi_norm _ (x, y)).trans (hm t ht)).trans (le_max_left _ _)⟩

/-- `J' = M J` on `[0,T]` with `J(0) = 1`; the derivative is taken to the right, entry by entry. -/
private structure LinFlow [DecidableEq X] (T : ℝ) (M J : ℝ → Matrix X X ℝ) : Prop where
  contM : ContinuousOn M (Icc 0 T)
  contJ : ContinuousOn J (Icc 0 T)
  init : J 0 = 1
  deriv : ∀ t ∈ Ico 0 T, ∀ x y, HasDerivWithinAt (fun s => J s x y) ((M t * J t) x y) (Ici t) t

variable [DecidableEq X] {T : ℝ} {M M' J J' : ℝ → Matrix X X ℝ}

private theorem LinFlow.cont_col (h : LinFlow T M J) (y : X) : ContinuousOn (fun t x => J t x y) (Icc 0 T) :=
  continuousOn_pi.2 fun x => (Continuous.matrix_elem continuous_id x y).comp_continuousOn h.contJ

private theorem LinFlow.nonneg (h : LinFlow T M J) (hM : ∀ t ∈ Ico 0 T, ∀ x y, x ≠ y → 0 ≤ M t x y) : ∀ t ∈ Icc 0 T, ∀ x y, 0 ≤ J t x y := by
  intro t ht x y
  obtain ⟨m, hm0, hm⟩ := exists_entry_bound h.contM
  obtain ⟨r, hr⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) (h.cont_col y)
  refine compare_on (T := T) (r := r) (L := Fintype.card X * m) (b := fun t φ => M t *ᵥ φ) (b' := fun t φ => M t *ᵥ φ) (u := fun _ => 0)
    (u' := fun t x => J t x y) continuousOn_const (h.cont_col y) (fun s hs z => ?_) (fun s hs => ?_) (fun s hs φ ψ _ _ => ?_) (fun s hs φ ψ z hle heq => ?_) ?_ t ht x
  · rw [Matrix.mulVec_zero]
    exact (hasDerivWithinAt_const s (Ici s) (0 : ℝ)).fun_sub (h.deriv s hs z y)
  · have := hr s ⟨hs.1, hs.2.le⟩
    exact ⟨by simpa using (norm_nonneg _).trans this, this⟩
  · rw [← Matrix.mulVec_sub]
    exact norm_mulVec_le (hm s ⟨hs.1, hs.2.le⟩) hm0 _
  · refine Finset.sum_le_sum fun w _ => ?_
    by_cases hw : z = w
    · subst hw; exact (congrArg (M s z z * ·) heq).le
    · exact mul_le_mul_of_nonneg_left (hle w) (hM s hs z w hw)
  · intro z
    simp only [h.init, Pi.zero_apply, Matrix.one_apply]
    split_ifs <;> norm_num

private theorem LinFlow.le (h : LinFlow T M J) (h' : LinFlow T M' J') (hM : ∀ t ∈ Ico 0 T, ∀ x y, x ≠ y → 0 ≤ M t x y)
    (hMM : ∀ t ∈ Ico 0 T, ∀ x y, M t x y ≤ M' t x y) : ∀ t ∈ Icc 0 T, ∀ x y, J t x y ≤ J' t x y := by
  intro t ht x y
  have hJ := h.nonneg hM
  have hJ' := h'.nonneg fun s hs z w hzw => (hM s hs z w hzw).trans (hMM s hs z w)
  obtain ⟨m, hm0, hm⟩ := exists_entry_bound h'.contM
  obtain ⟨r, hr⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) (h.cont_col y)
  obtain ⟨r', hr'⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) (h'.cont_col y)
  have hpos : ∀ (A : Matrix X X ℝ) (v : X → ℝ), (∀ z, 0 ≤ v z) → A *ᵥ (fun z => max (v z) 0) = A *ᵥ v := fun A v hv => by
    congr 1; ext z; exact max_eq_left (hv z)
  refine compare_on (T := T) (r := max r r') (L := Fintype.card X * m) (b := fun t φ => M t *ᵥ fun z => max (φ z) 0)
    (b' := fun t φ => M' t *ᵥ fun z => max (φ z) 0) (u := fun t x => J t x y) (u' := fun t x => J' t x y) (h.cont_col y) (h'.cont_col y)
    (fun s hs z => ?_) (fun s hs => ?_) (fun s hs φ ψ _ _ => ?_) (fun s hs φ ψ z hle heq => ?_) (fun z => ?_) t ht x
  · have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
    rw [hpos _ _ fun z => hJ s hs' z y, hpos _ _ fun z => hJ' s hs' z y]
    exact (h.deriv s hs z y).fun_sub (h'.deriv s hs z y)
  · have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
    exact ⟨(hr s hs').trans (le_max_left _ _), (hr' s hs').trans (le_max_right _ _)⟩
  · rw [← Matrix.mulVec_sub]
    refine (norm_mulVec_le (hm s ⟨hs.1, hs.2.le⟩) hm0 _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun z => ?_
    exact (abs_max_sub_max_le_abs _ _ _).trans (norm_le_pi_norm (φ - ψ) z)
  · refine Finset.sum_le_sum fun w _ => ?_
    by_cases hw : z = w
    · subst hw
      calc M s z z * max (φ z) 0 = M s z z * max (ψ z) 0 := by rw [heq]
        _ ≤ M' s z z * max (ψ z) 0 := mul_le_mul_of_nonneg_right (hMM s hs z z) (le_max_right _ _)
    · exact mul_le_mul (hMM s hs z w) (max_le_max_right 0 (hle w)) (le_max_right _ _) ((hM s hs z w hw).trans (hMM s hs z w))
  · simp only [h.init, h'.init, le_refl]

private theorem linFlow_of_integral {M J : ℝ≥0 → Matrix X X ℝ} (hM : Continuous M) (hJ : Continuous J)
    (h : ∀ t x y, J t x y = (1 : Matrix X X ℝ) x y + ∫ s in (0 : ℝ)..t, (M s.toNNReal * J s.toNNReal) x y) (T : ℝ) :
    LinFlow T (fun t => M t.toNNReal) (fun t => J t.toNNReal) := by
  have hMc : Continuous fun t : ℝ => M t.toNNReal := hM.comp continuous_real_toNNReal
  have hJc : Continuous fun t : ℝ => J t.toNNReal := hJ.comp continuous_real_toNNReal
  refine ⟨hMc.continuousOn, hJc.continuousOn, ?_, fun t ht x y => ?_⟩
  · ext x y
    simp [h 0 x y]
  · have hc : Continuous fun s : ℝ => (M s.toNNReal * J s.toNNReal) x y := (hMc.matrix_mul hJc).matrix_elem x y
    have heq : ∀ s : ℝ, 0 ≤ s → J s.toNNReal x y = (1 : Matrix X X ℝ) x y + ∫ r in (0 : ℝ)..s, (M r.toNNReal * J r.toNNReal) x y := fun s hs => by
      rw [h s.toNNReal x y, Real.coe_toNNReal _ hs]
    exact ((hasDerivWithinAt_integral hc.continuousOn ht).const_add _).congr (fun s hs => heq s (ht.1.trans hs)) (heq t ht.1)

private theorem linFlow_exp (A : Matrix X X ℝ) (T : ℝ) : LinFlow T (fun _ => A) (fun t => NormedSpace.exp (t • A)) := by
  let _ : NormedRing (Matrix X X ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix X X ℝ) := Matrix.linftyOpNormedAlgebra
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A)) (A * NormedSpace.exp (t • A)) t := fun t => hasDerivAt_exp_smul_const' A t
  refine ⟨continuousOn_const, fun t _ => (hd t).continuousAt.continuousWithinAt, by simp, fun t _ x y => ?_⟩
  exact ((Matrix.entryLinearMap ℝ ℝ x y).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hd t)).hasDerivWithinAt

end Forced

open Forced in
/-- **Linear equations with nonnegative entries off the diagonal**: positivity, lower bound of the diagonal, upper bound by the exponential. -/
theorem linearFlowOrder : Phi44Eps.LinearFlowOrder.Stmt := by
  intro X _ _ M J hM hJ hoff h
  have hnonneg : ∀ t x y, 0 ≤ J t x y := fun t x y => by
    simpa using (linFlow_of_integral hM hJ h t).nonneg (fun s _ => hoff _) t ⟨t.2, le_rfl⟩ x y
  refine ⟨hnonneg, fun t x => ?_, fun Mbar t hbar x y => ?_⟩
  · have hMc : Continuous fun s : ℝ => M s.toNNReal x x := (hM.comp continuous_real_toNNReal).matrix_elem x x
    set A : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, M s.toNNReal x x with hA
    have hAd : ∀ r, HasDerivAt A (M r.toNNReal x x) r := fun r =>
      intervalIntegral.integral_hasDerivAt_right (hMc.intervalIntegrable _ _) hMc.aestronglyMeasurable.stronglyMeasurableAtFilter hMc.continuousAt
    have hPc : Continuous fun s : ℝ => (M s.toNNReal * J s.toNNReal) x x :=
      ((hM.comp continuous_real_toNNReal).matrix_mul (hJ.comp continuous_real_toNNReal)).matrix_elem x x
    set D : ℝ → ℝ := fun r => 1 + ∫ s in (0 : ℝ)..r, (M s.toNNReal * J s.toNNReal) x x with hD
    have hDd : ∀ r, HasDerivAt D ((M r.toNNReal * J r.toNNReal) x x) r := fun r =>
      (intervalIntegral.integral_hasDerivAt_right (hPc.intervalIntegrable _ _) hPc.aestronglyMeasurable.stronglyMeasurableAtFilter
        hPc.continuousAt).const_add 1
    have hDJ : ∀ r : ℝ, 0 ≤ r → D r = J r.toNNReal x x := fun r hr => by
      rw [h r.toNNReal x x, Real.coe_toNNReal _ hr, Matrix.one_apply_eq]
    have hg : ∀ r, HasDerivAt (fun r => D r * Real.exp (-A r))
        ((M r.toNNReal * J r.toNNReal) x x * Real.exp (-A r) + D r * (Real.exp (-A r) * -M r.toNNReal x x)) r := fun r =>
      (hDd r).mul (hAd r).neg.exp
    have hmono : MonotoneOn (fun r => D r * Real.exp (-A r)) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun r _ => (hg r).continuousAt.continuousWithinAt)
        (fun r _ => (hg r).differentiableAt.differentiableWithinAt) fun r hr => ?_
      rw [interior_Ici] at hr
      rw [(hg r).deriv, hDJ r (le_of_lt hr)]
      have h1 : M r.toNNReal x x * J r.toNNReal x x ≤ (M r.toNNReal * J r.toNNReal) x x := by
        rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
        exact le_add_of_nonneg_right <| Finset.sum_nonneg fun y hy => mul_nonneg (hoff _ _ _ (Finset.ne_of_mem_erase hy).symm) (hnonneg _ _ _)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-A r)).le
      linarith only [h2]
    have h0 : D 0 * Real.exp (-A 0) = 1 := by simp [hD, hA]
    have h1 : 1 ≤ J t x x * Real.exp (-A t) := by
      have h2 := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 (NNReal.coe_nonneg t)) (NNReal.coe_nonneg t)
      simp only [] at h2
      rwa [h0, hDJ _ (NNReal.coe_nonneg t), Real.toNNReal_coe] at h2
    calc Real.exp (A t) = 1 * Real.exp (A t) := (one_mul _).symm
      _ ≤ J t x x * Real.exp (-A t) * Real.exp (A t) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = J t x x := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  · simpa using (linFlow_of_integral hM hJ h t).le (linFlow_exp Mbar t) (fun s _ => hoff _)
      (fun s hs => hbar _ (Real.toNNReal_le_iff_le_coe.2 hs.2.le)) t ⟨t.2, le_rfl⟩ x y

open Forced in
/-- **Comparison of two linear equations** with a majorant that depends on `t`. -/
theorem linearFlowOrderMajorant : Phi44Eps.LinearFlowOrder.partMajorant.Stmt := by
  intro X _ _ M Mbar J Jbar hM hMbar hJ hJbar hoff hle h hbar t x y
  simpa using (linFlow_of_integral hM hJ h t).le (linFlow_of_integral hMbar hJbar hbar t) (fun s _ => hoff _) (fun s _ => hle _) t ⟨t.2, le_rfl⟩ x y

end Phi44Eps.Proofs
