module

public import SigmaModel.Proofs.Obs.TorusStep.Ingredients
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Folding the full kinetic form for `SpinRoughAction`

L3267 and L3271. The plane root identity descends to a period quotient by periodising
both the gradient and the rows of the root.
-/

public section

namespace SigmaModel.SpinRough

open ObsTorus ObsFold PeriodQuotient

theorem root_abs {ε : EdgeCoef} {κ : Lattice → ℝ} {c₀ c B : ℝ}
    (hr : ε.IsRoot κ c₀ c B) (hc : 0 ≤ c) : AbsBound (edgeKer ε) := by
  have hB : 0 ≤ B := by simpa using hr.bound ∅
  have hrow (e : EdgeOf Lattice) :
      Summable (fun f => ‖edgeKer ε e f‖) ∧ (∑' f, ‖edgeKer ε e f‖) ≤ B := by
    let E : EdgeOf Lattice ≃ EdgeOf Lattice :=
      Equiv.prodCongr (Equiv.subRight e.1) (Equiv.refl _)
    let f := fun z : EdgeOf Lattice => |ε z.1 e.2 z.2|
    have hr₀ (z : Lattice) : 0 ≤ ∑ ν, |ε z e.2 ν| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hB' (S : Finset Lattice) : ∑ z ∈ S, ∑ ν, |ε z e.2 ν| ≤ B := by
      refine (Finset.sum_le_sum fun z _ => ?_).trans (hr.bound S)
      simp only [Pi.zero_apply, sub_zero]
      have hsum : ∑ ν, |ε z e.2 ν| ≤ ∑ μ, ∑ ν, |ε z μ ν| :=
        Finset.single_le_sum (fun μ _ => Finset.sum_nonneg fun ν _ => abs_nonneg (ε z μ ν))
          (Finset.mem_univ e.2)
      exact hsum.trans (le_mul_of_one_le_left (by positivity)
        (Real.one_le_exp (mul_nonneg hc (euclNorm_nonneg z))))
    have hs := summable_of_sum_le hr₀ hB'
    have hs' : Summable f := (summable_prod_of_nonneg fun z => abs_nonneg (ε z.1 e.2 z.2)).mpr
      ⟨fun _ => Summable.of_finite, by simpa only [f, tsum_fintype] using hs⟩
    have he : (fun g => ‖edgeKer ε e g‖) = f ∘ E := by
      funext g
      simp [f, E, edgeKer, Real.norm_eq_abs]
    rw [he]
    refine ⟨E.summable_iff.mpr hs', ?_⟩
    change (∑' g, f (E g)) ≤ B
    rw [E.tsum_eq f, hs'.tsum_prod]
    simpa only [f, tsum_fintype] using hs.tsum_le_of_sum_le hB'
  have hsym (e f : EdgeOf Lattice) : edgeKer ε e f = edgeKer ε f e := by
    unfold edgeKer
    rw [← neg_sub, hr.symm]
  refine ⟨B, B, hB, hB, ?_, ?_⟩
  · simpa using hrow
  · intro e
    simp_rw [zero_mul, Real.exp_zero, one_mul, hsym _ e]
    exact hrow e

private theorem plane_gram {E : EdgeOf Lattice → EdgeOf Lattice → ℝ}
    (hE : AbsBound E) {c : ℝ} (hc : 0 ≤ c) (x y : Lattice) :
    kerMul (kerT (rowKer unitStep c E)) (rowKer unitStep c E) x y =
      c * kerMul (kerT (gradKer unitStep)) (gradKer unitStep) x y +
        kerMul (kerT (kerMul E (gradKer unitStep))) (kerMul E (gradKer unitStep)) x y := by
  let D := rowKer unitStep c E
  have hs : Summable (fun e : RowOf Lattice => D e x * D e y) := by
    have H := row_abs c hE
    refine ((H.transpose.row x).mul_right (∑' r, ‖D r y‖)).of_norm_bounded fun e => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      ((H.transpose.row y).le_tsum e (fun r _ => norm_nonneg (D r y))) (norm_nonneg _)
  change (∑' e : RowOf Lattice, D e x * D e y) = _
  rw [hs.tsum_prod, tsum_fintype, Fin.sum_univ_two]
  have h1 : (1 : Fin 2) ≠ 0 := by decide
  simp only [D, rowKer, ite_true, h1, ite_false, kerMul, kerT]
  congr 1
  rw [← tsum_mul_left]
  exact tsum_congr fun e => by
    calc
      _ = (√c) ^ 2 * (gradKer unitStep e x * gradKer unitStep e y) := by ring
      _ = _ := by rw [Real.sq_sqrt hc]

theorem folded_root_gram {G : Type} [AddCommGroup G] (T : Periods G)
    {ε : EdgeCoef} {κ : Lattice → ℝ} {c₀ c B : ℝ}
    (hr : ε.IsRoot κ c₀ c B) (hc : 0 ≤ c) (hc₀ : 0 ≤ c₀) :
    let P := coarseSites T
    let A := rowKer T.step c₀ (P.edges.fold P.edges (edgeKer ε))
    kerMul (kerT A) A = foldKernel T.lift T.proj (convKer κ) := by
  intro P A
  let D := rowKer unitStep c₀ (edgeKer ε)
  have ha := root_abs hr hc
  have hgrad := grad_invariant P T.proj.ker.subtype (fun _ _ => rfl)
  have hinv : P.edges.Invariant P.edges (edgeKer ε) := by
    intro a e f
    change ε ((a.val + f.1) - (a.val + e.1)) e.2 f.2 = ε (f.1 - e.1) e.2 f.2
    rw [add_sub_add_left_eq_sub]
  have hrow := row_invariant P (c₀ := c₀) hinv hgrad
  have hfold := fold_row P T rfl c₀ ha hgrad
  have hGram : kerMul (kerT D) D = convKer κ :=
    funext fun x => funext fun y => (plane_gram ha hc₀ x y).trans (hr.form x y)
  have habs := row_abs c₀ ha
  have h := P.fold_mul P.rows P habs.transpose habs hrow
  rw [hGram, P.rows.fold_transpose P hrow, hfold] at h
  exact h.symm

end SigmaModel.SpinRough
