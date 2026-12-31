module

public import SigmaModel.Statements.Step.FormalSums
public import SigmaModel.Proofs.Obs.Energy.PrecisionKernel
public import SigmaModel.Proofs.Obs.Fold.KernelAlgebra
import SigmaModel.Proofs.Obs.TorusStep.Ingredients

/-! Absolute kernel bounds for `FormalPolynomialSums` (L1906, L1943, L1962). -/

public section

namespace SigmaModel.PolynomialSums

open ObsFold ObsEnergy

private theorem abs_finite_tags {J A B : Type} [Fintype J] {K : J × A → B → ℝ}
    (h : ∀ j, AbsBound (fun x y => K (j, x) y)) : AbsBound K := by
  classical
  choose r c hr hc hb using h
  refine ⟨∑ j, r j, ∑ j, c j, Finset.sum_nonneg (fun j _ => hr j),
    Finset.sum_nonneg (fun j _ => hc j), ?_, ?_⟩
  · rintro ⟨j, x⟩
    exact ⟨((hb j).1 x).1, (((hb j).1 x).2).trans
      (Finset.single_le_sum (fun k _ => hr k) (Finset.mem_univ j))⟩
  · intro y
    let f (p : J × A) := Real.exp (0 * 0) * ‖K p y‖
    have hf : Summable f := (summable_prod_of_nonneg (fun p => by dsimp [f]; positivity)).mpr
      ⟨fun j => ((hb j).2 y).1, Summable.of_finite⟩
    refine ⟨hf, ?_⟩
    change (∑' p, f p) ≤ ∑ j, c j
    rw [hf.tsum_prod, tsum_fintype]
    exact Finset.sum_le_sum fun j _ => ((hb j).2 y).2

private theorem abs_rowKer {G : Type} [AddCommGroup G] (T : Periods G)
    (c₀ : ℝ) {E : EdgeOf G → EdgeOf G → ℝ} (hE : AbsBound E) :
    AbsBound (rowKer T.step c₀ E) := by
  have hg := grad_bound T (a := 0) le_rfl
  have hg' := AbsBound.of_weighted le_rfl (fun _ _ => dist_nonneg T _ _) hg
  apply abs_finite_tags
  intro j
  by_cases hj : j = 0
  · simpa only [rowKer, hj, ite_true] using AbsBound.of_weighted le_rfl
      (fun _ _ => dist_nonneg T _ _) (kernel_scale (Real.sqrt_nonneg c₀) hg)
  · simpa only [rowKer, hj, ite_false] using (hE.mul hg').2

private theorem abs_neg {A B : Type} {K : A → B → ℝ} (h : AbsBound K) :
    AbsBound (fun x y => -K x y) := by
  obtain ⟨r, c, hr, hc, h⟩ := h
  exact ⟨r, c, hr, hc, by simpa only [Bg.KernelBound, norm_neg] using h⟩

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- The rows and transposed rows in the affine offset are absolutely bounded. -/
theorem input_kernel_bounds (I : FormalInput G G') {c B : ℝ} (hc : 0 ≤ c)
    (h : I.ops.SmallOn I.grid I.fine I.coarse c B) :
    AbsBound I.rows ∧ AbsBound I.rows' ∧ AbsBound I.ops.isoM ∧
      AbsBound (kerT I.full) ∧ AbsBound I.ops.cov := by
  have hroot := AbsBound.of_weighted hc (fun _ _ => dist_nonneg I.fine _ _) h.root
  have hroot' := AbsBound.of_weighted hc (fun _ _ => dist_nonneg I.coarse _ _) h.root'
  have hrows : AbsBound I.rows := abs_rowKer I.fine I.c₀ hroot
  have hrows' : AbsBound I.rows' := abs_rowKer I.coarse I.c₀ hroot'
  have havg := AbsBound.of_weighted hc (fun _ _ => dist_nonneg I.fine _ _) h.avg
  have hfull : AbsBound I.full :=
    ObsTorus.abs_sum_rows (K := I.full) hrows (abs_neg havg)
  exact ⟨hrows, hrows', AbsBound.of_weighted hc (fun _ _ => dist_nonneg I.fine _ _) h.isoM,
    hfull.transpose, AbsBound.of_weighted hc (fun _ _ => dist_nonneg I.fine _ _) h.cov⟩

end SigmaModel.PolynomialSums
