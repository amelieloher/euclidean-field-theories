module

public import YMFlow.M2.Proofs.GaussAverage.Rem
public import YMFlow.M2.Proofs.GaussAverage.TorusGeo
public import YMFlow.M2.Proofs.GaussAverage.Tail
import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.SUChart.SUChart06

/-!
# l.gaussaverage, helper: the derivatives of `𝓡` on the torus (09:23-25)

By x.remainder (periodisation) a derivative of `𝓡` of the torus is the sum over the lifts of its links
(the first fixed) of the derivatives of the terms on `ℤ⁴` at the periodic field: so its size is at most the
sum of the sizes over the lifts, and it is a measurable function of the field. The coordinates of
`multivariateGaussian 0 Sg` have Gaussian tails.
-/

public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace YMFlow.M2.Proofs.GaussAverage

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- **The size of a torus derivative** is at most the sum over the lifts. -/
theorem torus_cdm_le (hPer : Remainder.Periodisation N ε K) {q : ℕ} {c : ℝ} {Cj : ℕ → ℝ} (F : Flow K)
    (m : ℕ) (hm : F.Def m) (W : Fin (q + 1) → LocalAction N c Cj) (B : Field (Torus (F.side m)) (Lie N))
    {j : ℕ} (hj : j < 6) (e : Link ℤ) (es : Fin j → Link (Torus (F.side m))) :
    coordDerivMax (fun Xs => dirDeriv (remainderR F m hm W) B
        (Fin.cons (projLink (F.side m) e) es : Fin (j + 1) → Link (Torus (F.side m))) Xs) ≤
      ∑' fs : (i : Fin j) → {f : Link ℤ // projLink (F.side m) f = es i},
        coordDerivMax (fun Xs => ∑' t, dirDeriv (F.remTerm m hm q W t) (periodic (F.side m) B)
          (Fin.cons e (fun i => (fs i).1) : Fin (j + 1) → Link ℤ) Xs) := by
  refine iSup_le fun as => ?_
  dsimp only
  have h := (hPer q c Cj F m hm W B).2 j hj e es (fun k => lieBasis N (as k))
  dsimp only at h
  rw [h.2.2]
  refine (enorm_tsum_le_tsum_enorm (f := fun fs : (i : Fin j) → {f : Link ℤ // projLink (F.side m) f = es i} =>
    ∑' t, dirDeriv (F.remTerm m hm q W t) (periodic (F.side m) B)
      (Fin.cons e (fun i => (fs i).1) : Fin (j + 1) → Link ℤ) (fun k => lieBasis N (as k)))).trans
    (ENNReal.tsum_le_tsum fun fs => ?_)
  exact le_iSup (fun as : Fin (j + 1) → LieIdx N => (‖∑' t, dirDeriv (F.remTerm m hm q W t)
    (periodic (F.side m) B) (Fin.cons e (fun i => (fs i).1) : Fin (j + 1) → Link ℤ)
      (fun k => lieBasis N (as k))‖₊ : ℝ≥0∞)) as

theorem measurable_periodic (L : ℕ+) :
    Measurable (periodic (G := Lie N) L) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

/-- **The size of a torus derivative is measurable.** -/
theorem torus_meas (hT : Remainder.Terms N ε K) (hPer : Remainder.Periodisation N ε K) {q : ℕ} {c : ℝ}
    {Cj : ℕ → ℝ} (F : Flow K) (m : ℕ) (hm : F.Def m) (W : Fin (q + 1) → LocalAction N c Cj) {j : ℕ}
    (hj : j + 1 ≤ 3) (es : Fin (j + 1) → Link (Torus (F.side m))) :
    Measurable fun B => coordDerivMax (fun Xs => dirDeriv (remainderR F m hm W) B es Xs) := by
  set e : Link ℤ := (liftPt (es 0).1, (es 0).2)
  have he : projLink (F.side m) e = es 0 := projLink_liftPt _
  rw [← Fin.cons_self_tail es, ← he]
  unfold coordDerivMax
  refine Measurable.iSup fun as => ?_
  dsimp only
  have hfun : (fun B => dirDeriv (remainderR F m hm W) B
      (Fin.cons (projLink (F.side m) e) (Fin.tail es) : Fin (j + 1) → Link (Torus (F.side m)))
        (fun k => lieBasis N (as k))) =
      fun B => ∑' fs : (i : Fin j) → {f : Link ℤ // projLink (F.side m) f = Fin.tail es i},
        ∑' t, dirDeriv (F.remTerm m hm q W t) (periodic (F.side m) B)
          (Fin.cons e (fun i => (fs i).1) : Fin (j + 1) → Link ℤ) (fun k => lieBasis N (as k)) := by
    funext B
    have h := (hPer q c Cj F m hm W B).2 j (by omega) e (Fin.tail es) (fun k => lieBasis N (as k))
    dsimp only at h
    exact h.2.2
  have hm' : Measurable fun B => dirDeriv (remainderR F m hm W) B
      (Fin.cons (projLink (F.side m) e) (Fin.tail es) : Fin (j + 1) → Link (Torus (F.side m)))
        (fun k => lieBasis N (as k)) := by
    rw [hfun]
    exact Measurable.tsum fun fs => Measurable.tsum fun t =>
      (rem_meas hT q F m hm W t hj _ _).comp (measurable_periodic _)
  exact hm'.nnnorm.coe_nnreal_ennreal

/-- **The Gaussian tails** of the coordinates of the periodic Gaussian field of the torus. -/
theorem torus_tail {L : ℕ+} {Sg : Matrix (Link (Torus L) × LieIdx N) (Link (Torus L) × LieIdx N) ℝ}
    (hS : Sg.PosSemidef) {V : ℝ} (hV : 0 < V) (hv : ∀ e a, Sg (e, a) (e, a) ≤ V) :
    ∀ f a (s : ℝ), 0 ≤ s → multivariateGaussian 0 Sg
      {x | s < |inner ℝ (lieBasis N a) (periodic L (fieldOfCoord x) f)|} ≤
        ENNReal.ofReal (2 * Real.exp (-(s ^ 2 / (2 * V)))) := by
  intro f a s hs
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Link (Torus L) × LieIdx N))) hS (i := (projLink L f, a))
  have hset : {x : EuclideanSpace ℝ (Link (Torus L) × LieIdx N) |
      s < |inner ℝ (lieBasis N a) (periodic L (fieldOfCoord x) f)|} =
      (fun x : EuclideanSpace ℝ (Link (Torus L) × LieIdx N) => x (projLink L f, a)) ⁻¹'
        {y : ℝ | s < |y|} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_preimage, periodic, Lib.SUChart.inner_fieldOfCoord]
  have hS' : MeasurableSet {y : ℝ | s < |y|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  rw [hset, hmp.measure_preimage hS'.nullMeasurableSet]
  simpa using Lib.Gaussian.gauss_tail (hv (projLink L f) a) hV hs

end YMFlow.M2.Proofs.GaussAverage
