module

public import SigmaModel.Proofs.Drift.TorusMatch.PlaneEval
public import SigmaModel.Proofs.Drift.TorusIntegrals.Energy
import all SigmaModel.Proofs.Drift.TorusIntegrals.Energy
import SigmaModel.Proofs.Step.LowKernels.Orders
import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry
import SigmaModel.Proofs.Step.Taylor.PolyEval

/-!
# Evaluation of the matched output polynomial at periodically lifted sites,
L2243
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical ModelTaylorAux PolynomialSums FormalContraction DriftTorus LowKernelEstimates

variable {Y : Type} [AddCommGroup Y] [Fintype Y] {n : ℕ}

omit [Fintype Y] in
private theorem fold_label (P : Periods Y) (o : Y) (z : Site 0 0) :
    P.proj (toLattice (toPlane (P.lift o)+z)) = o+P.proj (toLattice z) := by
  rw [LocSiteSums.toLattice_add,LocSiteSums.toLattice_toPlane,map_add,P.proj_lift]

omit [Fintype Y] in
private theorem fold_unit (P : Periods Y) (o : Y) (i : Fin 2) :
    P.proj (toLattice (toPlane (P.lift o)+step 0 0 i)) = o+P.proj (unitStep i) ∧
      P.proj (toLattice (toPlane (P.lift o)-step 0 0 i)) = o+P.proj (-unitStep i) := by
  constructor
  · rw [fold_label]
    congr 2
    fin_cases i <;> ext j <;> fin_cases j <;> rfl
  · rw [sub_eq_add_neg,fold_label]
    congr 2
    fin_cases i <;> ext j <;> fin_cases j <;> rfl

/-- The Gram series of an extracted family, evaluated on a periodic
readout at one anchor, is its folded tangent polynomial. -/
theorem projected_poly_eval (P : Periods Y) (sym : Finset (Bool × Bool × Bool))
    (a : PolyCoef) {σ : ℕ → ℕ → ℝ} {K : ℝ} (ha : CoefBound a σ K)
    (p : ℕ × ℕ) (hp : p ∈ polyOrders) (o : Y)
    (e : Amb n) (v : Y → Amb n) :
    (polySeries sym (a p.1 p.2)).eval (legValue e (fun x => v (o+P.proj x)) 0) =
      anchorPoly P sym a p o (fun x y => inner ℝ (v x) (v y)) := by
  let φ : Leg Lattice Lattice → Amb n := legValue e (fun x => v (o+P.proj x)) 0
  let R := max 1 (max ‖e‖ (∑ y, ‖v y‖))
  have hR : 1 ≤ R := le_max_left _ _
  have hφ : ∀ l, ‖φ l‖ ≤ R := by
    intro l
    cases l with
    | pole => exact (le_max_left _ _).trans (le_max_right _ _)
    | out x => exact (Finset.single_le_sum (fun y _ => norm_nonneg (v y))
        (Finset.mem_univ (o+P.proj x))).trans ((le_max_right _ _).trans (le_max_right _ _))
    | noise x => simpa [φ,legValue] using zero_le_one.trans hR
  let D (x y : Y) := inner ℝ (v x) (v y)
  have hEval := (polySeries_eval_sum sym _ (positiveRates_pos σ p).le
    (coef_inBox ha p hp) hR φ hφ).2
  change (polySeries sym (a p.1 p.2)).eval φ = anchorPoly P sym a p o D
  rw [hEval]
  obtain ⟨habs,haff⟩ := coef_summable ha p hp
  let V (z : Fin p.2 → Y × Y) := ∏ i, D (z i).1 (z i).2
  have hfold (g : Bool × Bool × Bool) := tsum_finite_fibers habs (foldedSites P o g) V
  have hs : Summable (fun r =>
      (∑ g ∈ sym, a p.1 p.2 r * V (foldedSites P o g r)) / (sym.card : ℝ)) :=
    (summable_sum (s := sym) fun g _ => (hfold g).1).div_const _
  have hsub : Summable (fun r => (a p.1 p.2 r * DriftTorus.affineCoef r) * unitGram P o D) :=
    haff.of_abs.mul_right _
  have hAtom (r : Fin p.2 → Site 0 0 × Site 0 0) :
      (gramAtom sym r).eval φ =
        (∑ g ∈ sym, V (foldedSites P o g r))/sym.card -
          DriftTorus.affineCoef r * unitGram P o D := by
    rw [gramAtom_eval]
    simp only [φ,legValue,unitGram,V,D,foldedSites,fold_label,← real_inner_self_eq_norm_sq,
      (fold_unit P o _).1,(fold_unit P o _).2,compensation,DriftTorus.affineCoef]
  simp_rw [hAtom,mul_sub,← mul_div_assoc,Finset.mul_sum,← mul_assoc]
  change (∑' r, ((∑ g ∈ sym, a p.1 p.2 r * V (foldedSites P o g r)) / (sym.card : ℝ) -
    (a p.1 p.2 r * DriftTorus.affineCoef r) * unitGram P o D)) = _
  rw [hs.tsum_sub hsub,tsum_div_const,tsum_mul_right,
    Summable.tsum_finsetSum (fun g _ => (hfold g).1)]
  unfold anchorPoly
  congr 2
  exact Finset.sum_congr rfl fun g _ => (hfold g).2

end SigmaModel.DriftTorusMatch


