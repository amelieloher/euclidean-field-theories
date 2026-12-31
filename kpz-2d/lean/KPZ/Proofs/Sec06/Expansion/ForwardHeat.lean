module

public import KPZ.Proofs.Foundations.Flow.Value.CellTransfer
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation
import KPZ.Proofs.Foundations.FormBound.BridgeEval
import KPZ.Proofs.Foundations.FeynmanKac.Laws
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Split.Gluing
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Sec05.Trial.Transfer
import KPZ.Proofs.Sec08.MomentKernels.Periodized
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sanity
import KPZ.Proofs.Sec09a.LocalTest.EndpointDensities
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import KPZ.Proofs.Common.Lattice
import KPZ.Proofs.Common.CellDecomposition

/-! Folding a forward Gaussian transition onto the torus (Step 4 of the proof of Theorem 6.4). -/

noncomputable section

open MeasureTheory ProbabilityTheory Set KPZ.Foundations.Value KPZ.Foundations
open scoped ENNReal

namespace KPZ.Expansion

variable {l : ℝ≥0∞} {n : ℕ}

private abbrev Positions (n : ℕ) := Fin n → Plane

private abbrev Shifts (l : ℝ≥0∞) (n : ℕ) := Fin n → lattice l

private def vector {l : ℝ≥0∞} (β : Shifts l n) : Positions n := fun i => β i

private theorem product_tsum {α : Type*} (p : Fin n → α → ℝ≥0∞) :
    (∑' u : Fin n → α, ∏ i, p i (u i)) = ∏ i, ∑' x, p i x := by
  induction n with
  | zero => simp [tsum_fintype]
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => α).tsum_eq]
    simp only [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod (f := fun a (b : Fin n → α) => p 0 a * ∏ i, p i.succ (b i))]
    simp_rw [ENNReal.tsum_mul_left, ih (fun i => p i.succ), ENNReal.tsum_mul_right]

private def planarHeatProduct (s : ℝ) (z : Fin n → Plane) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal (heatKernel s (z i))

private def negLattice (l : ℝ≥0∞) : lattice l ≃ lattice l :=
    { toFun := fun β => ⟨-β.1, WeightAux.neg_mem_lattice β.2⟩
      invFun := fun β => ⟨-β.1, WeightAux.neg_mem_lattice β.2⟩
      left_inv := fun _ => Subtype.ext (neg_neg _)
      right_inv := fun _ => Subtype.ext (neg_neg _) }

private theorem neg_shift_sum {s : ℝ} (hl : 0 < l.toReal) (hs : 0 < s) (z : Positions n) :
    (∑' β : Shifts l n, planarHeatProduct s (z - vector β)) = torusHeatProduct l s z := by
  simp only [planarHeatProduct, torusHeatProduct, Pi.sub_apply, vector]
  rw [product_tsum (fun i (β : lattice l) => ENNReal.ofReal (heatKernel s (z i - β)))]
  apply Finset.prod_congr rfl
  intro i _
  rw [← ((negLattice l).tsum_eq (fun β => ENNReal.ofReal (heatKernel s (z i - β))))]
  simpa only [negLattice, Equiv.coe_fn_mk, sub_neg_eq_add, moments_periodizeENN] using
    (moments_periodizeENN_ofReal l (fun x => by unfold heatKernel; positivity)
      (freeHeat_summable hl.ne' hs (z i))).symm

private theorem pos_shift_sum {s : ℝ} (hl : 0 < l.toReal) (hs : 0 < s) (z : Positions n) :
    (∑' β : Shifts l n, planarHeatProduct s (z + vector β)) = torusHeatProduct l s z := by
  let E : Shifts l n ≃ Shifts l n := Equiv.piCongrRight (fun _ => negLattice l)
  rw [← (E.tsum_eq (fun β => planarHeatProduct s (z + vector β)))]
  convert neg_shift_sum hl hs z using 1
  apply tsum_congr
  intro β
  congr 1

private theorem heatProduct_pos (hl : 0 < l) {s : ℝ} (hs : 0 < s) (x : Positions n) :
    torusHeatProduct l s x ≠ 0 := by
  unfold torusHeatProduct
  refine Finset.prod_ne_zero_iff.mpr fun i _ => (ENNReal.ofReal_pos.mpr ?_).ne'
  rcases eq_or_lt_of_le (le_top : l ≤ ⊤) with rfl | hlt
  · rw [periodize_top]
    unfold heatKernel
    positivity
  · exact freeHeat_periodized_pos (ENNReal.toReal_pos hl.ne' hlt.ne).ne' hs _

private theorem heatProduct_finite (s : ℝ) (x : Positions n) :
    torusHeatProduct l s x ≠ ⊤ :=
  ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

private def liftWeight (l : ℝ≥0∞) (t : ℝ) (z : Positions n) (β : Shifts l n) : ℝ≥0∞ :=
  planarHeatProduct t (z + vector β) / torusHeatProduct l t z

private theorem liftWeight_sum {t : ℝ} (ht : 0 < t) (hL : 0 < l.toReal) (z : Positions n) :
    (∑' β : Shifts l n, liftWeight l t z β) = 1 := by
  simp only [liftWeight, div_eq_mul_inv, ENNReal.tsum_mul_right, pos_shift_sum hL ht]
  rw [← div_eq_mul_inv, ENNReal.div_self (heatProduct_pos (ENNReal.toReal_pos_iff.mp hL).1
    ht z) (heatProduct_finite _ _)]

private theorem liftWeight_toReal (hl : 0 < l) (hlt : l < ⊤) {t : ℝ} (ht : 0 < t)
    (z : Positions n) (β : Shifts l n) :
    (liftWeight l t z β).toReal =
      ∏ i, heatKernel t (z i + β i) / periodize l (heatKernel t) (z i) := by
  rw [liftWeight, ENNReal.toReal_div]
  simp only [planarHeatProduct, torusHeatProduct, ENNReal.toReal_prod, Pi.add_apply, vector,
    ENNReal.toReal_ofReal (resolvent_heatKernel_nonneg ht.le _),
    ENNReal.toReal_ofReal (freeHeat_periodized_pos (ENNReal.toReal_pos hl.ne' hlt.ne).ne' ht _).le]
  rw [Finset.prod_div_distrib]

/-- The product Gaussian weights over all lifts of an endpoint are normalised. -/
public theorem heatLiftWeights_sum {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {t : ℝ} (ht : 0 < t) (z : Fin n → Plane) :
    HasSum (fun β : Fin n → lattice l =>
      ∏ i, heatKernel t (z i + β i) / periodize l (heatKernel t) (z i)) 1 := by
  have hw := liftWeight_sum ht (ENNReal.toReal_pos hl.ne' hlt.ne) z
  have hfin (β : Shifts l n) : liftWeight l t z β ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum β).trans_eq hw)
  simp_rw [← liftWeight_toReal hl hlt ht]
  have hh := (ENNReal.summable_toReal (hw.trans_ne ENNReal.one_ne_top)).hasSum
  rw [← ENNReal.tsum_toReal_eq hfin, hw, ENNReal.toReal_one] at hh
  exact hh

end KPZ.Expansion
