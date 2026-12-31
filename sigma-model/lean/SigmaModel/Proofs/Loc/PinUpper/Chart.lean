module

public import SigmaModel.Proofs.Loc.PinUpper.Gaussian
public import SigmaModel.Proofs.Loc.PinUpper.Measure
public import SigmaModel.Statements.Loc.PinnedPressure
import all SigmaModel.Proofs.Drift.TorusIntegrals.Chart
import all SigmaModel.Proofs.Drift.TorusIntegrals.PinnedMeasure

/-! Chart upper bound for LocPinUpper (L3159–L3168). -/

public section

open MeasureTheory Matrix Set
open scoped Matrix ENNReal

namespace SigmaModel.LocPinUpperAux

open DriftTorus
private theorem chartDensity_le_exp {n : ℕ} (e : Sph n) (z : Bg.SpinTangent e)
    (hz : ‖z‖ ≤ 1 / 2) : chartDensity e z ≤ Real.exp (‖z‖ ^ 2) := by
  have hs : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
  have hs' : ‖z‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg z]
  have hp : 0 < 1 - ‖z‖ ^ 2 := by linarith
  rw [chartDensity, ite_eq_left (show ‖z‖ < 1 by linarith)]
  rw [← Real.exp_log (inv_pos.mpr (Real.sqrt_pos.mpr hp)), Real.exp_le_exp,
    Real.log_inv, Real.log_sqrt hp.le]
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv, inv_eq_one_div, div_sub_one hp.ne'] at hh
  have h : (1 - (1 - ‖z‖ ^ 2)) / (1 - ‖z‖ ^ 2) ≤ 2 * ‖z‖ ^ 2 := by
    rw [div_le_iff₀ hp]
    nlinarith [mul_nonneg hs (show 0 ≤ 1 - 2 * ‖z‖ ^ 2 by linarith)]
  linarith

private theorem graph_chord_lower {n : ℕ} (e : Sph n) (z : Bg.SpinTangent e) :
    ‖z‖ ≤ ‖Bg.spinGraphChart e z - (e : Amb n)‖ := by
  apply nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
  rw [← pow_two, ← pow_two, graph_chord_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

private theorem tangent_energy_le {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (o : X) (e : Sph n) {M : Matrix X X ℝ} (hM : M.PosSemidef)
    (z : PinnedField o e) :
    (∑ x, ∑ y, Bg.pinnedMatrix M o x y * inner ℝ (z x) (z y)) ≤
      ∑ x, ∑ y, M x y * inner ℝ (pinnedGraph o e z x) (pinnedGraph o e z y) := by
  let v := extendTangent o e z
  let a := fun x => √(1 - ‖v x‖ ^ 2)
  have hz : v o = 0 := extendTangent_pin o e z
  have hv : (∑ x, ∑ y, M x y * inner ℝ (v x) (v y)) =
      ∑ x, ∑ y, Bg.pinnedMatrix M o x y * inner ℝ (z x) (z y) := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ o]
    simp only [hz, inner_zero_left, mul_zero, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_eq_add_sum_subtype_ne _ o]
    simp only [hz, inner_zero_right, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [v, extendTangent, dite_eq_left x.property, dite_eq_left y.property,
      Bg.pinnedMatrix, Matrix.submatrix_apply]
  have ha : 0 ≤ ∑ x, ∑ y, M x y * (a x * a y) := by
    have h := hM.dotProduct_mulVec_nonneg a
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum] at h
    convert h using 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have he (x y : X) : inner ℝ (pinnedGraph o e z x) (pinnedGraph o e z y) =
      a x * a y + inner ℝ (v x) (v y) := graph_inner e _ _
  simp_rw [he, mul_add, Finset.sum_add_distrib, hv]
  linarith

private theorem chartMass_eq {ι : Type} [Fintype ι] {n : ℕ} (hn : 0 < n) :
    chartMass ι n = Real.exp (-(Fintype.card ι : ℝ) * Real.log (locSphereArea n)) := by
  have h : 0 < locSphereArea n :=
    ENNReal.toReal_pos (sphere_measure_ne_zero hn) (measure_ne_top _ _)
  rw [chartMass, ENNReal.toReal_inv]
  change (locSphereArea n)⁻¹ ^ Fintype.card ι = _
  rw [← Real.exp_log (inv_pos.mpr h), ← Real.exp_nat_mul, Real.log_inv]
  congr 1
  ring

/-- The quadratic integral over a pinned small spherical cap, with the longitudinal energy
dropped. The bound retains the determinant and the trace error of the inverse minor. -/
theorem pinned_cap_integral {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (hn : 0 < n) (o : X) (e : Sph n) {M : Matrix X X ℝ}
    (hM : M.PosSemidef) (hA : (Bg.pinnedMatrix M o).PosDef) {b : ℝ} (hb : 0 < b)
    (hsmall : 4 * ((n - 1 : ℕ) : ℝ) * (Bg.pinnedMatrix M o)⁻¹.trace ≤ b) :
    let A := Bg.pinnedMatrix M o
    let f := fun q : Config (FreeSites o) n =>
      if ∀ x, ‖(q x : Amb n) - (e : Amb n)‖ ≤ 1 / 2 then
        ENNReal.ofReal (Real.exp (-b * (∑ x, ∑ y, M x y *
          inner ℝ (insertPin o e q x : Amb n) (insertPin o e q y : Amb n)) / 2))
      else 0
    (∫⁻ q, f q ∂productUnif (FreeSites o) n) ≤ ENNReal.ofReal (Real.exp (
      2 * ((n - 1 : ℕ) : ℝ) * A⁻¹.trace / b +
      ((n - 1 : ℕ) : ℝ) / 2 *
        ((Fintype.card (FreeSites o) : ℝ) * Real.log (2 * Real.pi / b) - Real.log A.det) -
      (Fintype.card (FreeSites o) : ℝ) * Real.log (locSphereArea n))) := by
  classical
  intro A f
  let ins (z : FreeSites o → Amb n) (x : X) := if h : x ≠ o then z ⟨x, h⟩ else (e : Amb n)
  let g (z : FreeSites o → Amb n) :=
    if ∀ x, ‖z x - (e : Amb n)‖ ≤ 1 / 2 then
      ENNReal.ofReal (Real.exp (-b * (∑ x, ∑ y, M x y * inner ℝ (ins z x) (ins z y)) / 2))
    else 0
  have hins (x : X) : Continuous (fun z => ins z x) := by
    by_cases h : x ≠ o
    · simpa [ins, h] using continuous_apply (⟨x, h⟩ : FreeSites o)
    · have hx : x = o := by simpa using h
      simpa [ins, hx] using (continuous_const (y := (e : Amb n)))
  have hg : Measurable g := by
    unfold g
    apply Measurable.ite
    · simpa only [Set.ofPred_forall] using (MeasurableSet.iInter fun x : FreeSites o =>
        measurableSet_le (f := fun z : FreeSites o → Amb n => ‖z x - (e : Amb n)‖)
          (by fun_prop) measurable_const (g := fun _ => (1 / 2 : ℝ)))
    · fun_prop
    · exact measurable_const
  have hhemi (q : Config (FreeSites o) n)
      (hq : ∃ x, inner ℝ (e : Amb n) (q x : Amb n) ≤ 0) :
      g (fun x => (q x : Amb n)) = 0 := by
    rcases hq with ⟨x, hx⟩
    unfold g
    split_ifs with h
    · have hh := h x
      have hp : ‖(q x : Amb n) - (e : Amb n)‖ ^ 2 < 2 := by
        nlinarith [norm_nonneg ((q x : Amb n) - (e : Amb n))]
      exact (not_lt_of_ge hx (graph_hemisphere_of_close hp)).elim
    · rfl
  have hf : f = fun q => g (fun x => (q x : Amb n)) := by
    funext q
    simp only [f, g, ins, insertPin, apply_dite (f := Subtype.val)]
  rw [hf, lintegral_graph_chart hn e hg hhemi]
  obtain ⟨hi, hbnd⟩ := tangent_gaussian_tilt e hA hb hsmall
  dsimp only at hi hbnd
  let F := fun z : PinnedField o e =>
    Real.exp ((∑ x, ‖z x‖ ^ 2) - b * (∑ x, ∑ y, A x y * inner ℝ (z x) (z y)) / 2)
  have hdom (z : PinnedField o e) :
      ENNReal.ofReal (∏ i, chartDensity e (z i)) * g (fun i => Bg.spinGraphChart e (z i)) ≤
        ENNReal.ofReal (F z) := by
    by_cases hs : ∀ x, ‖Bg.spinGraphChart e (z x) - (e : Amb n)‖ ≤ 1 / 2
    · have hsz (x : FreeSites o) : ‖z x‖ ≤ 1 / 2 := (graph_chord_lower e _).trans (hs x)
      have hprod : ∏ i, chartDensity e (z i) ≤ Real.exp (∑ i, ‖z i‖ ^ 2) := by
        rw [Real.exp_sum]
        exact Finset.prod_le_prod₀ (fun i _ => by unfold chartDensity; split <;> positivity)
          (fun i _ => chartDensity_le_exp e _ (hsz i))
      have hin (x : X) : ins (fun i => Bg.spinGraphChart e (z i)) x = pinnedGraph o e z x := by
        by_cases hx : x ≠ o
        · simp [ins, hx, pinnedGraph, extendTangent]
        · have hx' : x = o := by simpa using hx
          subst x
          simp [ins, pinnedGraph_pin]
      unfold g
      rw [ite_eq_left hs]
      simp_rw [hin]
      rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => chartDensity_nonneg e (z i))]
      dsimp only [F]
      rw [sub_eq_add_neg, Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul hprod (Real.exp_le_exp.mpr (by
        have hh := tangent_energy_le o e hM z
        change _ ≤ _ at hh
        linarith [mul_le_mul_of_nonneg_left hh hb.le])) (by positivity) (by positivity)
    · unfold g
      rw [ite_eq_right hs, mul_zero]
      exact bot_le
  refine (mul_le_mul_of_nonneg_left (lintegral_mono hdom) (by positivity)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => Real.exp_nonneg _)]
  rw [chartMass_eq hn, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left hbnd (Real.exp_nonneg _)).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

end SigmaModel.LocPinUpperAux
