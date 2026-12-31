module

public import KPZ.Defs.Heights
public import KPZ.Statements.Transform
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Foundations.Maps.Torus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi
import KPZ.Proofs.Common.Cell

/-!
# The spatial average and the centring are continuous

For `0 < l < ∞`: the cell `cell l` has volume `l²` and lies in the ball of radius `l`; the
average `⟨h⟩ = l⁻² ∫_{cell l} h` is continuous on `C(ℝ², ℝ)` (dominated convergence, with the
bound `|h₀| + 1` on the compact ball for `h` in the open set of functions within `1` of `h₀`
there); so is `h ↦ h - ⟨h⟩`.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace KPZ.Foundations.Tools

theorem volume_cell {L : ℝ} (hL : 0 < L) : volume (cell (ENNReal.ofReal L)) = ENNReal.ofReal L ^ 2 := by
  have h1 : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ⁻¹' cell (ENNReal.ofReal L) =
      Set.pi univ fun _ : Fin 2 => Ioo (-(L / 2)) (L / 2) := by
    ext y
    simp only [mem_preimage, cell, mem_ofPred_eq, mem_pi, mem_univ, true_implies, mem_Ioo,
      MeasurableEquiv.coe_toLp]
    refine forall_congr' fun i => ?_
    rw [ENNReal.ofReal_lt_ofReal_iff hL, ← abs_lt]
    constructor <;> intro h <;> linarith [abs_nonneg (y i)]
  have h2 := (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
    (KPZ.Maps.measurableSet_cell (ENNReal.ofReal L)).nullMeasurableSet
  rw [← h2]
  change volume ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ⁻¹' cell (ENNReal.ofReal L)) = _
  rw [h1, volume_pi_pi]
  simp only [Real.volume_Ioo, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show L / 2 - -(L / 2) = L by ring]

/-- Finite cell volume is the square of the period. -/
theorem volume_cell_eq {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) :
    volume (cell l) = ENNReal.ofReal (l.toReal ^ 2) := by
  conv_lhs => rw [← ENNReal.ofReal_toReal hlt.ne]
  rw [volume_cell (ENNReal.toReal_pos hl.ne' hlt.ne),
    ENNReal.ofReal_pow ENNReal.toReal_nonneg]

theorem norm_torusRep_le {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) (z : Plane) :
    ‖torusRep l z‖ ≤ l.toReal := by
  have hL : 0 < l.toReal := ENNReal.toReal_pos hl.ne' hlt.ne
  refine KPZ.norm_le_side hL fun i => ?_
  simp only [torusRep, hL, ↓reduceDIte]
  have := toIcoMod_mem_Ico hL (-(l.toReal / 2)) (z i)
  rw [abs_le]
  constructor <;> linarith [this.1, this.2]

theorem integral_cell_continuous {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) :
    Continuous fun h : Height => ∫ x in cell l, h x := by
  rw [continuous_iff_continuousAt]
  intro h₀
  set K : Set Plane := closedBall 0 l.toReal with hK
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hsub := KPZ.cell_subset_ball hl hlt
  have hN : IsOpen {h : Height | MapsTo (h - h₀) K (Ioo (-1 : ℝ) 1)} :=
    (ContinuousMap.isOpen_setOfPred_mapsTo hKc isOpen_Ioo).preimage (continuous_id.sub continuous_const)
  have hmem : h₀ ∈ {h : Height | MapsTo (h - h₀) K (Ioo (-1 : ℝ) 1)} := by
    intro x _
    simp
  have hint : IntegrableOn (fun x => |h₀ x| + 1) (cell l) := by
    have : IntegrableOn (fun x => |h₀ x| + 1) K := by
      exact ContinuousOn.integrableOn_compact hKc (by fun_prop)
    exact this.mono_set hsub
  refine continuousAt_of_dominated (bound := fun x => |h₀ x| + 1) ?_ ?_ hint ?_
  · exact Filter.Eventually.of_forall fun h => h.continuous.aestronglyMeasurable
  · filter_upwards [hN.mem_nhds hmem] with h hh
    refine (ae_restrict_iff' (KPZ.Maps.measurableSet_cell l)).2 (Filter.Eventually.of_forall fun x hx => ?_)
    have := hh (hsub hx)
    simp only [ContinuousMap.coe_sub, Pi.sub_apply, mem_Ioo] at this
    rw [Real.norm_eq_abs]
    have h2 : |h x| ≤ |h₀ x| + |h x - h₀ x| := by
      calc |h x| = |h₀ x + (h x - h₀ x)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    linarith [abs_lt.2 this]
  · exact Filter.Eventually.of_forall fun x => (continuous_eval_const x).continuousAt

theorem continuous_cellMean {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) :
    Continuous fun h : Height => cellMean l h :=
  continuous_const.mul (integral_cell_continuous hl hlt)

theorem continuous_center {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) : Continuous (center l) :=
  continuous_id.sub ((ContinuousMap.continuous_const' (X := Plane) (Y := ℝ)).comp
    (continuous_cellMean hl hlt))

theorem apply_torusRep {l : ℝ≥0∞} {h : Height} (hp : IsPeriodic l h) (z : Plane) :
    h (torusRep l z) = h z := by
  have := hp _ (WeightAux.torusRep_sub_mem l z) z
  rwa [add_sub_cancel] at this

theorem bounded_of_periodic {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) {h : Height}
    (hp : IsPeriodic l h) : ∃ C : ℝ, ∀ x, |h x| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Plane) l.toReal).exists_bound_of_continuousOn
    h.continuous.continuousOn
  refine ⟨C, fun x => ?_⟩
  rw [← apply_torusRep hp x, ← Real.norm_eq_abs]
  exact hC _ (mem_closedBall_zero_iff.2 (norm_torusRep_le hl hlt x))

theorem cellMean_mem_Icc {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) {h : Height} {m M : ℝ}
    (hm : ∀ x, m ≤ h x) (hM : ∀ x, h x ≤ M) : cellMean l h ∈ Icc m M := by
  have hL : 0 < l.toReal := ENNReal.toReal_pos hl.ne' hlt.ne
  have hl' : l = ENNReal.ofReal l.toReal := (ENNReal.ofReal_toReal hlt.ne).symm
  have hvol : (volume (cell l)).toReal = l.toReal ^ 2 := by
    rw [hl', volume_cell hL, ENNReal.toReal_pow, ENNReal.toReal_ofReal hL.le]
  have hfin : volume (cell l) ≠ ⊤ := by
    rw [hl', volume_cell hL]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hint : IntegrableOn (fun x => h x) (cell l) :=
    (ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : Plane) l.toReal)
      h.continuous.continuousOn).mono_set (KPZ.cell_subset_ball hl hlt)
  have h1 : ∫ x in cell l, m = m * l.toReal ^ 2 := by
    rw [setIntegral_const, Measure.real, hvol, smul_eq_mul, mul_comm]
  have h2 : ∫ x in cell l, M = M * l.toReal ^ 2 := by
    rw [setIntegral_const, Measure.real, hvol, smul_eq_mul, mul_comm]
  have hlo : m * l.toReal ^ 2 ≤ ∫ x in cell l, h x := by
    rw [← h1]
    exact setIntegral_mono_on (integrableOn_const hfin) hint (KPZ.Maps.measurableSet_cell l)
      fun x _ => hm x
  have hhi : ∫ x in cell l, h x ≤ M * l.toReal ^ 2 := by
    rw [← h2]
    exact setIntegral_mono_on hint (integrableOn_const hfin) (KPZ.Maps.measurableSet_cell l)
      fun x _ => hM x
  have hpos : 0 < l.toReal ^ 2 := by positivity
  unfold cellMean
  constructor
  · rw [le_inv_mul_iff₀ hpos, mul_comm]; exact hlo
  · rw [inv_mul_le_iff₀ hpos, mul_comm]; exact hhi

theorem abs_center_le_osc {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) {h : Height}
    (hp : IsPeriodic l h) (x : Plane) : |center l h x| ≤ osc h := by
  obtain ⟨C, hC⟩ := bounded_of_periodic hl hlt hp
  have hba : BddAbove (range h) := ⟨C, by rintro _ ⟨y, rfl⟩; exact (abs_le.1 (hC y)).2⟩
  have hbb : BddBelow (range h) := ⟨-C, by rintro _ ⟨y, rfl⟩; exact (abs_le.1 (hC y)).1⟩
  have hm : ∀ y, sInf (range h) ≤ h y := fun y => csInf_le hbb ⟨y, rfl⟩
  have hM : ∀ y, h y ≤ sSup (range h) := fun y => le_csSup hba ⟨y, rfl⟩
  have hc := cellMean_mem_Icc hl hlt hm hM
  have : center l h x = h x - cellMean l h := rfl
  rw [this, abs_le]
  unfold osc
  constructor <;> linarith [hm x, hM x, hc.1, hc.2]

end KPZ.Foundations.Tools
