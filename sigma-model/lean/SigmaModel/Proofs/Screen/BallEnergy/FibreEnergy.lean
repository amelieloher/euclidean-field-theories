module

public import SigmaModel.Proofs.Screen.BallEnergy.Energy
public import SigmaModel.Statements.Bg.Forms.Fibred
import SigmaModel.Proofs.Screen.BallEnergy.Rotation

/-!
# Integrable fibre energies for ScreenBallEnergy (L5804–L5808)

The continuous rotation field is bounded on the compact spin product. A uniform
mass bound and contraction of the minimal-pair projection control its energy.
-/

public section

namespace SigmaModel.ScreenBallEnergy

open MeasureTheory ProbabilityTheory FormCalc Bg
open scoped ENNReal

variable {ι : Type} [Fintype ι] {n : ℕ}

private theorem norm_cls_bound {ν : Measure (Config ι n)} [IsFiniteMeasure ν]
    {W : Config ι n → Idx ι n 1 → ℝ} (hW : Continuous W)
    {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (hν : ν Set.univ ≤ ENNReal.ofReal M)
    (hWB : ∀ q, ‖arr (W q)‖ ≤ B) : ‖cls ν W‖ ≤ √M * B := by
  have hLp : MemLp (fun q => arr (W q)) 2 ν :=
    (continuous_form_array hW).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold cls
  rw [dite_eq_left hLp]
  refine ((formSpace ℝ ν 1).norm_orthogonalProjectionOnto_apply_le _).trans ?_
  have h_norm := Lp.norm_le_of_ae_bound hB (f := hLp.toLp _)
    (by filter_upwards [hLp.coeFn_toLp] with q hq; rw [hq]; exact hWB q)
  refine h_norm.trans ?_
  have hm : (measureUnivNNReal ν : ℝ) ≤ M := by
    change (ν Set.univ).toReal ≤ M
    simpa only [ENNReal.toReal_ofReal hM] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hν
  rw [Real.sqrt_eq_rpow]
  norm_num only [ENNReal.toReal_ofNat, one_div]
  gcongr

private theorem minCost_le_norm_sq {ν : Measure (Config ι n)}
    (v : ι → ℝ) (U : FormSp ℝ ν 1) : minCost v U ≤ ‖U‖ ^ 2 := by
  have h := (extGraph ℝ ν v 1).norm_starProjection_apply_le (WithLp.toLp 2 (U, 0))
  unfold minCost minPair
  calc
    _ ≤ ‖WithLp.toLp 2 (U, (0 : FormSp ℝ ν 2))‖ ^ 2 := by gcongr
    _ = _ := by simp

/-- On a finite kernel with bounded mass, both rotation energies are integrable in the exterior. -/
theorem integrable_fibre_costs (H : SitePairBounds.Stmt) (HF : FibreLabelsMeasurable.Stmt)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (κ : Kernel Ω (Config ι n)) [IsFiniteKernel κ]
    {M : ℝ} (hM : 0 ≤ M) (hκ : ∀ η, κ η Set.univ ≤ ENNReal.ofReal M)
    (v : ι → ℝ) (W : Config ι n → Idx ι n 1 → ℝ) (hW : Continuous W) :
    let U := fun η => cls (κ η) W
    Integrable (fun η => minCost v (U η)) μ ∧
      ∀ S : Finset ι, Integrable (fun η => restrictedCost v S (U η)) μ := by
  intro U
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_form_array hW).continuousOn
  let L := (√M * max 0 B) ^ 2
  have hcost (η : Ω) : minCost v (U η) ≤ L := by
    refine (minCost_le_norm_sq v (U η)).trans ?_
    have h := norm_cls_bound hW hM (le_max_left 0 B) (hκ η)
      (fun q => (hB q (Set.mem_univ _)).trans (le_max_right 0 B))
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hlabels := HF ℝ ι n 0 Ω κ (fun _ => inferInstance) v
    (fun e => W e.2) (hW.measurable.comp measurable_snd)
  have hmeas (x : ι) : Measurable (fun η => labelCost v (U η) x) :=
    (hlabels x x).2.2.1.add (hlabels x x).2.2.2
  have hsum (S : Finset ι) : Measurable (fun η => restrictedCost v S (U η)) :=
    Finset.measurable_sum _ fun x _ => hmeas x
  have hmin : Measurable (fun η => minCost v (U η)) := by
    simpa only [restrictedCost_univ H] using hsum Finset.univ
  refine ⟨memLp_one_iff_integrable.mp (MemLp.of_bound hmin.aestronglyMeasurable L ?_),
    fun S => memLp_one_iff_integrable.mp (MemLp.of_bound (hsum S).aestronglyMeasurable L ?_)⟩
  · refine .of_forall fun η => ?_
    have h₀ : 0 ≤ minCost v (U η) := sq_nonneg _
    rw [Real.norm_of_nonneg h₀]
    exact hcost η
  · refine .of_forall fun η => ?_
    rw [Real.norm_of_nonneg (restrictedCost_nonneg H v S (U η))]
    exact (restrictedCost_le_minCost H v S (U η)).trans (hcost η)

end SigmaModel.ScreenBallEnergy
