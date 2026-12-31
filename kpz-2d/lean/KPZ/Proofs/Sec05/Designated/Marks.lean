module

public import KPZ.Proofs.Sec05.Designated.Bridge
public import KPZ.Proofs.Sec05.Designated.Gaussian
import KPZ.Proofs.Sec05.Grid.Heat
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import KPZ.Proofs.Common.Lattice

/-!
# Averaging the Gaussian factor over the endpoint lifts

Averaging a factor from Step 3 of the proof of Proposition 5.10 first over the two
lifts and then over the positions gives the lifted-means integral
in Lemma 5.9, used in Step 3 of the proof of Proposition 5.10.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Designated

/-- Mean of the lift with the specified lattice shift. -/
@[expose] public noncomputable def liftCentre (s : ℝ) (z : Plane) {l : ℝ≥0∞}
    (β : lattice l) : Plane :=
  s⁻¹ • (z + β)

public theorem measurable_liftCentre (s : ℝ) {l : ℝ≥0∞} (β : lattice l) :
    Measurable (fun z => liftCentre s z β) := by
  unfold liftCentre
  fun_prop

/-- The factor retained for a designated incoming pair after the lifts
have been averaged. -/
@[expose] public noncomputable def mark (l : ℝ≥0∞) (T : ℝ) (z : Plane × Plane) : ℝ≥0∞ :=
  ∑' β : lattice l, liftWeight l (1 + T) z.1 β *
    ∑' γ : lattice l, liftWeight l (1 + T) z.2 γ *
      centreWeight l T (liftCentre (1 + T) z.1 β) (liftCentre (1 + T) z.2 γ)

public theorem measurable_mark (l : ℝ≥0∞) (T : ℝ) : Measurable (mark l T) := by
  let : Countable (lattice l) := KPZ.countable_lattice l
  let S := 1 + T
  have hm (β γ : lattice l) :
      Measurable (fun z : Plane × Plane =>
        centreWeight l T (liftCentre S z.1 β) (liftCentre S z.2 γ)) := by
    let F (z : Plane × Plane) := (liftCentre S z.1 β, liftCentre S z.2 γ)
    have h₁ : Measurable (fun z : Plane × Plane => liftCentre S z.1 β) := by
      change Measurable ((fun x => liftCentre S x β) ∘ Prod.fst)
      exact (measurable_liftCentre S β).comp measurable_fst
    have h₂ : Measurable (fun z : Plane × Plane => liftCentre S z.2 γ) := by
      change Measurable ((fun x => liftCentre S x γ) ∘ Prod.snd)
      exact (measurable_liftCentre S γ).comp measurable_snd
    have hF : Measurable F := h₁.prodMk h₂
    change Measurable ((fun p : Plane × Plane => centreWeight l T p.1 p.2) ∘ F)
    exact (measurable_centreWeight l T).comp hF
  unfold mark
  refine Measurable.tsum fun β => ((measurable_liftWeight l S β).comp measurable_fst).mul ?_
  exact Measurable.tsum fun γ => ((measurable_liftWeight l S γ).comp measurable_snd).mul (hm β γ)

public theorem mark_le_one {l : ℝ≥0∞} (hl : l.toReal ≠ 0) {T : ℝ} (hT : 0 < T)
    (z : Plane × Plane) : mark l T z ≤ 1 := by
  have hS : 0 < 1 + T := by positivity
  calc
    _ ≤ ∑' β : lattice l, liftWeight l (1 + T) z.1 β *
        ∑' γ : lattice l, liftWeight l (1 + T) z.2 γ := by
      apply ENNReal.tsum_le_tsum
      intro β
      apply mul_le_mul_right
      exact ENNReal.tsum_le_tsum fun γ =>
        (mul_le_mul_right (centreWeight_le_one l hT _ _) _).trans_eq (mul_one _)
    _ = _ := by simp only [tsum_liftWeight hl hS, mul_one]

/-- Tonelli's formula for one coordinate of the lifted-means law. -/
public theorem lintegral_liftedMeans {l : ℝ≥0∞} (s : ℝ) (A : Measure Plane) [IsFiniteMeasure A]
    {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂liftedMeans l s A) =
      ∫⁻ z, ∑' β : lattice l, liftWeight l s z β * f (liftCentre s z β) ∂A := by
  let : Countable (lattice l) := KPZ.countable_lattice l
  have hm (β : lattice l) : Measurable (fun z => liftWeight l s z β * f (liftCentre s z β)) :=
    (measurable_liftWeight l s β).mul (hf.comp (measurable_liftCentre s β))
  rw [liftedMeans, lintegral_sum_measure, lintegral_tsum (fun β => (hm β).aemeasurable)]
  apply tsum_congr
  intro β
  change (∫⁻ y, f y ∂((A.withDensity (fun z => liftWeight l s z β)).map
    (fun z => liftCentre s z β))) = _
  rw [lintegral_map hf (measurable_liftCentre s β)]
  have hg : Measurable (fun z => f (liftCentre s z β)) := hf.comp (measurable_liftCentre s β)
  exact lintegral_withDensity_eq_lintegral_mul A (measurable_liftWeight l s β) hg

private theorem measurable_centre_row (l : ℝ≥0∞) (T : ℝ) (m : Plane) :
    Measurable (centreWeight l T m) := by
  change Measurable ((fun p : Plane × Plane => centreWeight l T p.1 p.2) ∘ Prod.mk m)
  exact (measurable_centreWeight l T).comp measurable_prodMk_left

private theorem lintegral_mark_row {l : ℝ≥0∞} (T : ℝ) (A : Measure Plane) [IsFiniteMeasure A]
    (z : Plane) :
    (∫⁻ y, mark l T (z, y) ∂A) =
      ∑' β : lattice l, liftWeight l (1 + T) z β *
        ∫⁻ n, centreWeight l T (liftCentre (1 + T) z β) n ∂liftedMeans l (1 + T) A := by
  let : Countable (lattice l) := KPZ.countable_lattice l
  let S := 1 + T
  let G (m y : Plane) := ∑' γ : lattice l, liftWeight l S y γ *
    centreWeight l T m (liftCentre S y γ)
  have hG (m : Plane) : Measurable (G m) := by
    refine Measurable.tsum fun γ => (measurable_liftWeight l S γ).mul ?_
    change Measurable (centreWeight l T m ∘ fun y => liftCentre S y γ)
    exact (measurable_centre_row l T m).comp (measurable_liftCentre S γ)
  have hf (β : lattice l) :
      Measurable (fun y => liftWeight l S z β * G (liftCentre S z β) y) :=
    (hG _).const_mul _
  change (∫⁻ y, ∑' β : lattice l, liftWeight l S z β * G (liftCentre S z β) y ∂A) = _
  rw [lintegral_tsum (fun β => (hf β).aemeasurable)]
  apply tsum_congr
  intro β
  rw [lintegral_const_mul _ (hG _)]
  exact congrArg (liftWeight l S z β * ·)
    (lintegral_liftedMeans S A (measurable_centre_row l T (liftCentre S z β))).symm

public theorem lintegral_mark {l : ℝ≥0∞} (hL : 0 < l.toReal) {T : ℝ} (hT : 0 < T)
    (A : Measure Plane) [IsProbabilityMeasure A] :
    (∫⁻ z, mark l T z ∂A.prod A) =
      ∫⁻ m, ∫⁻ n, centreWeight l T m n ∂liftedMeans l (1 + T) A ∂liftedMeans l (1 + T) A := by
  let S := 1 + T
  let : IsProbabilityMeasure (liftedMeans l S A) :=
    grid_liftedMeans_probability hL (by dsimp only [S]; positivity) A
  have hM : Measurable (fun m => ∫⁻ n, centreWeight l T m n ∂liftedMeans l S A) :=
    (measurable_centreWeight l T).lintegral_prod_right
  rw [lintegral_prod _ (measurable_mark l T).aemeasurable, lintegral_liftedMeans S A hM]
  exact lintegral_congr (lintegral_mark_row T A)

end KPZ.Designated
