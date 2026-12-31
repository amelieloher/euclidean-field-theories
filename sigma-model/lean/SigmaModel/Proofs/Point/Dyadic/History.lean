module

public import SigmaModel.Proofs.Tools.History.Forward
public import SigmaModel.Defs.Spin.Divergence
public import SigmaModel.Proofs.Loc.History.Restriction

/-! Prefix restriction for forward averages and adjacent-level laws, L7631–L7636. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.PointDyadic

/-- Prefix extraction preserves an adjacent two-level marginal of the history. -/
theorem adjacent_preserving {n J i : ℕ} {X : TorusChain} {g : ℕ → StepGrid}
    {b : ℕ → ℝ} {β : ℝ} {A : ℕ → ℝ} (hn : 3 ≤ n) (hX : X.IsCompatible g J)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k) (hi : i < J) :
    MeasurePreserving (fun q : X.LocHistory J n =>
      (q ⟨i, by omega⟩, q ⟨i + 1, by omega⟩))
      (X.locHistoryLaw g b β J) (X.spinJoint g b β i) := by
  let r : X.LocHistory J n → X.LocHistory (i + 1) n :=
    fun q k => q (Fin.castLE (by omega) k)
  have hm : Measurable r := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  let a : X.LocHistory (i + 1) n → Config (X.Grp i) n × Config (X.Grp (i+1)) n :=
    fun q => (q ⟨i, by omega⟩, q ⟨i+1, by omega⟩)
  have ha : Measurable a := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hmap := LocHistoryRestriction.proof n hn g A b β J X hX hr (i+1) (by omega)
  refine ⟨ha.comp hm, ?_⟩
  change (X.locHistoryLaw g b β J).map (a ∘ r) = (X.locHistoryLaw g b β (i+1)).map a
  rw [← Measure.map_map ha hm, hmap]

/-- The forward mean of a test on a prefix agrees almost everywhere with the
forward mean of its pullback to a longer history. -/
theorem liftHat_prefix {n J j : ℕ} {X : TorusChain} {g : ℕ → StepGrid}
    {b : ℕ → ℝ} {β : ℝ} {A : ℕ → ℝ} (hn : 3 ≤ n) (hX : X.IsCompatible g J)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k) (hj : j ≤ J)
    (f : X.LocHistory j n → ℝ) (hf : Integrable f (X.locHistoryLaw g b β j)) :
    X.liftHat (J := J) g b (fun q => f (fun k => q (Fin.castLE (by omega) k))) =ᵐ[
        X.locMarginal g b β 0] X.liftHat g b f := by
  let r : X.LocHistory J n → X.LocHistory j n := fun q k => q (Fin.castLE (by omega) k)
  have hm : Measurable r := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hmap : (X.locHistoryLaw g b β J).map r = X.locHistoryLaw g b β j :=
    LocHistoryRestriction.proof n hn g A b β J X hX hr j hj
  have hpres : MeasurePreserving r _ _ := ⟨hm, hmap⟩
  have hfr : Integrable (f ∘ r) (X.locHistoryLaw g b β J) := hpres.integrable_comp_of_integrable hf
  obtain ⟨_, hI, hset⟩ := Tools.liftHat_integrable X g b A (by omega : 2 ≤ n) β hr _ hfr
  obtain ⟨_, hI', hset'⟩ := Tools.liftHat_integrable X g b A (by omega : 2 ≤ n) β
    (fun k hk => hr k (by omega)) f hf
  change X.liftHat g b (f ∘ r) =ᵐ[X.locMarginal g b β 0] X.liftHat g b f
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hI hI'
  intro S hS _
  rw [hset S hS, hset' S hS]
  have hS' : MeasurableSet ((fun q : X.LocHistory j n => q 0) ⁻¹' S) :=
    measurable_pi_apply _ hS
  have hfm : AEStronglyMeasurable (((fun q : X.LocHistory j n => q 0) ⁻¹' S).indicator f)
      ((X.locHistoryLaw g b β J).map r) := by
    rw [hmap]
    exact (hf.indicator hS').aestronglyMeasurable
  rw [← integral_indicator hS', ← hmap, integral_map hm.aemeasurable hfm]
  have hS'' : MeasurableSet ((fun q : X.LocHistory J n => q 0) ⁻¹' S) :=
    measurable_pi_apply _ hS
  rw [← integral_indicator hS'']
  congr 1

end SigmaModel.PointDyadic
