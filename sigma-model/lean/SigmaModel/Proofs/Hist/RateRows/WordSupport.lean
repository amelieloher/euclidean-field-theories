module

public import SigmaModel.Defs.Hist.Words

/-!
# History support and shape for HistoryRateRows (P2:L2022 and L2077)
-/

public section

open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryRateRows

variable {X Y B J : Type} [DecidableEq B]
  [Fintype J] [LinearOrder J] {n budget cap : ℕ} {block : X → B} {obsBlock : Y → B}
  {rules : J → MoveRule X Y B block obsBlock n}

/-- A history contains the patch of each failing label. -/
theorem history_sites_nonempty (hpatch : ∀ j, (rules j).patch.Nonempty)
    {g : Word rules (budget := budget)} (hg : g.IsHistory cap) : g.sites.Nonempty := by
  obtain ⟨j, hj⟩ := hg.2.1.1
  obtain ⟨x, hx⟩ := hpatch j
  refine ⟨x, Finset.mem_biUnion.mpr ⟨j, ?_, hx⟩⟩
  rw [hg.2.2.1]
  exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_insert_self _ _⟩

omit [Fintype J] [LinearOrder J] in
/-- A function of the word shape is measurable since it is constant on every mark fibre. -/
theorem measurable_word_shape {V : Type*} [MeasurableSpace V] (F : Shape J budget → V) :
    Measurable (fun g : Word rules (budget := budget) => F g.1) := by
  intro s hs
  rw [Sigma.instMeasurableSpace, MeasurableSpace.measurableSet_iInf]
  intro j
  change MeasurableSet ((fun _ : (j.1 → ℝ) × Marks rules j => F j) ⁻¹' s)
  exact measurable_const hs

end SigmaModel.HistoryRateRows
