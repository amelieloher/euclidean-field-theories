module

public import SigmaModel.Statements.Obs.Energy
public import SigmaModel.Proofs.Obs.Energy.Geometry
import Mathlib.Tactic.Linarith

/-! `OmittedRowsZero` (L1235–L1239). -/

public section

open scoped Matrix

namespace SigmaModel



open ObsEnergy in
/-- Rows close to the marks vanish on free sites. -/
theorem OmittedRowsZero.proof : OmittedRowsZero.Stmt := by
  intro g O c₀ s G G' _ _ T T' M m hg hT hO hr hs hM U ρ x hρ hx
  have hM' : (100 : ℝ) * (g.side + 2) ≤ M := by exact_mod_cast hM
  have hside : (0 : ℝ) ≤ g.side := Nat.cast_nonneg _
  -- a site joined to the row by a short lift is near the marks
  have key : ∀ (y : G) (z : Lattice), T.proj z = y - x →
      NearMarks g T T' m (5 * M / 2) y → euclNorm z ≤ M / 2 → False := by
    rintro y z hz ⟨a, ha, had⟩ hle
    exact hx ⟨a, ha, by linarith [dist_move T (markSite g T T' a) hz]⟩
  have hstep : ∀ μ, euclNorm (unitStep μ) = 1 := by
    intro μ; fin_cases μ <;> simp [euclNorm, unitStep]
  by_contra hne
  rcases ρ with ⟨i, e⟩ | Y
  · -- rows of the energy
    have hrow : ∀ f : EdgeOf G, (f = e ∨ U.root e f ≠ 0) → gradKer T.step f x ≠ 0 → False := by
      intro f hf hgr
      have h1 : ∃ z, T.proj z = e.1 - f.1 ∧ euclNorm z ≤ max s 0 := by
        rcases hf with rfl | hf
        · exact ⟨0, by simp, by simp [euclNorm]⟩
        · obtain ⟨z, hz, hz'⟩ := foldKernel_ne_zero hf
          refine ⟨T.lift e.1 - z.1, ?_, (hr _ _ hz').trans (le_max_left _ _)⟩
          rw [map_sub, T.proj_lift, ← hz]
      obtain ⟨z, hz, hzle⟩ := h1
      have hs' : max s 0 ≤ M / 4 := max_le (by linarith) (by positivity)
      rcases gradKer_ne_zero hgr with h2 | h2
      · exact key e.1 z (by rw [hz, h2]) hρ (by linarith)
      · refine key e.1 (z - unitStep f.2) ?_ hρ ?_
        · rw [map_sub, hz, h2]; simp only [Periods.step]; abel
        · have := euclNorm_add_le z (-unitStep f.2)
          rw [euclNorm_neg, hstep, ← sub_eq_add_neg] at this
          linarith
    simp only [Sum.elim_inl, rowKer] at hne
    split_ifs at hne with hi
    · exact hrow e (Or.inl rfl) (right_ne_zero_of_mul hne)
    · refine hne ((tsum_congr fun f => ?_).trans tsum_zero)
      by_contra hf
      exact hrow f (Or.inr (left_ne_zero_of_mul hf)) (right_ne_zero_of_mul hf)
  · -- averages
    simp only [Sum.elim_inr, neg_ne_zero] at hne hρ
    have hne' : foldKernel T'.lift T.proj O.avg Y x ≠ 0 := hne
    obtain ⟨z, hz, hz'⟩ := foldKernel_ne_zero hne'
    rw [hO] at hz'
    have h0 : g.index (z - g.mat *ᵥ T'.lift Y) = 0 := by
      by_contra h
      refine hz' ?_
      unfold StepGrid.avg StepGrid.weight StepGrid.rawWeight
      rw [ite_eq_right h, zero_div]
    refine key (T.blockBase g T' Y) (-(z - g.mat *ᵥ T'.lift Y)) ?_ hρ ?_
    · rw [map_neg, map_sub, hz]; simp [Periods.blockBase, Periods.siteOf]
    · rw [euclNorm_neg]
      linarith [block_diameter hg h0]

end SigmaModel
