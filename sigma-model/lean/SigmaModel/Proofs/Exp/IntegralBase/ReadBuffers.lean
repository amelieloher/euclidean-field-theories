module

public import SigmaModel.Proofs.Exp.IntegralBase.Wide
public import SigmaModel.Proofs.Exp.IntegralBase.ReadSets

/-! Regional readout buffers for SelectionIntegralBase, L1501–L1505. -/

public section

namespace SigmaModel.IntegralBase

open Classical in
theorem readSite_buffer {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (hM : X.g.side ≤ X.M)
    (C : Finset (StepLabel G G')) (B : Finset G') (x : G)
    (hx : x ∈ readSites X B C) :
    ∃ l ∈ C, wide X.g X.T' X.M 1 {X.T.blockOf X.g X.T' x} ⊆ X.supp l := by
  have hS : (0 : ℝ) < X.g.side := by exact_mod_cast hg.side_pos
  have hM' : (1 : ℝ) ≤ (X.M : ℝ) / X.g.side := by
    apply (le_div_iff₀ hS).mpr
    simpa using (show (X.g.side : ℝ) ≤ X.M by exact_mod_cast hM)
  rcases Finset.mem_union.mp hx with hx | hx
  · rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨_, hnear⟩ := Finset.mem_filter.mp hx
      obtain ⟨k, hk, hplace⟩ := near_mark_parent X hg hc hM (StepOn.patternOf C) x hnear
      obtain ⟨l, hl, hkl⟩ := Finset.mem_biUnion.mp hk
      have he : X.place (StepOn.markLabel k) = X.place l ∧ l.IsMark := by
        cases l <;> simp_all [StepLabel.marks, StepOn.markLabel, StepOn.place, StepLabel.IsMark]
      refine ⟨l, hl, ?_⟩
      rw [StepOn.supp, ite_eq_left he.2]
      rw [he.1] at hplace
      exact wide_chain X.g X.T' X.M (a := 30) (b := 1) (c := 50)
        (by simp only [one_mul, mul_div_assoc]; linarith) hplace
    · obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hl, ha⟩ := Finset.mem_filter.mp hl
      obtain ⟨_, hp⟩ := Finset.mem_filter.mp hxl
      have hn : ¬ l.IsMark := by cases l <;> simp_all [hasAttachment, StepLabel.IsMark]
      refine ⟨l, hl, ?_⟩
      rw [StepOn.supp, ite_eq_right hn]
      exact wide_chain X.g X.T' X.M (a := 10) (b := 1) (c := 20)
        (by simp only [one_mul, mul_div_assoc]; linarith) hp
  · obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.mp hx
    cases l <;> simp only [Finset.notMem_empty] at hxl
    case chart o =>
      obtain ⟨_, he, _⟩ := Finset.mem_filter.mp hxl
      refine ⟨.chart o, hl, ?_⟩
      rw [he, StepOn.supp, StepOn.place]
      simp only [StepLabel.IsMark]
      exact wide_mono X.g X.T' X.M (by norm_num) (by simp)

open Classical in
theorem readSite_good {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (hM : X.g.side ≤ X.M)
    (C : Finset (StepLabel G G')) (V : Config G' n)
    (hV : X.GoodOutput C V) :
    ∀ x ∈ readSites X (X.selections.support C) C,
      wide X.g X.T' X.M 1 {X.T.blockOf X.g X.T' x} ⊆ X.selections.support C ∧
      X.IsGood ⟨X.selections.support C, StepOn.patternOf C, V, fun y => X.parent V y⟩
        (wide X.g X.T' X.M 1 {X.T.blockOf X.g X.T' x}) := by
  intro x hx
  obtain ⟨l, hl, hsub⟩ := readSite_buffer X hg hc hM C (X.selections.support C) x hx
  refine ⟨fun y hy => Finset.mem_biUnion.mpr ⟨l, hl, hsub hy⟩, ?_⟩
  intro f hf hm
  apply hV l hl _ _ hm
  simp only [Periods.bondsIn, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    and_true] at hf ⊢
  exact ⟨hsub hf.1, hsub hf.2⟩

end SigmaModel.IntegralBase

