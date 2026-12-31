module

public import SigmaModel.Proofs.Cal.Trace.Readout
public import SigmaModel.Statements.Cal.Cancel

/-!
# Conditioning along the first site's ancestors, P2:L5153–5156
-/

public section

namespace SigmaModel.CalTrace

open MeasureTheory ProbabilityTheory Compact Stiff Cal Bg

noncomputable section

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Rules} {E : Reference D true}
  {l : ℕ}

/-- The conditional test on the designated line, extended by zero to other sites. -/
@[expose] def alongLine (E : Reference D true) (i : Fin (s.J+1)) (x : s.LevelSite true i)
    (f : Level s true 0 → Tensor s.n l) : TensorTests s l :=
  fun k y V => if y = Cal.ancestor s true i k x then ∫ z, f z.q ∂E.givenV k V else 0

theorem alongLine_measurable (i k : Fin (s.J+1)) (x : s.LevelSite true i)
    (y : s.LevelSite true k) {f : Level s true 0 → Tensor s.n l} (hf : Continuous f) :
    Measurable (alongLine E i x f k y) := by
  unfold alongLine
  split
  · exact (StronglyMeasurable.integral_kernel
      (hf.stronglyMeasurable.comp_measurable measurable_fst.fst)).measurable
  · exact measurable_const

private theorem index_eq_ancestor_step (k : Fin s.J) (x : s.LevelSite true k.castSucc) :
    (s.grid hs true k).index x = Cal.ancestor s true k.castSucc k.succ x := by
  rw [CalScalarBump.anc_succ hs k le_rfl, CalScalarBump.anc_self hs]

/-- The distinguished child connects consecutive ancestors. A parent off the
line uses any child in its own block, which also lies off the line. -/
theorem exists_line_children (i : Fin (s.J+1)) (x : s.LevelSite true i) :
    ∃ child : ∀ k : Fin s.J, s.LevelSite true k.succ → s.LevelSite true k.castSucc,
      (∀ k y, (s.grid hs true k).index (child k y) = y) ∧
      ∀ k : Fin s.J, i ≤ k.castSucc →
        child k (Cal.ancestor s true i k.succ x) = Cal.ancestor s true i k.castSucc x := by
  classical
  have hfun : ∀ (k : Fin s.J) (y : s.LevelSite true k.succ),
      ∃ z : s.LevelSite true k.castSucc, (s.grid hs true k).index z = y := by
    intro k y
    obtain ⟨z, hz⟩ := CalEntropyJoint.ancestor_surjective hs (Fin.castSucc_le_succ k) y
    exact ⟨z, (index_eq_ancestor_step k z).trans hz⟩
  choose child hc using hfun
  let child' (k : Fin s.J) (y : s.LevelSite true k.succ) : s.LevelSite true k.castSucc :=
    if i ≤ k.castSucc ∧ y = Cal.ancestor s true i k.succ x then Cal.ancestor s true i k.castSucc x
    else child k y
  refine ⟨child', ?_, ?_⟩
  · intro k y
    unfold child'
    split
    · rename_i h
      rw [h.2, CalScalarBump.anc_succ hs k h.1]
    · exact hc k y
  · intro k hk
    simp [child', hk]

theorem alongLine_propagation (hE : E.Valid r) {i w : Fin (s.J+1)}
    (x : s.LevelSite true i) {f : Level s true 0 → Tensor s.n l} (hf : Continuous f)
    {child : ∀ k : Fin s.J, s.LevelSite true k.succ → s.LevelSite true k.castSucc}
    (hc : ∀ k y, (s.grid hs true k).index (child k y) = y)
    (ha : ∀ k : Fin s.J, i ≤ k.castSucc →
        child k (Cal.ancestor s true i k.succ x) = Cal.ancestor s true i k.castSucc x) :
    TestPropagation r E none child l i w (alongLine E i x f) := by
  refine ⟨fun _ => hc, by simp, ?_⟩
  intro k hik _ y V hV
  have he : child k y = Cal.ancestor s true i k.castSucc x ↔
      y = Cal.ancestor s true i k.succ x := by
    constructor
    · intro he
      rw [CalScalarBump.anc_succ hs k hik, ← he, hc]
    · rintro rfl
      exact ha k hik
  by_cases hy : y = Cal.ancestor s true i k.succ x
  · subst y
    simp only [alongLine, ite_true, ha k hik]
    exact integral_micro_step hE k hV hf
  · have hh := he.not.mpr hy
    simp only [alongLine, hy, hh, ite_false, integral_zero]

end
end SigmaModel.CalTrace
