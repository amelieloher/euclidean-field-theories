module

public import SigmaModel.Statements.Hist.DataFacts
public import SigmaModel.Proofs.Hist.Areas.PatchJacobian
public import SigmaModel.Proofs.Hist.Areas.ProductArea

/-!
# `HistoryRuleAreas` (P2:L1724, L1839–1845)

Area changes and patch locality for marked history rules and fractional paths.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryRuleAreas

variable {X Y K : Type} [Fintype X] [Fintype Y] [DecidableEq K] {n : ℕ}
variable {block : X → K} {obs : Y → K} {C : ℝ}

private theorem rule_radial_smooth (j : MoveRule X Y K block obs n) (hj : j.SmoothMaps C)
    (mark : j.Mark) :
    ContDiffOn ℝ 1 (radialMap (stateMap (j.map mark))) (ambientChart Set.univ) ∧
    ContDiffOn ℝ 1 (radialMap (stateMap (j.map mark).symm)) (ambientChart Set.univ) := by
  obtain ⟨hF, hFinv, -⟩ := hj.1 mark
  exact ⟨contDiffOn_radialMap_of_normalized (hF.1.of_le (by simp)),
    contDiffOn_radialMap_of_normalized (hFinv.1.of_le (by simp))⟩

omit [Fintype X] [Fintype Y] in
private theorem rule_patch_action (j : MoveRule X Y K block obs n) (hj : j.Local)
    (mark : j.Mark) :
    let A : Set (X ⊕ Y) := {i | Sum.elim block obs i ∈ j.patch}
    let F := stateEquiv (j.map mark)
    (∀ q i, i ∉ A → F q i = q i) ∧
      (∀ q r, (∀ i ∈ A, q i = r i) → ∀ i ∈ A, F q i = F r i) := by
  intro A F
  have hfix (q : Config (X ⊕ Y) n) (i : X ⊕ Y)
      (hi : Sum.elim block obs i ∉ j.moving) : F q i = q i := by
    rw [stateEquiv_apply]
    cases i with
    | inl x => exact hj.2.1 (splitState q) mark x hi
    | inr y => exact hj.2.2.1 (splitState q) mark y hi
  refine ⟨fun q i hi => hfix q i (fun h => hi (hj.1 h)), ?_⟩
  intro q r hagree i hi
  by_cases hmove : Sum.elim block obs i ∈ j.moving
  · have hlocal := hj.2.2.2 (splitState q) (splitState r)
      (fun x hx => hagree (.inl x) hx) (fun y hy => hagree (.inr y) hy)
    rw [stateEquiv_apply, stateEquiv_apply]
    cases i with
    | inl x => exact hlocal.2.2.1 mark x hmove
    | inr y => exact hlocal.2.2.2 mark y hmove
  · rw [hfix q i hmove, hfix r i hmove, hagree i hi]

private theorem rule_invJac_local (j : MoveRule X Y K block obs n)
    (hl : j.Local) (hs : j.SmoothMaps C) (mark : j.Mark) {q r : Config (X ⊕ Y) n}
    (hagree : ∀ i, Sum.elim block obs i ∈ j.patch → q i = r i) :
    areaJac (stateMap (j.map mark).symm) q = areaJac (stateMap (j.map mark).symm) r := by
  let A : Set (X ⊕ Y) := {i | Sum.elim block obs i ∈ j.patch}
  let F := stateEquiv (j.map mark)
  obtain ⟨hfix, hlocal⟩ := rule_patch_action j hl mark
  obtain ⟨hfix', hlocal'⟩ := symm_preserves_patch A F hfix hlocal
  have he : (F.symm : Config (X ⊕ Y) n → Config (X ⊕ Y) n) =
      stateMap (j.map mark).symm := funext (stateEquiv_symm_apply (j.map mark))
  have hrad : ContDiffOn ℝ 1 (radialMap F.symm) (ambientChart Set.univ) := by
    rw [he]
    exact (rule_radial_smooth j hs mark).2
  rw [← he]
  exact areaJac_eq_of_agree A F.symm hfix' hlocal'
    ((contDiffAt_radial hrad q).differentiableAt (by simp))
    ((contDiffAt_radial hrad r).differentiableAt (by simp)) hagree

private theorem rule_path_area (hn : 3 ≤ n) (j : MoveRule X Y K block obs n)
    (hj : j.PathMaps C) (mark : j.Mark) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (E : Config X n × Config Y n ≃ Config X n × Config Y n)
    (hE : ∀ r, E r = j.path mark s r) :
    let μ := (productUnif X n).prod (productUnif Y n)
    let J := fun r => areaJac (stateMap E.symm) (joinState r)
    μ.map E = μ.withDensity (fun r => ENNReal.ofReal (J r)) ∧
      ∀ r, 0 < J r ∧ J r ≤ C := by
  obtain ⟨f, g, hfg, -, -, hF, hFinv, hbound⟩ := hj.2.1 mark s hs hs'
  have heq : E = triangular f g := Equiv.ext fun r => (hE r).trans (hfg r).1
  rw [heq]
  obtain ⟨-, hmap, hpos⟩ := product_area_change hn (triangular f g)
    (hF.of_le (by simp)) (hFinv.of_le (by simp))
  exact ⟨hmap, fun r => ⟨hpos r, hbound (joinState r)⟩⟩

end SigmaModel.HistoryRuleAreas

namespace SigmaModel

open HistoryRuleAreas

theorem HistoryRuleAreas.proof : HistoryRuleAreas.Stmt := by
  intro n hn R _ _ X Y J _ _ _ _ _ _ d C _ hrules hpaths hpathEquiv
  refine ⟨?_, ?_, ?_⟩
  · intro j mark
    have hs := (hrules j).2.2
    obtain ⟨hF, hFinv⟩ := rule_radial_smooth (d.rules j) hs mark
    obtain ⟨hm, hmap, hpos⟩ := product_area_change hn ((d.rules j).map mark) hF hFinv
    obtain ⟨-, -, hbound⟩ := hs.1 mark
    exact ⟨hm, hmap, fun r => ⟨hpos r, (hbound (joinState r)).2.2.2⟩⟩
  · intro j mark r r' hagree
    exact rule_invJac_local (d.rules j) (hrules j).2.1 (hrules j).2.2 mark hagree
  · intro hEnabled j mark s hs hs'
    exact rule_path_area hn (d.rules j) (hpaths hEnabled j) mark hs hs'
      (d.pathEquiv j mark s) (hpathEquiv hEnabled j mark s hs hs')

end SigmaModel
