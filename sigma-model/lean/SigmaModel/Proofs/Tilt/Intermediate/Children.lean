module

public import SigmaModel.Proofs.Tilt.PathBoxes.Children
public import SigmaModel.Proofs.Tilt.PathTranslates.Main
public import SigmaModel.Proofs.Compact.Margins.Grid
public import SigmaModel.Proofs.Compact.LocalCentres.RegularGrid

/-!
# Common children of translated anchors (P2:L5622, P2:L5661)
The children can be indexed by a finite list of plane offsets with the same weights
for every anchor, including windows that wrap round the period.
-/

public section

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltIntermediate

open TiltPathTranslates

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs}

/-- Read a plane offset at the depth associated to a forward level. -/
@[expose] noncomputable def placeAt (k : Fin (s.J+1)) (x : s.LevelSite true (Fin.last s.J))
    (a : Site 0 0) : s.LevelSite true k :=
  placed s.L (s.J-k.val) x a

/-- The offsets and weights of all children of a translated block. -/
theorem aligned_children {r : Cal.Rules} (hCI : r.ChainInput D) (hL : 10 ≤ s.L)
    (hφ : IsBump r.φ) (l : Fin s.J) (i d : ℕ) (hi : i ≤ s.J-l.succ.val)
    (x₀ : s.LevelSite true (Fin.last s.J)) (a : Site 0 0)
    (ha : a ∈ offsetBox (pathRadius s.L 0 0 d i (s.J-l.succ.val))) :
    ∃ (m : ℕ) (b : Fin m → Site 0 0) (w : Fin m → ℝ≥0∞),
      (∀ j, b j ∈ offsetBox (pathRadius s.L 0 0 d i (s.J-l.castSucc.val))) ∧
      (∑ j, w j) ≤ 1 ∧
      (∀ x j, (s.grid hs true l).index (placeAt l.castSucc x (b j)) = placeAt l.succ x a) ∧
      (∀ x (f : s.LevelSite true l.castSucc → ℝ≥0∞),
        (∑ z ∈ (s.grid hs true l).block (placeAt l.succ x a),
          ENNReal.ofReal ((s.grid hs true l).Q r.φ (placeAt l.succ x a) z) * f z) =
        ∑ j, w j * f (placeAt l.castSucc x (b j))) := by
  classical
  let g := s.grid hs true l
  let y : g.Y := placeAt l.succ x₀ a
  let V := g.block y
  have hleg := (hCI.2.2.2.2.2.2.2.2.1 true l).1
  have hstep := (hCI.2.2.2.2.2.2.1 true).2.2.1
  have hobs (k : Fin s.J) : (D.steps true k).data.block = (s.grid hs true k).index ∧
      (D.steps true k).data.obsBlock = id := ⟨(hstep k).2.2.1.1, (hstep k).2.2.1.2.1⟩
  have hsym : D.Symmetries := hCI.2.2.2.2.2.2.2.2.2.2.1
  let fineShift (x : s.LevelSite true (Fin.last s.J)) : g.X :=
    levelShift s l.castSucc (x-x₀)
  let coarseShift (x : s.LevelSite true (Fin.last s.J)) : g.Y :=
    levelShift s l.succ (x-x₀)
  have hind (z : g.X) (x : s.LevelSite true (Fin.last s.J)) :
      g.index (z + fineShift x) =
        g.index z + coarseShift x :=
    ((exists_label hsym hobs l (x-x₀)).choose_spec).2 z
  have hshift (x : s.LevelSite true (Fin.last s.J)) :
      y + coarseShift x = placeAt l.succ x a := placed_eq_add hs _ _ _ _
  have hblock (x : s.LevelSite true (Fin.last s.J)) (z : g.X) :
      z + fineShift x ∈ g.block (placeAt l.succ x a) ↔ z ∈ V := by
    simp only [Grid.block, Finset.mem_filter, Finset.mem_univ, true_and, V, hind, ← hshift,
      add_left_inj]
  have hb (u : V) : ∃ a' ∈ offsetBox (pathRadius s.L 0 0 d i (s.J-l.castSucc.val)),
      u.val = placeAt l.castSucc x₀ a' := by
    have hu : g.index u.val = y := by
      simpa only [V, Grid.block, Finset.mem_filter, Finset.mem_univ, true_and] using u.property
    refine Tilt.PathBoxes.child_mem_pathBox s hs 0 0 d i x₀ l hi y ⟨a, ha, rfl⟩ u.val ?_
    change siteDist (g.index u.val) y ≤ _
    simp [hu, siteDist]
  choose b hb hval using hb
  let e : Fin V.card ≃ V := V.equivFin.symm
  have hval' (x : s.LevelSite true (Fin.last s.J)) (j : Fin V.card) :
      (e j).val + fineShift x = placeAt l.castSucc x (b (e j)) :=
    (congrArg (· + fineShift x) (hval (e j))).trans
      (placed_eq_add hs _ _ _ _)
  let w := fun j : Fin V.card => ENNReal.ofReal (g.Q r.φ y (e j).val)
  refine ⟨V.card, b ∘ e, w, fun j => hb (e j), ?_, ?_, ?_⟩
  · have hL' : 10 ≤ g.L := hL
    change (∑ j, ENNReal.ofReal (g.Q r.φ y (e j).val)) ≤ 1
    rw [e.sum_comp (fun u : V => ENNReal.ofReal (g.Q r.φ y u.val)),
      Finset.sum_coe_sort (f := fun u : g.X => ENNReal.ofReal (g.Q r.φ y u))]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => CompactMargins.Q_nonneg g hφ y z)]
    have hle : ∑ z ∈ V, g.Q r.φ y z ≤ 1 := by
      rw [← CompactMargins.Q_sum g hleg hL' hφ y]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun z _ _ => CompactMargins.Q_nonneg g hφ y z)
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hle
  · intro x j
    change g.index (placeAt l.castSucc x (b (e j))) = placeAt l.succ x a
    have hu : g.index (e j).val = y := by
      simpa only [V, Grid.block, Finset.mem_filter, Finset.mem_univ, true_and] using (e j).property
    rw [← hval' x j, hind, hu, hshift]
  · intro x f
    have hr : g.remainder = 0 := Nat.sub_eq_zero_of_le (Tilt.PathBoxes.sideAt_step s l).le
    let shift : Equiv.Perm g.X := Equiv.addRight (fineShift x)
    have hmap : V.map shift.toEmbedding = g.block (placeAt l.succ x a) := by
      ext z
      rw [Finset.mem_map_equiv]
      exact (hblock x (shift.symm z)).symm.trans (by
        change shift (shift.symm z) ∈ _ ↔ _
        rw [Equiv.apply_symm_apply])
    change (∑ z ∈ g.block (placeAt l.succ x a),
      ENNReal.ofReal (g.Q r.φ (placeAt l.succ x a) z) * f z) =
      ∑ j, ENNReal.ofReal (g.Q r.φ y (e j).val) * f (placeAt l.castSucc x (b (e j)))
    rw [← hmap, Finset.sum_map, ← Finset.sum_coe_sort]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ENNReal.ofReal (g.Q r.φ (placeAt l.succ x a)
      ((e j).val + fineShift x)) * f
        ((e j).val + fineShift x) = _
    have hQ := congrFun (congrFun (CompactLocalCentres.regular_Q_translate g r.φ hleg hr
      (coarseShift x)) y) (e j).val
    have hF : (((s.L * (coarseShift x).1.val : ℕ) : ZMod g.fine),
        ((s.L * (coarseShift x).2.val : ℕ) : ZMod g.fine)) = fineShift x :=
      fine_levelShift hs l (x-x₀)
    change g.Q r.φ (y + coarseShift x) ((e j).val +
      (((s.L * (coarseShift x).1.val : ℕ) : ZMod g.fine),
        ((s.L * (coarseShift x).2.val : ℕ) : ZMod g.fine))) = g.Q r.φ y (e j).val at hQ
    rw [hF] at hQ
    rw [← hshift, hQ, hval']

end SigmaModel.TiltIntermediate
