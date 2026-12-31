module

public import SigmaModel.Proofs.Obs.Loads.Distance

/-! Projection of supports and rotation tests for FoldTermBound (L1885–L1893). -/

public section

namespace SigmaModel

open scoped Classical

variable {G : Type} [AddCommGroup G] (T : Periods G)

/-- Projection commutes with the two endpoints of every bond. -/
theorem Periods.diff_pullback {n : ℕ} (q : Config G n) (e : EdgeOf Lattice) :
    Periods.plane.diff (fun x => q (T.proj x)) e = T.diff q (T.projEdge e) := by
  simp [Periods.diff, Periods.tip, Periods.step, Periods.plane, Periods.projEdge]

/-- The read set of a projected graph is the projection of its read set. -/
theorem Periods.sites_projEdge (E : Finset (EdgeOf Lattice)) :
    T.sites (E.image T.projEdge) = (Periods.plane.sites E).image T.proj := by
  simp only [Periods.sites, Finset.image_union, Finset.image_image]
  congr 1
  congr 1
  funext e
  simp [Periods.tip, Periods.step, Periods.plane, Periods.projEdge]

/-- A projected connected support is connected, even when sites coincide. -/
theorem Periods.connected_image {P : Finset Lattice} (hP : Periods.plane.Connected P) :
    T.Connected (P.image T.proj) := by
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  have h := hP a ha b hb
  clear hb hy
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail c d _ hcd ih =>
    apply ih.tail
    refine ⟨Finset.mem_image_of_mem T.proj hcd.1, ?_⟩
    obtain ⟨μ, hμ⟩ := hcd.2
    refine ⟨μ, hμ.imp ?_ ?_⟩
    · intro he
      simp [Periods.step, Periods.plane, he]
    · intro he
      simp [Periods.step, Periods.plane, he]

/-- Graph distance decreases under projection. -/
theorem Periods.graphDist_proj_le (x y : Lattice) :
    T.graphDist (T.proj x) (T.proj y) ≤ Periods.plane.graphDist x y := by
  obtain ⟨z, hz, hd⟩ := ObsLoads.graphDist_witness Periods.plane x y
  change z = y - x at hz
  rw [← hd, hz]
  exact ObsLoads.graphDist_le T (map_sub T.proj y x)

/-- Rotation jets of a plane term dominate the jets of its periodic pullback. -/
theorem Periods.jetLe_pullback {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}
    {u N : ℝ} {o : Lattice} {E : Finset (EdgeOf Lattice)}
    {f : Config Lattice n → 𝕜} (hu : 0 ≤ u)
    (h : Periods.plane.JetLe r u o E f N) :
    T.JetLe r u (T.proj o) (E.image T.projEdge) (fun q => f (fun x => q (T.proj x))) N := by
  obtain ⟨a, ha, hb⟩ := h
  refine ⟨a, ha, ?_⟩
  intro m hm q hq A hA
  apply hb m hm (fun x => q (T.proj x)) ?_ (fun j x => A j (T.proj x)) ?_
  · intro e he
    rw [T.diff_pullback]
    exact hq _ (Finset.mem_image_of_mem _ he)
  · intro j x v
    refine (hA j (T.proj x) v).trans ?_
    gcongr
    exact_mod_cast T.graphDist_proj_le x o

end SigmaModel
