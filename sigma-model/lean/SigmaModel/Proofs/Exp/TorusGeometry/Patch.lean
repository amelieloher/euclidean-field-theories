module

public import SigmaModel.Proofs.Tools.Place.Stencil
public import SigmaModel.Proofs.Obs.Loads.Distance

/-!
# Lifting small patches and their blocks (L1055, L1471, L2112)

The inverse on a small coarse support extends to all fine sites in its parent blocks.
-/

public section

open scoped Classical Matrix

namespace SigmaModel.TorusGeometry

open ObsLoads

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

theorem small_diameter {w : ℝ} {P : Finset Lattice} (h : IsSmallSet w P)
    {x y : Lattice} (hx : x ∈ P) (hy : y ∈ P) : euclNorm (x - y) ≤ w / 2 := by
  obtain ⟨c, hc⟩ := h
  have ht := euclNorm_add_le (x - c) (-(y - c))
  rw [euclNorm_neg, show x - c + -(y - c) = x - y by abel] at ht
  linarith [hc x hx, hc y hy]

/-- A lift one unit away from the patch agrees with the inverse whenever its image is in it. -/
theorem small_neighbour {T : Periods G} {w : ℝ} {P : Finset Lattice}
    (hw : 2 < w) (hT : T.Long w) (hP : IsSmallSet w P)
    {a b z : Lattice} (ha : a ∈ P) (hb : b ∈ P)
    (hz : euclNorm (z - a) ≤ 1) (hp : T.proj z = T.proj b) : z = b := by
  by_contra hn
  have h := hT (z - b) (sub_ne_zero.mpr hn) (by rw [map_sub, hp, sub_self])
  rw [show z - b = (z - a) + (a - b) by abel] at h
  linarith [euclNorm_add_le (z - a) (a - b), small_diameter hP ha hb]

/-- Coarse and fine lifts on a common small patch. -/
structure Patch (g : StepGrid) (T : Periods G) (U : Periods G')
    (P : Finset Lattice) : Prop where
  grid : g.IsLawful
  coarse : T.IsCoarse g U
  small : ∃ w : ℝ, 2 < w ∧ U.Long w ∧ IsSmallSet w P

variable {g : StepGrid} {T : Periods G} {U : Periods G'} {P : Finset Lattice}

theorem Patch.coarse_inj (h : Patch g T U P) : Set.InjOn U.proj (P : Set Lattice) := by
  obtain ⟨w, hw, hU, hP⟩ := h.small
  intro x hx y hy he
  exact small_neighbour hw hU hP hx hy (by simp [euclNorm]) he

theorem Patch.fine_inj (h : Patch g T U P) :
    Set.InjOn T.proj {x | g.index x ∈ P} := by
  intro x hx y hy he
  have hp : T.proj (x - y) = 0 := by rw [map_sub, he, sub_self]
  obtain ⟨z, hz, heq⟩ := (h.coarse _).mp hp
  have hxy : x = y + g.mat *ᵥ z := by rw [← heq]; abel
  have hi : g.index x = g.index y := h.coarse_inj hx hy (by
    rw [hxy, h.grid.index_add, map_add, hz, add_zero])
  rw [hxy, h.grid.index_add] at hi
  have : z = 0 := by simpa using hi
  simpa [this] using hxy

/-- The inverse chooses the representative in the patch if there is one. -/
@[expose] noncomputable def coarseLift (U : Periods G') (P : Finset Lattice) (o : G') : Lattice :=
  if h : ∃ x ∈ P, U.proj x = o then h.choose else U.lift o

theorem coarseLift_proj (o : G') : U.proj (coarseLift U P o) = o := by
  unfold coarseLift
  split
  · rename_i h
    exact h.choose_spec.2
  · exact U.proj_lift o

theorem coarseLift_mem {o : G'} (ho : o ∈ P.image U.proj) : coarseLift U P o ∈ P := by
  have he := Finset.mem_image.mp ho
  unfold coarseLift
  rw [dite_eq_left he]
  exact he.choose_spec.1

/-- The fine lift keeps the block offset and changes only the parent representative. -/
@[expose] noncomputable def fineLift (g : StepGrid) (T : Periods G) (U : Periods G')
    (P : Finset Lattice) (x : G) : Lattice :=
  T.lift x + g.mat *ᵥ (coarseLift U P (T.blockOf g U x) - g.index (T.lift x))

theorem Patch.fineLift_proj (h : Patch g T U P) (x : G) :
    T.proj (fineLift g T U P x) = x := by
  unfold fineLift
  rw [map_add, T.proj_lift, (h.coarse _).mpr ⟨_, ?_, rfl⟩, add_zero]
  rw [map_sub, coarseLift_proj]
  exact sub_self _

theorem Patch.fineLift_index (h : Patch g T U P) (x : G) :
    g.index (fineLift g T U P x) = coarseLift U P (T.blockOf g U x) := by
  rw [fineLift, h.grid.index_add]
  abel

theorem Patch.coarseLift_step (h : Patch g T U P) (o : G') (i : Fin 2)
    (ho : o ∈ P.image U.proj) (ht : o + U.step i ∈ P.image U.proj) :
    coarseLift U P o + unitStep i = coarseLift U P (o + U.step i) := by
  obtain ⟨w, hw, hU, hP⟩ := h.small
  apply small_neighbour hw hU hP (coarseLift_mem ho) (coarseLift_mem ht)
  · rw [add_sub_cancel_left]
    exact (euclNorm_le_stepNorm _).trans (by rw [stepNorm_unit, Nat.cast_one])
  · simp [coarseLift_proj, Periods.step]

theorem Patch.fineLift_step (h : Patch g T U P) (x : G) (i : Fin 2)
    (hx : T.blockOf g U x ∈ P.image U.proj)
    (hy : T.blockOf g U (x + T.step i) ∈ P.image U.proj) :
    fineLift g T U P x + unitStep i = fineLift g T U P (x + T.step i) := by
  let a := fineLift g T U P x
  let b := fineLift g T U P (x + T.step i)
  have hp : T.proj (a + unitStep i) = T.proj b := by
    simp [a, b, h.fineLift_proj, Periods.step]
  have ha : g.index a ∈ P := by
    change g.index (fineLift g T U P x) ∈ P
    rw [h.fineLift_index]
    exact coarseLift_mem hx
  have hb : g.index b ∈ P := by
    change g.index (fineLift g T U P (x + T.step i)) ∈ P
    rw [h.fineLift_index]
    exact coarseLift_mem hy
  have hi : U.proj (g.index (a + unitStep i)) = U.proj (g.index b) := by
    rw [← Tools.blockOf_proj h.grid h.coarse, hp, Tools.blockOf_proj h.grid h.coarse]
  obtain ⟨w, hw, hU, hP⟩ := h.small
  have he := small_neighbour hw hU hP ha hb
    ((euclNorm_le_stepNorm _).trans (by exact_mod_cast h.grid.neighbour a i)) hi
  apply h.fine_inj (x₁ := a + unitStep i) (x₂ := b) ?_ hb hp
  change g.index (a + unitStep i) ∈ P
  rwa [he]

end SigmaModel.TorusGeometry
