module

public import SigmaModel.Defs.Step.Restore
public import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-! Every chord in a root square belongs to the corresponding symmetrized test (L2070). -/

public section

namespace SigmaModel.ChangeBudget

open Classical LocSiteSums

private theorem path_edge (o d : Site 0 0) (μ : Fin 2) :
    (o + d, μ) ∈ pathBonds o d ∪ pathBonds o (d + step 0 0 μ) := by
  obtain ⟨a,b⟩ := d
  fin_cases μ
  · by_cases ha : 0 ≤ coordInt a
    · apply Finset.mem_union_right
      apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨(coordInt a, coordInt b), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · change coordInt a ∈ Finset.Ico (min 0 (coordInt a + 1)) (max 0 (coordInt a + 1))
        rw [Finset.mem_Ico]
        omega
      · simp [step]
      · rfl
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨(coordInt a, coordInt b), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [Finset.mem_Ico]
        change min 0 (coordInt a) ≤ coordInt a ∧ coordInt a < max 0 (coordInt a)
        omega
      · simp
      · rfl
  · by_cases hb : 0 ≤ coordInt b
    · apply Finset.mem_union_right
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨(coordInt a, coordInt b), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · simp [step]
      · change coordInt b ∈ Finset.Ico (min 0 (coordInt b + 1)) (max 0 (coordInt b + 1))
        rw [Finset.mem_Ico]
        omega
      · rfl
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨(coordInt a, coordInt b), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · simp
      · rw [Finset.mem_Ico]
        change min 0 (coordInt b) ≤ coordInt b ∧ coordInt b < max 0 (coordInt b)
        omega
      · rfl

private theorem toPlane_add (x y : Lattice) : toPlane (x + y) = toPlane x + toPlane y := by
  rfl

private theorem toPlane_step (μ : Fin 2) : toPlane (unitStep μ) = step 0 0 μ := by
  fin_cases μ <;> rfl

private theorem sqMap_step (g : Bool × Bool × Bool) (d : Site 0 0) (μ : Fin 2) :
    ∃ ν : Fin 2, sqMap g (d + step 0 0 μ) = sqMap g d + step 0 0 ν ∨
      sqMap g d = sqMap g (d + step 0 0 μ) + step 0 0 ν := by
  let ν : Fin 2 := if g.1 then 1 - μ else μ
  refine ⟨ν, ?_⟩
  by_cases h : (if ν = 0 then g.2.1 else g.2.2) = true
  · right
    obtain ⟨a,b,c⟩ := g
    obtain ⟨x,y⟩ := d
    cases a <;> cases b <;> cases c <;> fin_cases μ <;> simp [ν, sqMap, step] at h ⊢
  · left
    obtain ⟨a,b,c⟩ := g
    obtain ⟨x,y⟩ := d
    cases a <;> cases b <;> cases c <;> fin_cases μ <;> simp [ν, sqMap, step] at h ⊢

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

private theorem graph_short_chord (Y : Lattice) {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0)
    (i : Fin k) (f : EdgeOf Lattice)
    (h₁ : (r i).1 = toPlane (f.1 - Y))
    (h₂ : (r i).2 = toPlane (f.1 + unitStep f.2 - Y))
    (g : Bool × Bool × Bool) (hg : g ∈ R.sym) (V : Config Lattice n)
    (hV : Periods.plane.Short R.u (R.graph Y r) V) :
    ‖Periods.plane.diff (Restoration.turned g Y V) f‖ ≤ R.u := by
  let o := toPlane Y
  let d := toPlane (f.1 - Y)
  have hr : toPlane (f.1 + unitStep f.2 - Y) = d + step 0 0 f.2 := by
    rw [show f.1 + unitStep f.2 - Y = f.1 - Y + unitStep f.2 by abel,
      toPlane_add, toPlane_step]
  let a := sqMap g d
  let b := sqMap g (d + step 0 0 f.2)
  obtain ⟨ν, hν | hν⟩ := sqMap_step g d f.2
  · have he : (o + a, ν) ∈ pathBonds o a ∪ pathBonds o b := by
      rw [show b = a + step 0 0 ν from hν]
      exact path_edge o a ν
    have he' : (toLattice (o + a), ν) ∈ R.graph Y r := by
      apply Finset.mem_image.mpr
      refine ⟨(o + a, ν), Finset.mem_union_left _ ?_, rfl⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨g, hg, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩⟩
      rw [h₁, h₂, hr]
      exact he
    have h := hV _ he'
    change ‖(V (toLattice (o + a) + unitStep ν) : Amb n) - V (toLattice (o + a))‖ ≤ R.u at h
    rw [← toLattice_step ν, ← toLattice_add, add_assoc, ← show b = a + step 0 0 ν from hν,
      toLattice_add, toLattice_add, toLattice_toPlane] at h
    change ‖(V (Y + symMap g (f.1 + unitStep f.2 - Y)) : Amb n) -
      V (Y + symMap g (f.1 - Y))‖ ≤ R.u
    simpa only [symMap, hr] using h
  · have he : (o + b, ν) ∈ pathBonds o a ∪ pathBonds o b := by
      rw [Finset.union_comm, show a = b + step 0 0 ν from hν]
      exact path_edge o b ν
    have he' : (toLattice (o + b), ν) ∈ R.graph Y r := by
      apply Finset.mem_image.mpr
      refine ⟨(o + b, ν), Finset.mem_union_left _ ?_, rfl⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨g, hg, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩⟩
      rw [h₁, h₂, hr]
      exact he
    have h := hV _ he'
    change ‖(V (toLattice (o + b) + unitStep ν) : Amb n) - V (toLattice (o + b))‖ ≤ R.u at h
    rw [← toLattice_step ν, ← toLattice_add, add_assoc, ← show a = b + step 0 0 ν from hν,
      toLattice_add, toLattice_add, toLattice_toPlane] at h
    rw [norm_sub_rev] at h
    change ‖(V (Y + symMap g (f.1 + unitStep f.2 - Y)) : Amb n) -
      V (Y + symMap g (f.1 - Y))‖ ≤ R.u
    simpa only [symMap, hr] using h

theorem squareGraph_short_chord (Y : Lattice) (f h : EdgeOf Lattice)
    (g : Bool × Bool × Bool) (hg : g ∈ R.sym) (V : Config Lattice n)
    (hV : Periods.plane.Short R.u (R.squareGraph Y f h) V) :
    ‖Periods.plane.diff (Restoration.turned g Y V) f‖ ≤ R.u :=
  graph_short_chord R Y _ 0 f rfl rfl g hg V hV

end SigmaModel.ChangeBudget

