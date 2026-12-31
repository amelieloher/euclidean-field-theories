module

public import SigmaModel.Statements.Step.Contract
public import SigmaModel.Proofs.Obs.Loads.Distance

/-! Square transport of an input term, for MovedOrbitSupport (L1804, L1820–L1823). -/

public section

namespace SigmaModel.OrbitSupport

open ObsLoads

private theorem sym_apply (γ : Bool × Bool × Bool) (x : Lattice) :
    symMap γ x =
      ![(if γ.2.1 then -1 else 1) * (if γ.1 then x 1 else x 0),
        (if γ.2.2 then -1 else 1) * if γ.1 then x 0 else x 1] := by
  rcases γ with ⟨a,b,c⟩
  funext i
  fin_cases i <;> cases a <;> cases b <;> cases c <;>
    simp [symMap, toLattice, toPlane, sqMap, coordInt] <;> exact Int.cast_id

private theorem sym_sub (γ : Bool × Bool × Bool) (x y : Lattice) :
    symMap γ (x - y) = symMap γ x - symMap γ y := by
  simp only [sym_apply]
  rcases γ with ⟨a,b,c⟩
  funext i
  fin_cases i <;> cases a <;> cases b <;> cases c <;> simp [Pi.sub_apply] <;> ring

private theorem sym_stepNorm (γ : Bool × Bool × Bool) (x : Lattice) :
    stepNorm (symMap γ x) = stepNorm x := by
  rw [sym_apply]
  rcases γ with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> simp [stepNorm, add_comm]

theorem plane_graphDist (x y : Lattice) :
    Periods.plane.graphDist x y = stepNorm (y - x) := by
  obtain ⟨z, hz, hn⟩ := graphDist_witness Periods.plane x y
  change z = y - x at hz
  rw [← hn, hz]

theorem turnAt_self (γ : Bool × Bool × Bool) (x : Lattice) :
    turnAt γ x x = x := by
  rw [turnAt, sub_self, sym_apply]
  funext i
  fin_cases i <;> simp

theorem turnAt_graphDist (γ : Bool × Bool × Bool) (x y z : Lattice) :
    Periods.plane.graphDist (turnAt γ x y) (turnAt γ x z) =
      Periods.plane.graphDist y z := by
  rw [plane_graphDist, plane_graphDist, turnAt, turnAt]
  rw [show x + symMap γ (z - x) - (x + symMap γ (y - x)) =
    symMap γ (z - x) - symMap γ (y - x) by abel,
    ← sym_sub, show z - x - (y - x) = z - y by abel, sym_stepNorm]

private theorem turn_endpoints (γ : Bool × Bool × Bool) (x : Lattice)
    (e : EdgeOf Lattice) :
    ((turnEdgeAt γ x e).1 = turnAt γ x e.1 ∧
      Periods.plane.tip (turnEdgeAt γ x e) = turnAt γ x (Periods.plane.tip e)) ∨
    ((turnEdgeAt γ x e).1 = turnAt γ x (Periods.plane.tip e) ∧
      Periods.plane.tip (turnEdgeAt γ x e) = turnAt γ x e.1) := by
  have hc (z : ℤ) : (Int.cast (R := ZMod 0) z : ℤ) = z := Int.cast_id
  rcases γ with ⟨a,b,c⟩
  rcases e with ⟨y,i⟩
  fin_cases i <;> cases a <;> cases b <;> cases c <;>
    simp only [turnEdgeAt, symEdge, sqBond, turnAt, Periods.tip, Periods.step,
      Periods.plane, AddMonoidHom.id_apply] <;>
    simp [toPlane, toLattice, sqMap, coordInt, Bond.tip, step, sym_apply, unitStep,
      Pi.add_apply, Pi.sub_apply] <;>
    first
    | left; constructor <;> funext j <;> fin_cases j <;>
        simp [Pi.add_apply, Matrix.vecHead, Matrix.vecTail, hc] <;> omega
    | right; constructor <;> funext j <;> fin_cases j <;>
        simp [Pi.add_apply, Matrix.vecHead, Matrix.vecTail, hc] <;> omega

theorem turn_sites (γ : Bool × Bool × Bool) (x : Lattice) (E : Finset (EdgeOf Lattice)) :
    Periods.plane.sites (E.image (turnEdgeAt γ x)) =
      (Periods.plane.sites E).image (turnAt γ x) := by
  classical
  ext y
  simp only [Periods.sites, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨_, ⟨e, he, rfl⟩, h⟩ | ⟨_, ⟨e, he, rfl⟩, h⟩)
    all_goals
      rcases turn_endpoints γ x e with h' | h'
      · first
        | exact ⟨e.1, Or.inl ⟨e, he, rfl⟩, h'.1.symm.trans h⟩
        | exact ⟨Periods.plane.tip e, Or.inr ⟨e, he, rfl⟩, h'.2.symm.trans h⟩
      · first
        | exact ⟨Periods.plane.tip e, Or.inr ⟨e, he, rfl⟩, h'.1.symm.trans h⟩
        | exact ⟨e.1, Or.inl ⟨e, he, rfl⟩, h'.2.symm.trans h⟩
  · rintro ⟨_, (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩), rfl⟩
    all_goals
      rcases turn_endpoints γ x e with h' | h'
      · first
        | exact Or.inl ⟨_, ⟨e, he, rfl⟩, h'.1⟩
        | exact Or.inr ⟨_, ⟨e, he, rfl⟩, h'.2⟩
      · first
        | exact Or.inr ⟨_, ⟨e, he, rfl⟩, h'.2⟩
        | exact Or.inl ⟨_, ⟨e, he, rfl⟩, h'.1⟩

theorem turn_diff_norm {n : ℕ} (γ : Bool × Bool × Bool) (x : Lattice)
    (q : Config Lattice n) (e : EdgeOf Lattice) :
    ‖Periods.plane.diff (fun y => q (turnAt γ x y)) e‖ =
      ‖Periods.plane.diff q (turnEdgeAt γ x e)‖ := by
  rcases turn_endpoints γ x e with h | h
  · simp only [Periods.diff, h.1, h.2]
  · simp only [Periods.diff, h.1, h.2, norm_sub_rev]

private theorem turn_adj (γ : Bool × Bool × Bool) (x y z : Lattice)
    (h : Periods.plane.Adj y z) :
    Periods.plane.Adj (turnAt γ x y) (turnAt γ x z) := by
  obtain ⟨i, hi | hi⟩ := h
  · have h := turn_endpoints γ x (y, i)
    change z = Periods.plane.tip (y, i) at hi
    subst z
    rcases h with h | h
    · exact ⟨_, Or.inl (h.2.symm.trans (congrArg
        (fun v => v + Periods.plane.step (turnEdgeAt γ x (y, i)).2) h.1))⟩
    · exact ⟨_, Or.inr (h.2.symm.trans (congrArg
        (fun v => v + Periods.plane.step (turnEdgeAt γ x (y, i)).2) h.1))⟩
  · have h := turn_endpoints γ x (z, i)
    change y = Periods.plane.tip (z, i) at hi
    subst y
    rcases h with h | h
    · exact ⟨_, Or.inr (h.2.symm.trans (congrArg
        (fun v => v + Periods.plane.step (turnEdgeAt γ x (z, i)).2) h.1))⟩
    · exact ⟨_, Or.inl (h.2.symm.trans (congrArg
        (fun v => v + Periods.plane.step (turnEdgeAt γ x (z, i)).2) h.1))⟩

theorem turn_connected (γ : Bool × Bool × Bool) (x : Lattice) {Q : Finset Lattice}
    (h : Periods.plane.Connected Q) :
    Periods.plane.Connected (Q.image (turnAt γ x)) := by
  classical
  intro y hy z hz
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
  exact Relation.ReflTransGen.lift
    (r := fun a b => b ∈ Q ∧ Periods.plane.Adj a b)
    (p := fun a b => b ∈ Q.image (turnAt γ x) ∧ Periods.plane.Adj a b)
    (turnAt γ x)
    (fun a b hab => ⟨Finset.mem_image.mpr ⟨b, hab.1, rfl⟩, turn_adj γ x a b hab.2⟩)
    a b (h a ha b hb)

/-- A square symmetry about the anchor preserves the full domain and jet budget. -/
theorem turn_term {𝕜 : Type} [RCLike 𝕜] {n r : ℕ} {u N : ℝ}
    {x : Lattice} {Q : Finset Lattice} {E : Finset (EdgeOf Lattice)}
    {f : Config Lattice n → 𝕜} (hf : Periods.plane.IsTermAt r u x Q E f N)
    (γ : Bool × Bool × Bool) :
    Periods.plane.IsTermAt r u x (Q.image (turnAt γ x)) (E.image (turnEdgeAt γ x))
      (fun q => f fun y => q (turnAt γ x y)) N := by
  classical
  have hshort (q : Config Lattice n)
      (hq : ∀ e ∈ E.image (turnEdgeAt γ x), ‖Periods.plane.diff q e‖ < 4 * u) :
      ∀ e ∈ E, ‖Periods.plane.diff (fun y => q (turnAt γ x y)) e‖ < 4 * u := by
    intro e he
    rw [turn_diff_norm]
    exact hq _ (Finset.mem_image.mpr ⟨e, he, rfl⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [turn_sites]
    refine ⟨Finset.mem_image.mpr ⟨x, hf.supp.1, turnAt_self γ x⟩,
      Finset.image_subset_image hf.supp.2.1, turn_connected γ x hf.supp.2.2⟩
  · intro q q' h
    apply hf.isLocal
    intro y hy
    apply h
    change turnAt γ x y ∈ Periods.plane.sites (E.image (turnEdgeAt γ x))
    rw [turn_sites]
    exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
  · intro h q
    exact hf.invariant h (fun y => q (turnAt γ x y))
  · refine ⟨?_, ?_⟩
    · intro q hq m A
      exact hf.bound.1 _ (hshort q hq) m (fun i y => A i (turnAt γ x y))
    · obtain ⟨a, ha, hb⟩ := hf.bound.2
      refine ⟨a, ha, fun m hm q hq A hA => ?_⟩
      apply hb m hm (fun y => q (turnAt γ x y)) (hshort q hq)
        (fun i y => A i (turnAt γ x y))
      intro i y v
      have h := hA i (turnAt γ x y) v
      have hd := turnAt_graphDist γ x y x
      rw [turnAt_self] at hd
      rwa [hd] at h

end SigmaModel.OrbitSupport
