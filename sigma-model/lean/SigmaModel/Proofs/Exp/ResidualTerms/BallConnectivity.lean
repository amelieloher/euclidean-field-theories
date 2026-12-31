module

public import SigmaModel.Proofs.Exp.ResidualTerms.Geometry
import SigmaModel.Proofs.Bg.Polymer.Count.Tour

/-!
# Connecting the widened raw block set (L1621–L1625)

Each projected Euclidean ball is connected by coordinate steps towards its centre.
The raw graph joins centres inside one another's balls.
-/

public section

namespace SigmaModel.ResidualWalks

open Classical

variable {G : Type} [AddCommGroup G] (T : Periods G)

private theorem towards (c x : Lattice) (i : Fin 2) (d : ℤ)
    (h : |x i + d - c i| < |x i - c i|) :
    let y := x + (Pi.single i d : Lattice)
    euclNorm (y - c) ≤ euclNorm (x - c) ∧ stepNorm (y - c) < stepNorm (x - c) := by
  intro y
  have hle (j : Fin 2) : |(y - c) j| ≤ |(x - c) j| := by
    by_cases hj : j = i
    · subst j; simpa [y] using h.le
    · simp [y, hj]
  have hs (j : Fin 2) : ((y - c) j : ℝ) ^ 2 ≤ ((x - c) j : ℝ) ^ 2 := by
    exact_mod_cast sq_le_sq.mpr (hle j)
  refine ⟨Real.sqrt_le_sqrt (add_le_add (hs 0) (hs 1)), ?_⟩
  have hn (j : Fin 2) : ((y - c) j).natAbs ≤ ((x - c) j).natAbs := by
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, Int.natCast_natAbs]
    exact hle j
  have hlt : ((y - c) i).natAbs < ((x - c) i).natAbs := by
    rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, Int.natCast_natAbs]
    simpa [y] using h
  unfold stepNorm
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;> have := hn 0 <;> have := hn 1 <;> omega

theorem projected_ball_connected (c : Lattice) (r : ℝ) :
    T.Connected ((planeBall c r).image T.proj) := by
  let Q := (planeBall c r).image T.proj
  let rel := fun a b : G => b ∈ Q ∧ T.Adj a b
  have hpaths (x : Lattice) (hx : x ∈ planeBall c r) :
      Relation.ReflTransGen rel (T.proj c) (T.proj x) ∧
      Relation.ReflTransGen rel (T.proj x) (T.proj c) := by
    generalize hN : stepNorm (x - c) = N
    induction N using Nat.strong_induction_on generalizing x with
    | h N ih =>
      by_cases he : x = c
      · subst x; exact ⟨.refl, .refl⟩
      have hne : ∃ i, x i ≠ c i := by
        by_contra! h
        exact he (funext h)
      obtain ⟨i, hi⟩ := hne
      let d : ℤ := if x i < c i then 1 else -1
      let y : Lattice := x + Pi.single i d
      have hlt : |x i + d - c i| < |x i - c i| := by
        dsimp [d]
        split
        · rw [abs_of_nonpos (by omega), abs_of_neg (by omega)]
          omega
        · rw [abs_of_nonneg (by omega), abs_of_pos (by omega)]
          omega
      obtain ⟨hlen, hshort⟩ := towards c x i d hlt
      have hy : y ∈ planeBall c r := (mem_planeBall_iff _ _ _).mpr
        (hlen.trans ((mem_planeBall_iff _ _ _).mp hx))
      have hp := ih (stepNorm (y - c)) (hN ▸ hshort) y hy rfl
      have hadj : T.Adj (T.proj x) (T.proj y) := by
        refine ⟨i, ?_⟩
        dsimp [y, d]
        split
        · left; simp [Periods.step, unitStep]
        · right
          have he : (Pi.single i (-1) : Lattice) = -unitStep i := by
            ext j
            by_cases hj : j = i <;> simp [unitStep, hj]
          rw [he, map_add, map_neg, Periods.step]
          abel
      have hrev : T.Adj (T.proj y) (T.proj x) := by
        obtain ⟨i, hi⟩ := hadj
        exact ⟨i, hi.symm⟩
      have hxQ : T.proj x ∈ Q := Finset.mem_image_of_mem _ hx
      have hyQ : T.proj y ∈ Q := Finset.mem_image_of_mem _ hy
      exact ⟨hp.1.tail ⟨hxQ, hrev⟩,
        (Relation.ReflTransGen.single ⟨hyQ, hadj⟩).trans hp.2⟩
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  exact (hpaths a ha).2.trans (hpaths b hb).1

theorem wide_connected (g : StepGrid) (M r : ℕ) (t : ℝ)
    (hr : (r : ℝ) ≤ t * M / g.side + 3) (P : Finset G)
    (hP : (coarseGraph T r |>.induce (P : Set G)).Connected) :
    T.Connected (wide g T M t P) := by
  let rad := t * M / g.side + 3
  let S := wide g T M t P
  let rel := fun a b : G => b ∈ S ∧ T.Adj a b
  let Q := fun y : G => (planeBall (T.lift y) rad).image T.proj
  have hsub (y : G) (hy : y ∈ P) : Q y ⊆ S := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨y, hy, hx⟩
  have hball (y : G) (hy : y ∈ P) (a b : G) (ha : a ∈ Q y) (hb : b ∈ Q y) :
      Relation.ReflTransGen rel a b :=
    Relation.ReflTransGen.mono (fun x z hz => ⟨hsub y hy hz.1, hz.2⟩)
      a b (projected_ball_connected T (T.lift y) rad a ha b hb)
  have hcentre (y : G) : y ∈ Q y := by
    apply projected_ball_mem T (x := y) (y := y)
    rw [ObsLoads.graphDist_self, Nat.cast_zero]
    exact (Nat.cast_nonneg r).trans hr
  intro x hx y hy
  obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨b, hb, hyb⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨p, _, hs⟩ := Bg.SupportTour.proof (coarseGraph T r) P a ha hP
  have hvert (i : ℕ) : p.getVert i ∈ P := by
    rw [← hs, List.mem_toFinset]
    exact p.getVert_mem_support i
  have hpath (i : ℕ) (hi : i ≤ p.length) : Relation.ReflTransGen rel a (p.getVert i) := by
    induction i with
    | zero => simpa using (Relation.ReflTransGen.refl : Relation.ReflTransGen rel a a)
    | succ i ih =>
      have hadj := p.adj_getVert_succ (by omega : i < p.length)
      have hdist : T.graphDist (p.getVert i) (p.getVert (i + 1)) ≤ r := hadj.2
      have hnear : p.getVert (i + 1) ∈ Q (p.getVert i) :=
        projected_ball_mem T ((Nat.cast_le.mpr hdist).trans hr)
      exact (ih (by omega)).trans (hball _ (hvert i) _ _ (hcentre _) hnear)
  have hbp : b ∈ p.support := by simpa [← hs] using hb
  obtain ⟨j, hj, hj'⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hbp
  have hab : Relation.ReflTransGen rel a b := hj ▸ hpath j hj'
  exact (hball a ha x a hxa (hcentre a)).trans
    (hab.trans (hball b hb b y (hcentre b) hyb))

end SigmaModel.ResidualWalks
