module

public import SigmaModel.Defs.Compact.Grid
public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths

/-! Graph distance on the matched singleton neighbourhoods of P2:L971–978. -/

public section

namespace SigmaModel.CompactMinimumComparison

open Compact Bg Bg.PathGeometry

theorem mem_single_neighbourhood {R : ℕ} [NeZero R] (o y : Site R R) (s : ℕ) :
    y ∈ neighbourhood ({o} : Finset (Site R R)) s ↔ siteDist y o ≤ s := by
  simp [neighbourhood, eq_comm]

private theorem mem_center_neighbourhood {R : ℕ} [NeZero R] (o : Site R R) (s : ℕ) :
    o ∈ neighbourhood ({o} : Finset (Site R R)) s := by
  rw [mem_single_neighbourhood]
  simp [siteDist]

/-- A map preserving the changed singleton and adjacency on its full graph
neighbourhood cannot increase the distance to the centre. -/
private theorem center_dist_le {R R' : ℕ} [NeZero R] [NeZero R']
    (o : Site R R) (o' : Site R' R') (s : ℕ)
    (f : neighbourhood ({o} : Finset (Site R R)) s →
      neighbourhood ({o'} : Finset (Site R' R')) s)
    (hcenter : (f ⟨o, mem_center_neighbourhood o s⟩ : Site R' R') = o')
    (hadj : ∀ u v : neighbourhood ({o} : Finset (Site R R)) s, siteDist (u : Site R R) v = 1 →
      siteDist (f u : Site R' R') (f v) = 1)
    (y : neighbourhood ({o} : Finset (Site R R)) s) :
    siteDist o' (f y) ≤ siteDist o y := by
  let z := centeredSite (y.val - o)
  let jmax := (coordinatePath z).length
  have hjmax : jmax = siteDist o y := path_length o y
  have hs : jmax ≤ s := by
    rw [hjmax, PathGeometry.dist_comm, ← mem_single_neighbourhood]
    exact y.property
  let v (j : ℕ) := o + reduceSite R R (pathOffset z j)
  have hvdist (j : ℕ) (hj : j ≤ jmax) : siteDist o (v j) = j := by
    have h := (TorusPaths.proof R R o y).2.2.2.1 j hj
    exact h
  let p (j : ℕ) (hj : j ≤ jmax) : neighbourhood ({o} : Finset (Site R R)) s :=
    ⟨v j, (mem_single_neighbourhood o (v j) s).2 (by
      rw [PathGeometry.dist_comm, hvdist j hj]
      omega)⟩
  have h0 : v 0 = o := by simp [v, offset_zero, reduceSite, ← Prod.zero_eq_mk]
  have hend : v jmax = y := by simp only [v, jmax, offset_end, z, reduce_centered, add_sub_cancel]
  have hp (j : ℕ) (hj : j ≤ jmax) : siteDist o' (f (p j hj)) ≤ j := by
    induction j with
    | zero =>
      have he : p 0 hj = ⟨o, mem_center_neighbourhood o s⟩ := Subtype.ext h0
      simp [he, hcenter, siteDist]
    | succ j ih =>
      have hj' : j < jmax := by omega
      have hprev := ih (by omega)
      have hstep : siteDist (v j) (v (j + 1)) ≤ 1 := by
        have he : v (j + 1) = v j +
            reduceSite R R (signedStep ((coordinatePath z).get ⟨j, hj'⟩)) := by
          dsimp only [v]
          rw [offset_succ z ⟨j, hj'⟩]
          simp [reduceSite, add_assoc]
        rw [he, reduce_signed]
        cases hb : ((coordinatePath z).get ⟨j, hj'⟩).2
        · simp only [Bool.false_eq_true, ite_false, ← sub_eq_add_neg]
          rw [PathGeometry.dist_comm]
          have h := dist_step_le (v j - step R R ((coordinatePath z).get ⟨j, hj'⟩).1,
            ((coordinatePath z).get ⟨j, hj'⟩).1)
          simpa using h
        · simpa only [hb, ite_true] using dist_step_le
            (v j, ((coordinatePath z).get ⟨j, hj'⟩).1)
      have hadj' : siteDist (v j) (v (j + 1)) = 1 := by
        have hn : v j ≠ v (j + 1) := by
          intro he
          have h₁ := hvdist j (by omega)
          have h₂ := hvdist (j + 1) hj
          rw [he] at h₁
          omega
        have h := (dist_zero_iff (v j) (v (j + 1))).not.mpr hn
        omega
      have h := hadj (p j (by omega)) (p (j + 1) hj) hadj'
      exact (PathGeometry.dist_triangle _ _ _).trans (Nat.add_le_add hprev h.le)
  have he : p jmax le_rfl = y := Subtype.ext hend
  have h := hp jmax le_rfl
  rw [he, hjmax] at h
  exact h

/-- A singleton match preserves the distance to the distinguished site. -/
theorem singleton_match_dist {R R' : ℕ} [NeZero R] [NeZero R']
    {o : Site R R} {o' : Site R' R'} {s : ℕ}
    (m : Match ({o} : Finset (Site R R)) ({o'} : Finset (Site R' R')) s)
    (y : neighbourhood ({o} : Finset (Site R R)) s) :
    siteDist o' (m.equiv y) = siteDist o y := by
  have hc : (m.equiv ⟨o, mem_center_neighbourhood o s⟩ : Site R' R') = o' :=
    Finset.mem_singleton.mp ((m.changed ⟨o, mem_center_neighbourhood o s⟩).mp
      (Finset.mem_singleton_self _))
  have hc' : (m.equiv.symm ⟨o', mem_center_neighbourhood o' s⟩ : Site R R) = o := by
    have he : m.equiv ⟨o, mem_center_neighbourhood o s⟩ =
        ⟨o', mem_center_neighbourhood o' s⟩ := Subtype.ext hc
    rw [← he, Equiv.symm_apply_apply]
  have h := center_dist_le o o' s m.equiv hc (fun u v => (m.adjacency u v).mpr) y
  have h' := center_dist_le o' o s m.equiv.symm hc' (fun u v huv => by
    apply (m.adjacency (m.equiv.symm u) (m.equiv.symm v)).mp
    simpa only [Equiv.apply_symm_apply] using huv) (m.equiv y)
  rw [Equiv.symm_apply_apply] at h'
  exact le_antisymm h h'

/-- Restrict a singleton match to a smaller graph neighbourhood. -/
@[expose] noncomputable def restrictMatch {R R' : ℕ} [NeZero R] [NeZero R']
    {o : Site R R} {o' : Site R' R'} {s r : ℕ} (hr : r ≤ s)
    (m : Match ({o} : Finset (Site R R)) ({o'} : Finset (Site R' R')) s) :
    neighbourhood ({o} : Finset (Site R R)) r ≃
      neighbourhood ({o'} : Finset (Site R' R')) r := by
  let incl (y : neighbourhood ({o} : Finset (Site R R)) r) :
      neighbourhood ({o} : Finset (Site R R)) s :=
    ⟨y.val, (mem_single_neighbourhood _ _ _).2
      (((mem_single_neighbourhood _ _ _).1 y.property).trans hr)⟩
  let incl' (y : neighbourhood ({o'} : Finset (Site R' R')) r) :
      neighbourhood ({o'} : Finset (Site R' R')) s :=
    ⟨y.val, (mem_single_neighbourhood _ _ _).2
      (((mem_single_neighbourhood _ _ _).1 y.property).trans hr)⟩
  let f (y : neighbourhood ({o} : Finset (Site R R)) r) :
      neighbourhood ({o'} : Finset (Site R' R')) r := ⟨m.equiv (incl y), by
    rw [mem_single_neighbourhood, Bg.PathGeometry.dist_comm, singleton_match_dist m,
      Bg.PathGeometry.dist_comm]
    exact (mem_single_neighbourhood _ _ _).1 y.property⟩
  let g (y : neighbourhood ({o'} : Finset (Site R' R')) r) :
      neighbourhood ({o} : Finset (Site R R)) r := ⟨m.equiv.symm (incl' y), by
    rw [mem_single_neighbourhood, Bg.PathGeometry.dist_comm, ← singleton_match_dist m,
      Equiv.apply_symm_apply, Bg.PathGeometry.dist_comm]
    exact (mem_single_neighbourhood _ _ _).1 y.property⟩
  exact ⟨f, g,
    fun y => by
      apply Subtype.ext
      change (m.equiv.symm (m.equiv (incl y)) : Site R R) = y.val
      rw [Equiv.symm_apply_apply],
    fun y => by
      apply Subtype.ext
      change (m.equiv (m.equiv.symm (incl' y)) : Site R' R') = y.val
      rw [Equiv.apply_symm_apply]⟩

end SigmaModel.CompactMinimumComparison

