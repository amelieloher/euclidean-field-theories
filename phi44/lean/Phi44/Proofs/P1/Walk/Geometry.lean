module

public import Phi44.Statements.Foundations.P1b.Walk

/-! Nearest-neighbour steps, distance, and reduction modulo the torus period. -/

@[expose] public section

namespace Phi44.Proofs.Walk

/-- The two oriented steps along each of the four axes, counted with multiplicity. -/
abbrev Direction := Fin 4 × Bool

/-- The displacement of an oriented step. -/
def step (d : Direction) : Site := if d.2 then unitVec d.1 else -unitVec d.1

theorem sum_step (f : Site → ℝ) (x : Site) :
    ∑ d : Direction, f (x + step d) =
      ∑ i : Fin 4, (f (x + unitVec i) + f (x - unitVec i)) := by
  rw [Fintype.sum_prod_type]
  simp [step, sub_eq_add_neg]

theorem sum_step_nat (f : Site → ℕ) (x : Site) :
    ∑ d : Direction, f (x + step d) =
      ∑ i : Fin 4, (f (x - unitVec i) + f (x + unitVec i)) := by
  rw [Fintype.sum_prod_type]
  simp [step, sub_eq_add_neg, add_comm]

theorem mem_box_iff (ρ : ℕ) (x : Site) :
    x ∈ box ρ ↔ ∀ i, -(ρ : ℤ) ≤ x i ∧ x i ≤ ρ := by
  simp [box, Fintype.mem_piFinset]

theorem zero_mem_box (ρ : ℕ) : (0 : Site) ∈ box ρ :=
  (mem_box_iff _ _).mpr fun _ => by simp

theorem dist_self (x : Site) : siteDistOne x x = 0 := by
  simp [siteDistOne]

theorem dist_translation (x y a : Site) : siteDistOne (x + a) (y + a) = siteDistOne x y := by
  simp [siteDistOne, Pi.add_apply]

theorem dist_symm (x y : Site) : siteDistOne x y = siteDistOne y x := by
  unfold siteDistOne
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Int.natAbs_neg (x i - y i), neg_sub]

theorem dist_triangle (x y z : Site) :
    siteDistOne x z ≤ siteDistOne x y + siteDistOne y z := by
  unfold siteDistOne
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    simpa [sub_add_sub_cancel] using Int.natAbs_add_le (x i - y i) (y i - z i)

theorem dist_step (d : Direction) : siteDistOne (step d) 0 = 1 := by
  classical
  rcases d with ⟨i, b⟩
  have h : (∑ j : Fin 4, (unitVec i j).natAbs) = 1 := by
    calc
      _ = ∑ j : Fin 4, if j = i then 1 else 0 :=
        Finset.sum_congr rfl fun j _ => by by_cases hj : j = i <;> simp [unitVec, hj]
      _ = _ := by simp
  cases b <;> simpa [step, siteDistOne] using h

theorem dist_add_step (x : Site) (d : Direction) :
    siteDistOne (x + step d) 0 ≤ siteDistOne x 0 + 1 := by
  have h := dist_triangle (x + step d) x 0
  rw [show x + step d = step d + x by ac_rfl,
    show siteDistOne (step d + x) x = 1 from by
      simpa only [zero_add, dist_step] using dist_translation (step d) 0 x] at h
  simpa [add_comm] using h

theorem mem_box_of_dist_le {x : Site} {n ρ : ℕ} (h : siteDistOne x 0 ≤ n) (hn : n ≤ ρ) :
    x ∈ box ρ := by
  refine (mem_box_iff _ _).mpr fun i => ?_
  have hi : (x i).natAbs ≤ siteDistOne x 0 := by
    simpa [siteDistOne] using Finset.single_le_sum (f := fun j : Fin 4 => (x j).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have := hi.trans (h.trans hn)
  omega

theorem toTorusSite_zero (L : ℕ) : toTorusSite L 0 = 0 := by
  funext i
  simp [toTorusSite]

theorem toTorusSite_add (L : ℕ) (x y : Site) :
    toTorusSite L (x + y) = toTorusSite L x + toTorusSite L y := by
  funext i
  simp [toTorusSite]

theorem toTorusSite_neg (L : ℕ) (x : Site) :
    toTorusSite L (-x) = -toTorusSite L x := by
  funext i
  simp [toTorusSite]

theorem toTorusSite_unit (L : ℕ) (i : Fin 4) :
    toTorusSite L (unitVec i) = unitSite i := by
  funext j
  by_cases h : j = i <;> simp [h, toTorusSite, unitVec, unitSite]

theorem toTorusSite_injOn_box {L ρ : ℕ} (hL : 2 * ρ < L) :
    Set.InjOn (toTorusSite L) (box ρ : Set Site) := by
  intro x hx y hy he
  funext i
  have hdiv := (ZMod.intCast_eq_intCast_iff_dvd_sub (x i) (y i) L).mp (congrFun he i)
  have hx' := (mem_box_iff ρ x).mp hx i
  have hy' := (mem_box_iff ρ y).mp hy i
  have hlt : (y i - x i).natAbs < L := by omega
  have := Int.natAbs_dvd_natAbs.mpr hdiv
  by_contra hn
  have hh : 0 < (y i - x i).natAbs := by omega
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hh (by simpa using this))

end Phi44.Proofs.Walk
