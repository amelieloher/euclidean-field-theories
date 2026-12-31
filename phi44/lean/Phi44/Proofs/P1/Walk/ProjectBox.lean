module

public import Phi44.Proofs.P1.Walk.Adjacency

/-! A killed solution embedded into a torus, including its boundary equation. -/

@[expose] public noncomputable section

open Set

namespace Phi44.Proofs.Walk

/-- Push a finite field forward to the torus. -/
def project (L : ℕ) (S : Finset Site) (w : Field) (x : TorusSite L) : ℝ :=
  ∑ z ∈ S, if toTorusSite L z = x then w z else 0

private theorem project_out (L : ℕ) (S : Finset Site) (w : Field) (x : TorusSite L)
    (hx : x ∉ S.image (toTorusSite L)) : project L S w x = 0 := by
  apply Finset.sum_eq_zero
  intro z hz
  exact ite_eq_right (fun h => hx (Finset.mem_image.mpr ⟨z, hz, h⟩))

theorem project_in (L : ℕ) (S : Finset Site) (w : Field)
    (hinj : InjOn (toTorusSite L) (S : Set Site)) (z : Site) (hz : z ∈ S) :
    project L S w (toTorusSite L z) = w z := by
  unfold project
  rw [Finset.sum_eq_single z (fun y hy hyz => ite_eq_right (fun h => hyz (hinj hy hz h)))
    (fun h => (h hz).elim)]
  simp

private theorem box_subset_succ (ρ : ℕ) : box ρ ⊆ box (ρ + 1) := by
  intro x hx
  refine (mem_box_iff _ _).mpr fun i => ?_
  have hi := (mem_box_iff _ _).mp hx i
  omega

private theorem step_mem_box_succ {ρ : ℕ} {x : Site} (hx : x ∈ box ρ) (d : Direction) :
    x + step d ∈ box (ρ + 1) := by
  refine (mem_box_iff _ _).mpr fun i => ?_
  have hi := (mem_box_iff _ _).mp hx i
  have hd : -1 ≤ step d i ∧ step d i ≤ 1 := by
    rcases d with ⟨j, b⟩
    by_cases h : i = j <;> cases b <;> simp [step, unitVec, h]
  change -((ρ + 1 : ℕ) : ℤ) ≤ x i + step d i ∧ x i + step d i ≤ ((ρ + 1 : ℕ) : ℤ)
  omega

private theorem project_near {L ρ : ℕ} (hL : 2 * ρ + 2 < L) (w : Field)
    (hw : ∀ x, x ∉ box ρ → w x = 0) {z : Site} (hz : z ∈ box (ρ + 1)) :
    project L (box ρ) w (toTorusSite L z) = w z := by
  have hi : InjOn (toTorusSite L) (box (ρ + 1) : Set Site) :=
    toTorusSite_injOn_box (by omega)
  by_cases h : z ∈ box ρ
  · exact project_in L (box ρ) w (hi.mono (box_subset_succ ρ)) z h
  · rw [hw z h]
    apply project_out
    intro hm
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hm
    exact h (hi (box_subset_succ ρ hy) hz he ▸ hy)

theorem project_initial (L ρ : ℕ) :
    project L (box ρ) (Pi.single 0 1) = Pi.single 0 1 := by
  classical
  funext x
  unfold project
  rw [Finset.sum_eq_single (0 : Site) (fun y _ hy => by simp [hy])
    (fun h => (h (zero_mem_box ρ)).elim), toTorusSite_zero]
  by_cases hx : x = 0 <;> simp [hx, eq_comm]

/-- On the box the projected equation is exact, and off the box it is a subsolution. -/
theorem project_box_equation {L ρ : ℕ} [NeZero L] (hL : 2 * ρ + 2 < L)
    (lam' : ℝ) (V' u' : ℝ → Field) (hu' : IsBoxWalkSolution ρ V' u')
    (hn : ∀ t, 0 ≤ t → ∀ x, 0 ≤ u' t x) :
    let B := (box ρ).image (toTorusSite L)
    let v := fun s => project L (box ρ) (u' s)
    let W := fun s x => if x ∈ B then project L (box ρ) (V' s) x else lam'
    let dv := fun s => project L (box ρ) (fun x => latticeLaplacian (u' s) x - V' s x * u' s x)
    (∀ s x, 0 ≤ s → HasDerivWithinAt (fun r => v r x) (dv s x) (Ici 0) s) ∧
    (∀ s x, 0 ≤ s → dv s x ≤ (∑ d, v s (x + torusStep L d)) - (8 + W s x) * v s x) ∧
    (∀ s x, x ∈ B → dv s x = (∑ d, v s (x + torusStep L d)) - (8 + W s x) * v s x) := by
  classical
  dsimp only
  have hi : InjOn (toTorusSite L) (box ρ : Set Site) := toTorusSite_injOn_box (by omega)
  have heq s x (hx : x ∈ (box ρ).image (toTorusSite L)) :
      project L (box ρ) (fun x => latticeLaplacian (u' s) x - V' s x * u' s x) x =
      (∑ d, project L (box ρ) (u' s) (x + torusStep L d)) -
        (8 + (if x ∈ (box ρ).image (toTorusSite L) then project L (box ρ) (V' s) x else lam')) *
          project L (box ρ) (u' s) x := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    rw [ite_eq_left hx]
    simp_rw [project_in L (box ρ) _ hi z hz]
    have hstep (d : Direction) :
        project L (box ρ) (u' s) (toTorusSite L z + torusStep L d) = u' s (z + step d) := by
      rw [torusStep, ← toTorusSite_add]
      exact project_near hL _ (hu'.2.1 s) (step_mem_box_succ hz d)
    simp only [hstep, lattice_lap_step]
    ring
  refine ⟨fun s x hs => ?_, fun s x hs => ?_, heq⟩
  · by_cases hx : x ∈ (box ρ).image (toTorusSite L)
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      simp_rw [project_in L (box ρ) _ hi z hz]
      exact hu'.2.2 z hz s hs
    · simp_rw [project_out L (box ρ) _ x hx]
      exact hasDerivWithinAt_const _ _ _
  · by_cases hx : x ∈ (box ρ).image (toTorusSite L)
    · exact (heq s x hx).le
    · rw [project_out L (box ρ) _ x hx, project_out L (box ρ) (u' s) x hx,
        mul_zero, sub_zero]
      exact Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun y _ => by
        split
        · exact hn s hs y
        · exact le_rfl

end Phi44.Proofs.Walk
