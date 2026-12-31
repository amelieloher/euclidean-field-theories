module

public import SigmaModel.Defs.Obs.Torus

/-! Local summands on two periods have the same single-site changes (L4018, L4058). -/

public section

namespace SigmaModel.LiftGluingTools

open Classical

/-- A change at one site of a sum of translates of a finite patch can be indexed by the offsets
of that patch. This identity requires only injectivity of its image in the period. -/
theorem localSum_update {G : Type} {E : Type*} [AddCommGroup G] [Fintype G]
    (T : Periods G) (P : Finset Lattice) (hP : Set.InjOn T.proj (P : Set Lattice))
    (f : (P → E) → ℝ) (q : G → E) (x : G) (u : E) :
    (∑ a : G, f (fun p => Function.update q x u (a + T.proj p.val))) -
      (∑ a : G, f (fun p => q (a + T.proj p.val))) =
    ∑ p : P,
      (f (fun k => Function.update q x u (x - T.proj p.val + T.proj k.val)) -
       f (fun k => q (x - T.proj p.val + T.proj k.val))) := by
  classical
  let F : G → ℝ := fun a =>
    f (fun p => Function.update q x u (a + T.proj p.val)) -
      f (fun p => q (a + T.proj p.val))
  let m : P → G := fun p => x - T.proj p.val
  have hm : Function.Injective m := by
    intro j k h
    apply Subtype.ext
    apply hP j.property k.property
    exact sub_right_injective h
  rw [← Finset.sum_sub_distrib]
  change ∑ a : G, F a = ∑ p : P, F (m p)
  rw [← Finset.sum_image hm.injOn]
  symm
  apply Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _)
  · intro a ha
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image] at ha
    have h₀ (p : P) : a + T.proj p.val ≠ x := by
      intro h
      exact ha ⟨p, (eq_sub_iff_add_eq.mpr h).symm⟩
    have he : (fun p : P => Function.update q x u (a + T.proj p.val)) =
        (fun p : P => q (a + T.proj p.val)) := by
      funext p
      exact Function.update_of_ne (h₀ p) _ _
    simp only [F, he, sub_self]
  · exact fun _ _ => rfl

/-- On two periods with the same spins around the varied site, the total change under an update
is identical. -/
theorem localSum_change_eq {G H : Type} {E : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [Fintype H] (T : Periods G) (U : Periods H) (P : Finset Lattice)
    (hT : Set.InjOn T.proj (P : Set Lattice)) (hU : Set.InjOn U.proj (P : Set Lattice))
    (f : (P → E) → ℝ) (q : G → E) (v : H → E) (x : G) (y : H) (u : E)
    (h : ∀ p k : P, q (x + T.proj (k.val - p.val)) =
      v (y + U.proj (k.val - p.val))) :
    (∑ a : G, f (fun p => Function.update q x u (a + T.proj p.val))) -
      (∑ a : G, f (fun p => q (a + T.proj p.val))) =
    (∑ a : H, f (fun p => Function.update v y u (a + U.proj p.val))) -
      (∑ a : H, f (fun p => v (a + U.proj p.val))) := by
  classical
  rw [localSum_update T P hT, localSum_update U P hU]
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  · congr 1
    funext k
    by_cases hpk : k = p
    · subst k
      simp
    · have hT' : x - T.proj p.val + T.proj k.val ≠ x := by
        intro he
        apply hpk
        apply Subtype.ext
        apply hT k.property p.property
        calc
          T.proj k.val = (x - T.proj p.val + T.proj k.val) - (x - T.proj p.val) := by abel
          _ = T.proj p.val := by rw [he]; abel
      have hU' : y - U.proj p.val + U.proj k.val ≠ y := by
        intro he
        apply hpk
        apply Subtype.ext
        apply hU k.property p.property
        calc
          U.proj k.val = (y - U.proj p.val + U.proj k.val) - (y - U.proj p.val) := by abel
          _ = U.proj p.val := by rw [he]; abel
      rw [Function.update_of_ne hT', Function.update_of_ne hU']
      rw [show x - T.proj p.val + T.proj k.val = x + T.proj (k.val - p.val) by
        rw [map_sub]; abel, show y - U.proj p.val + U.proj k.val =
          y + U.proj (k.val - p.val) by rw [map_sub]; abel]
      exact h p k
  · congr 1
    funext k
    rw [show x - T.proj p.val + T.proj k.val = x + T.proj (k.val - p.val) by
      rw [map_sub]; abel, show y - U.proj p.val + U.proj k.val =
        y + U.proj (k.val - p.val) by rw [map_sub]; abel]
    exact h p k

end SigmaModel.LiftGluingTools
