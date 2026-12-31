module

public import SigmaModel.Proofs.Mob.Radial.Counting
public import SigmaModel.Proofs.Mob.Radial.Translation
public import SigmaModel.Proofs.Spin.Smoothing.Geometry

/-!
# Supports of translated fields
L5227–L5231. The lifted-window count is uniform even after projecting
to a period and includes all overlaps.
-/

public section

namespace SigmaModel.MobRadialBounds

open MobRadialTranslation

theorem window_card (o : Lattice) (r : ℕ) : (spinWindow o r).card = (2*r+1)^2 := by
  rw [← SpinSmoothing.window_card]
  have he := Fintype.card_congr (windowShift 0 o r)
  simpa [Fintype.card_coe] using he.symm

theorem window_mono_radius (o : Lattice) {r R : ℕ} (h : r ≤ R) :
    spinWindow o r ⊆ spinWindow o R := by
  intro x hx
  simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
  intro i
  have := hx i
  omega

/-- A projected window is the translate of the projected window at zero. -/
theorem projected_window_translate {G : Type} [AddCommGroup G] [DecidableEq G]
    (T : Periods G) (o : Lattice) (r : ℕ) :
    (spinWindow o r).image T.proj =
      ((spinWindow 0 r).image T.proj).image (fun y => T.proj o + y) := by
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    have hx' : x-o ∈ spinWindow 0 r := by
      simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc, Pi.sub_apply,
        Pi.zero_apply] at hx ⊢
      intro i
      have := hx i
      omega
    exact Finset.mem_image.mpr ⟨T.proj (x-o),Finset.mem_image.mpr ⟨x-o,hx',rfl⟩,
      by simp⟩
  · intro hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    have hx' : x+o ∈ spinWindow o r := by
      simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc, Pi.add_apply,
        Pi.zero_apply] at hx ⊢
      intro i
      have := hx i
      omega
    exact Finset.mem_image.mpr ⟨x+o,hx',by simp [add_comm]⟩

/-- Count supports of a family of distinct projected centres. -/
theorem support_counts {G : Type} [AddCommGroup G] [DecidableEq G]
    (T : Periods G) (s : Finset Lattice)
    (hs : Set.InjOn T.proj (↑s : Set Lattice)) (r : ℕ) :
    (∀ x ∈ s, ((spinWindow x r).image T.proj).card ≤ (2*r+1)^2) ∧
    ∀ y : G, (s.filter fun x => y ∈ (spinWindow x r).image T.proj).card ≤ (2*r+1)^2 := by
  classical
  constructor
  · intro x _
    exact Finset.card_image_le.trans_eq (window_card x r)
  · intro y
    have heq : s.filter (fun x => y ∈ (spinWindow x r).image T.proj) =
        s.filter (fun x => y ∈ ((spinWindow 0 r).image T.proj).image
          (fun z => T.proj x + z)) := by
      apply Finset.filter_congr
      intro x hx
      rw [projected_window_translate T x r]
    rw [heq]
    have h : (s.filter fun x => y ∈
        ((spinWindow 0 r).image T.proj).image (fun z => T.proj x + z)).card ≤
        ((spinWindow 0 r).image T.proj).card := by
      apply Finset.card_le_card_of_injOn (fun x => y - T.proj x)
      · intro x hx
        obtain ⟨z,hz,he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).2
        change y - T.proj x ∈ _
        simpa [← he] using hz
      · intro x hx x' hx' h
        exact hs (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx').1
          (sub_right_injective h)
    exact h.trans (Finset.card_image_le.trans_eq (window_card 0 r))

end SigmaModel.MobRadialBounds

