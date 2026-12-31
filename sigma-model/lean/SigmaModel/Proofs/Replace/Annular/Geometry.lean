module

public import SigmaModel.Defs.Replace.Energy
public import SigmaModel.Proofs.Compact.PassExtension.Geometry
public import SigmaModel.Proofs.Compact.Increment.Geometry

/-! Local geometry for the replacement of P2:L1411–1425. -/

public section

namespace SigmaModel.Replace

open Compact

theorem insideBonds_mem {R : ℕ} {A : Finset (Site R R)} {e : Bond R} :
    e ∈ insideBonds A ↔ e.1 ∈ A ∧ e.tip ∈ A := by
  simp [insideBonds]

theorem annular_insideBonds_mono {R : ℕ} {A B : Finset (Site R R)} (h : A ⊆ B) :
    insideBonds A ⊆ insideBonds B := by
  intro e he
  exact insideBonds_mem.mpr ⟨h (insideBonds_mem.mp he).1, h (insideBonds_mem.mp he).2⟩

theorem boundaryBonds_subset {R : ℕ} (x : Site R R) (m : ℕ) :
    boundaryBonds x m ⊆ insideBonds (ball x m) :=
  annular_insideBonds_mono Finset.sdiff_subset

theorem edge_touches_inner {R : ℕ} [NeZero R] (x : Site R R) (m : ℕ)
    (hm : 1 ≤ m) (e : Bond R)
    (he : e.1 ∈ ball x (m-1) ∨ e.tip ∈ ball x (m-1)) :
    e ∈ insideBonds (ball x m) := by
  have hd := Bg.PathGeometry.dist_step_le e
  have hmax := (CompactPass.maxDist_le_dist e.1 e.tip).trans hd
  rw [insideBonds_mem, CompactPass.mem_ball_iff, CompactPass.mem_ball_iff]
  simp only [CompactPass.mem_ball_iff] at he
  rcases he with h|h
  · have ht := ScreenChains.maxDist_triangle x e.1 e.tip
    omega
  · have ht := ScreenChains.maxDist_triangle x e.tip e.1
    rw [ScreenChains.maxDist_comm e.tip e.1] at ht
    omega

theorem chord_eq_outside_inner {R n : ℕ} [NeZero R] (x : Site R R) (m : ℕ)
    (hm : 1 ≤ m) (q v : Config (Site R R) n)
    (hv : ∀ y ∉ ball x (m-1), v y = q y)
    (e : Bond R) (he : e ∉ insideBonds (ball x m)) :
    chord v e = chord q e := by
  have h₁ : e.1 ∉ ball x (m-1) := fun h => he (edge_touches_inner x m hm e (Or.inl h))
  have h₂ : e.tip ∉ ball x (m-1) := fun h => he (edge_touches_inner x m hm e (Or.inr h))
  unfold chord
  rw [hv _ h₁, hv _ h₂]

theorem sdiff_sum_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset ι) (f g : ι → ℝ) (h : ∀ i ∉ A, f i = g i) :
    ∑ i, f i - ∑ i, g i = (∑ i ∈ A, f i) - ∑ i ∈ A, g i := by
  have he : ∑ i ∈ Finset.univ \ A, f i = ∑ i ∈ Finset.univ \ A, g i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact h i (Finset.mem_sdiff.mp hi).2
  have h₁ := Finset.sum_sdiff (f := f) (Finset.subset_univ A)
  have h₂ := Finset.sum_sdiff (f := g) (Finset.subset_univ A)
  linarith

end SigmaModel.Replace
