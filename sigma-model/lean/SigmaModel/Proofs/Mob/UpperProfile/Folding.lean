module

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! Folding finite arrays on an injectively projected support, L5658–L5660. -/

public section

namespace SigmaModel.MobUpperProfile

noncomputable section

/-- A folded finite array is unchanged at any lifted site of an injective support box. -/
theorem mapDomain_at {X Y : Type*} (p : X → Y) (S : Finset X) (f : X →₀ ℂ)
    (hf : f.support ⊆ S) (hp : Set.InjOn p (S : Set X)) {x : X} (hx : x ∈ S) :
    Finsupp.mapDomain p f (p x) = f x := by
  classical
  rw [Finsupp.mapDomain_apply, Finsupp.sum_of_support_subset f hf _ (by simp)]
  rw [Finset.sum_eq_single_of_mem x hx]
  · simp
  · intro y hy hne
    have h : p y ≠ p x := fun he => hne (hp hy hx he)
    simp [h]

theorem mapDomain_outside {X Y : Type*} [DecidableEq Y] (p : X → Y) (S : Finset X)
    (f : X →₀ ℂ) (hf : f.support ⊆ S) {y : Y} (hy : y ∉ S.image p) :
    Finsupp.mapDomain p f y = 0 :=
  Finsupp.notMem_support_iff.mp fun hh =>
    hy (Finset.mem_image.mpr (by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hh)
      exact ⟨x, hf hx, rfl⟩))

theorem mapDomain_normSq {X Y : Type*} [Fintype Y] (p : X → Y) (S : Finset X)
    (f : X →₀ ℂ) (hf : f.support ⊆ S) (hp : Set.InjOn p (S : Set X)) :
    (∑ y, ‖Finsupp.mapDomain p f y‖ ^ 2) = ∑ x ∈ S, ‖f x‖ ^ 2 := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (S.image p))
    (fun y _ hy => by rw [mapDomain_outside p S f hf hy]; simp),
    Finset.sum_image (fun x hx y hy he => hp hx hy he)]
  exact Finset.sum_congr rfl fun x hx => by rw [mapDomain_at p S f hf hp hx]

/-- A finitely supported squared norm can be summed on any containing box. -/
theorem sum_normSq_box {X : Type*} (f : X →₀ ℂ) (S : Finset X) (hf : f.support ⊆ S) :
    f.sum (fun _ z => ‖z‖ ^ 2) = ∑ x ∈ S, ‖f x‖ ^ 2 :=
  Finsupp.sum_of_support_subset f hf _ (by simp)

/-- Squared norm of a supported finite array, as a series. -/
theorem tsum_normSq_box {X : Type*} (f : X →₀ ℂ) (S : Finset X) (hf : f.support ⊆ S) :
    (∑' x, ‖f x‖ ^ 2) = ∑ x ∈ S, ‖f x‖ ^ 2 := by
  apply tsum_eq_sum
  intro x hx
  rw [Finsupp.notMem_support_iff.mp (fun hh => hx (hf hh)), norm_zero]
  norm_num

end

end SigmaModel.MobUpperProfile
