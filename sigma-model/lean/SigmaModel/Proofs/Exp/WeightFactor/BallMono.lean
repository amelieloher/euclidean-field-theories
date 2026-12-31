module

public import SigmaModel.Defs.Exp.Place

/-! # Monotonicity of the finite plane ball used in the selection supports (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

open Classical in
/-- Increase the radius of a finite lattice ball. -/
theorem planeBall_mono {c : Lattice} {r R : ℝ} (h : r ≤ R) :
    planeBall c r ⊆ planeBall c R := by
  intro z hz
  unfold planeBall at hz ⊢
  obtain ⟨hbox, hdist⟩ := Finset.mem_filter.mp hz
  refine Finset.mem_filter.mpr ⟨?_, hdist.trans h⟩
  apply Finset.Icc_subset_Icc _ _ hbox
  · intro i
    have hc : (⌈r⌉₊ : ℤ) ≤ ⌈R⌉₊ := by exact_mod_cast Nat.ceil_mono h
    dsimp
    omega
  · intro i
    have hc : (⌈r⌉₊ : ℤ) ≤ ⌈R⌉₊ := by exact_mod_cast Nat.ceil_mono h
    dsimp
    omega

end SigmaModel.WeightFactor
