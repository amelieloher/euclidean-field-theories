module

public import SigmaModel.Proofs.Step.WindowRetained.PlaneQuadPath
public import SigmaModel.Proofs.Step.LowExpansion.PlaneInputs
public import SigmaModel.Proofs.Step.LowExpansion.PlaneKernel
public import SigmaModel.Proofs.Step.LowKernels.KernelEstimates

/-! Entry bounds of the physical coefficients from the short kernel norms,
LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical LowExpansionAux

/-- Each entry is bounded by the weighted row sum if the distances are nonnegative. -/
theorem kernel_entry_absolute {A D : Type} {f d : A → D → ℝ} {a R C : ℝ}
    (h : KernelLe d a f R C) (ha : 0 ≤ a) (hR : 0 ≤ R)
    (hd : ∀ i j, 0 ≤ d i j) (i : A) (j : D) : |f i j| ≤ R :=
  (LowKernelEstimates.kernel_entry h i j).trans
    (mul_le_of_le_one_right hR (Real.exp_le_one_iff.mpr (by
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (hd i j))))

theorem regional_quad_kernel {n : ℕ} (X₀ : StepData) (B : Finset Lattice)
    (K c : ℝ) (hK : 0 ≤ K) (hc : 0 ≤ c) (hkin : |Real.sqrt X₀.S.c₀| ≤ K)
    (hS : X₀.shortO.SmallOn X₀.g Periods.plane Periods.plane c K) :
    QuadraticKernelBound (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B K := by
  constructor
  · exact hkin
  · intro e f
    rw [plane_ker_eq]
    exact kernel_entry_absolute hS.root hc hK (fun _ _ => Tools.dist_nonneg _ _ _) e f
  · intro e f
    rw [plane_ker_eq]
    exact kernel_entry_absolute hS.root' hc hK (fun _ _ => Tools.dist_nonneg _ _ _) e f
  · intro i j
    rw [plane_ker_eq]
    exact kernel_entry_absolute hS.isoM hc hK (fun _ _ => Tools.dist_nonneg _ _ _) _ _
  · intro i j
    rw [plane_ker_eq]
    exact kernel_entry_absolute hS.isoN hc hK (fun _ _ => Tools.dist_nonneg _ _ _) _ _

/-- A finite absolute row sum controls each individual coefficient. -/
theorem entry_of_finite_mass {A D : Type} {f : A → D → ℝ} {K : ℝ}
    (hf : FiniteKernelRows f) (hK : ∀ i, ∑' j, |f i j| ≤ K) (i : A) (j : D) :
    |f i j| ≤ K := by
  let S := (hf i).toFinset
  have hs : Summable (fun k => |f i k|) := summable_of_ne_finset_zero (s := S) (by
    intro k hk
    have hz : f i k = 0 := by
      by_contra h
      exact hk ((Set.Finite.mem_toFinset (hf i)).mpr h)
    simp [hz])
  exact (hs.le_tsum j (fun _ _ => abs_nonneg _)).trans (hK i)

theorem regional_row_entries {n : ℕ} {X₀ : StepData} {K : ℝ}
    (P : PlaneInputs n X₀ K) :
    let X := X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
    (∀ i x, |X.rowK i x| ≤ K) ∧ (∀ x y, |X.prec x y| ≤ K) := by
  intro X
  constructor
  · intro i x
    rw [← short_full_eq]
    exact entry_of_finite_mass P.stencil.full P.mass.full i x
  · intro x y
    rw [← short_prec_eq]
    exact entry_of_finite_mass P.stencil.prec P.mass.prec x y

end SigmaModel.WindowRetained
