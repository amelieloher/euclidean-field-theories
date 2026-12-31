module

public import YMFlow.Lib.Taylor.Taylor17
public import YMFlow.Paper.Defs.AppBGraph
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import YMFlow.M3.Proofs.Graphs.Cell
public import YMFlow.M3.Proofs.Graphs.Loc
public import YMFlow.Lib.LatticeSym.LatticeSym02
public import YMFlow.Lib.Poly.Poly02
public import YMFlow.Lib.Graphs.RAA3

/-!
# x.graphs, stage 3d: sums with the kernel of `𝒟_U(0)`
-/

@[expose] public section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow
open scoped Classical ENNReal

variable {N : ℕ} {R : Type} [CommRing R]

theorem repC_bs (g : SU N) (α β : LieIdx N) : (repC N).Ad g (bs β) α = adSUMat g α β := by
  rw [repC_apply]
  simp [bs_apply]

/-! ## Sums over labels at a given point -/

/-! ## `𝒟` and `𝒟*` -/

/-- A column of `𝒟` is `𝒟` of a basis vector at a point. -/
theorem gaugeDKer_single (U : Field R (SU N)) (e : Link R) (γ : LieIdx N) (y : Pt R) (β : LieIdx N) :
    gaugeDKer U 0 (e, γ) (y, β) = ((repC N).Ad (U e) ((Pi.single y (bs β) : Pt R → CV N) e.tgt) -
      (Pi.single y (bs β) : Pt R → CV N) e.1) γ := by
  rw [gaugeDKer_zero, PiLp.sub_apply]
  congr 1
  · by_cases h : e.tgt = y
    · rw [if_pos h, h, Pi.single_eq_same, repC_bs]
    · rw [if_neg h, Pi.single_eq_of_ne h, map_zero]; rfl
  · by_cases h : e.1 = y
    · rw [h, Pi.single_eq_same, bs_apply]; simp
    · rw [Pi.single_eq_of_ne h, if_neg fun h' => h h'.1]; rfl

theorem DDk_col (U : Field R (SU N)) (x y : Pt R) (α β : LieIdx N) :
    DDk U (x, α) (y, β) = DDf U (Pi.single y (bs β)) x α := by
  unfold DDk
  rw [(hasSum_Dstar U x α fun i => gaugeDKer U 0 i (y, β)).tsum_eq, ← DDf_eq]
  simp only [gaugeDKer_single]

/-! ## Functionals of functions at a point -/

omit [CommRing R] in
theorem hasSum_functional (G : XF R (CV N) →L[ℝ] ℝ) (w : XF R (CV N)) (F : Finset (Pt R)) (hF : ∀ z ∉ F, w z = 0) :
    HasSum (fun τ : Pt R × LieIdx N => G (ptX τ.1 (bs τ.2)) * w τ.1 τ.2) (G w) := by
  have h := hasSum_sum_of_ne_finset_zero (f := fun τ : Pt R × LieIdx N => G (ptX τ.1 (bs τ.2)) * w τ.1 τ.2)
    (s := F ×ˢ (Finset.univ : Finset (LieIdx N))) (L := .unconditional _) fun τ hτ => by
      have : τ.1 ∉ F := fun h => hτ (Finset.mem_product.2 ⟨h, Finset.mem_univ _⟩)
      rw [hF _ this]; simp
  have e1 : w = ∑ τ ∈ F ×ˢ (Finset.univ : Finset (LieIdx N)), (w τ.1 τ.2) • ptX τ.1 (bs τ.2) := by
    apply lp.ext
    funext z
    rw [lp.coeFn_sum, Finset.sum_apply]
    ext α
    rw [sum_coord]
    simp only [lp.coeFn_smul, Pi.smul_apply, ptX_apply, Finset.sum_product]
    by_cases hz : z ∈ F
    · rw [Finset.sum_eq_single z (fun y _ hy => ?_) fun h => absurd hz h]
      · simp [bs_apply]
      · refine Finset.sum_eq_zero fun β _ => ?_
        rw [if_neg hy.symm, smul_zero]; rfl
    · rw [hF z hz]
      refine (Finset.sum_eq_zero fun y hy => Finset.sum_eq_zero fun β _ => ?_).symm
      rw [if_neg fun h : z = y => hz (h ▸ hy), smul_zero]; rfl
  have e2 : G w = ∑ τ ∈ F ×ˢ (Finset.univ : Finset (LieIdx N)), G (ptX τ.1 (bs τ.2)) * w τ.1 τ.2 := by
    conv_lhs => rw [e1, map_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [e2]
  exact h

end YMFlow.M3.Proofs.Graphs
