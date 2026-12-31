module

public import SigmaModel.Statements.Exp.AssemblyWeights

/-! Pointwise cover estimates for RestoredJoinMajorants (L7023–L7033). -/

public section

namespace SigmaModel

open Finset

/-- A regular signed cover is bounded at every key and configuration by its site budget. -/
theorem WeightFamily.IsRegular.norm_le_site {𝕜 : Type} [RCLike 𝕜] {G : Type}
    [AddCommGroup G] {n M : ℕ} {T : Periods G} {u s κ : ℝ} {K : WeightFamily 𝕜 n G}
    (h : K.IsRegular T M u s κ) (hs : 0 ≤ s) (P : Finset G) (J : Finset (EdgeOf G))
    (V : Config G n) : ‖K P J V‖ ≤ κ := by
  classical
  obtain ⟨N, hN, hsite⟩ := h.bound
  by_cases hz : K P J V = 0
  · rw [hz, norm_zero]
    simpa using hsite 0 ∅ (by simp)
  · obtain ⟨hJ, hP, _, _⟩ := h.active P J V hz
    obtain ⟨e, he⟩ := hJ
    have hy : e.1 ∈ P := hP (mem_union_left _ (mem_image_of_mem Prod.fst he))
    have hb : SiteLe T M s Prod.fst (fun p => N p.1 p.2) κ := hsite
    exact (hN P J V).trans (hb.apply_le hs
      (fun p => (norm_nonneg (K p.1 p.2 V)).trans (hN p.1 p.2 V)) (P, J) ⟨e.1, hy⟩)

end SigmaModel
