module

public import SigmaModel.Proofs.Drift.MapRegularity.PlaneActionLimits
public import SigmaModel.Proofs.Drift.MapRegularity.PlaneShapeLimit
public import SigmaModel.Proofs.Drift.MapRegularity.CorrectionExpansion

/-!
# Pointwise plane correction limit, L2302 and L2343–2347.

The common connected graph majorant gives convergence of each diagram.
Finite summation then gives the limit of both corrections.
-/

public section

open Filter Finset
open scoped Topology Matrix

namespace SigmaModel.DriftMapRegularity

theorem family_shape_limit {m : ℕ} {α : Type*} [Fintype α]
    (S : α → DiagramShape (m+1))
    (N : ℕ → ℕ) [∀ q, NeZero (N q)] (hN : Tendsto N atTop atTop)
    (I : Fin (m+1) → Lattice)
    (K : ∀ q (s : α), Fin (S s).edges → (Fin (S s).internal ⊕ Fin (m+1) →
      Site (N q) (N q)) → ℝ)
    (a : ℝ) (ha : 0 < a) (B : (s : α) → Fin (S s).edges → ℝ)
    (hB : ∀ s e, 0 ≤ B s e)
    (hb : ∀ q s e x, let P := Periods.square (N q) (N q)
      |K q s e x| ≤ B s e * Real.exp (-a * P.dist (x ((S s).source e)) (x ((S s).target e))))
    (hl : ∀ s e (x : Fin (S s).internal ⊕ Fin (m+1) → Lattice), ∃ V,
      Tendsto (fun q => K q s e ((Periods.square (N q) (N q)).proj ∘ x)) atTop (𝓝 V)) :
    ∃ V, Tendsto (fun q => ∑ s, ∑ z : Fin (S s).internal → Site (N q) (N q),
      ∏ e, K q s e (Sum.elim z ((Periods.square (N q) (N q)).proj ∘ I))) atTop (𝓝 V) := by
  have H (s : α) := tends_shape_value (S s) N hN I (fun q => K q s) ha (B s)
    (hB s) (fun q => hb q s) (hl s)
  choose V hV using H
  exact ⟨∑ s, V s, tendsto_finsetSum _ fun s _ => hV s⟩

end SigmaModel.DriftMapRegularity
