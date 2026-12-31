module

public import SigmaModel.Proofs.Drift.MapRegularity.DiagramLimit
public import SigmaModel.Proofs.Drift.MapRegularity.DiagramFamily

/-!
# Shape limits on the plane, L2302 and L2343–2347

Each shape has a position-independent finite list of factors.
The common connected majorant transfers their pointwise limits through
the sum over all internal positions.
-/

public section

open Filter Finset
open scoped Topology

namespace SigmaModel.DriftMapRegularity

theorem tends_shape_value {m : ℕ} (S : DiagramShape (m + 1))
    (N : ℕ → ℕ) [∀ s, NeZero (N s)] (hN : Tendsto N atTop atTop)
    (I : Fin (m + 1) → Lattice)
    (K : ∀ q, Fin S.edges → (Fin S.internal ⊕ Fin (m + 1) → Site (N q) (N q)) → ℝ)
    {a : ℝ} (ha : 0 < a) (B : Fin S.edges → ℝ) (hB : ∀ e, 0 ≤ B e)
    (hb : ∀ q e x, let P := Periods.square (N q) (N q)
      |K q e x| ≤ B e * Real.exp (-a * P.dist (x (S.source e)) (x (S.target e))))
    (hl : ∀ e (x : Fin S.internal ⊕ Fin (m + 1) → Lattice),
      ∃ L, Tendsto (fun q => K q e ((Periods.square (N q) (N q)).proj ∘ x)) atTop (𝓝 L)) :
    ∃ L, Tendsto (fun q => ∑ z : Fin S.internal → Site (N q) (N q),
      ∏ e, K q e (Sum.elim z ((Periods.square (N q) (N q)).proj ∘ I))) atTop (𝓝 L) := by
  classical
  choose g hg using hl
  let f (q : ℕ) (z : Fin S.internal → Site (N q) (N q)) :=
    ∏ e, K q e (Sum.elim z ((Periods.square (N q) (N q)).proj ∘ I))
  let F (z : Fin S.internal → Lattice) := ∏ e, g e (Sum.elim z I)
  refine ⟨∑' z, F z, connected_diagram_sum_tendsto S.source S.target S.connected
    N hN I ha (prod_nonneg (s := univ) fun e _ => hB e) f F ?_ ?_⟩
  · intro z
    refine (tendsto_finsetProd _ fun e _ => hg e (Sum.elim z I)).congr fun q => ?_
    apply prod_congr rfl
    intro e _
    congr 1
    funext i
    cases i <;> rfl
  · intro q z
    dsimp only [f]
    rw [abs_prod]
    refine (prod_le_prod₀ (fun e _ => abs_nonneg _) (fun e _ => hb q e _)).trans_eq ?_
    rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum]
    rfl

end SigmaModel.DriftMapRegularity
