module

public import SigmaModel.Proofs.Drift.MapRegularity.LayoutBounds

/-!
# Shared Wick diagram estimate, L2343–2348

The coefficient bound and the bounds for prediction and covariance
are sufficient for both single and joined shapes.
-/

@[expose] public section

namespace SigmaModel.DriftMapRegularity

noncomputable section

open Finset Bg

variable {U S J X Y G : Type} {d m n : ℕ} [LinearOrder S] [Fintype U]
    {D N : Finset S} {allowed : Finpartition N → Prop} [DecidablePred allowed]

def FixedWickChoices.budget (s : FixedWickChoices (m := m) D N allowed)
    (B M : ℝ) : Fin (Fintype.card (WickEdges U (Fin m) s.Pairs)) → ℝ :=
  fun e => WickEdges.budget B (fun _ : Fin m => M) (fun _ : s.Pairs => M)
    ((Fintype.equivFin _).symm e)

theorem fixed_shape_kernel_bounds [DecidableEq Y]
    (s : FixedWickChoices (m := m) D N allowed) (A : WickLayout J d U S)
    (anchor : U) (root : G → U) (group : U → G)
    (hc : DiagramConnected (wickGraphSrc root group (A.position ∘ s.legSlot)
      (fun p => A.position (s.endpoints p).1))
      (wickGraphDst (fun p => A.position (s.endpoints p).2)))
    (dist : Y → Y → ℝ) (hzero : ∀ x, dist x x = 0) (a : ℝ)
    (site : Y × J → X) (coeff : ℝ → (U → Y) → ℝ)
    (P : ℝ → Matrix X Y ℝ) (C : ℝ → Matrix X X ℝ)
    (w : Fin m → Amb d) (hw : ∀ i, ‖w i‖ ≤ 1)
    (u δ B M : ℝ) (hδ : 0 ≤ δ) (hM : 1 ≤ M)
    (hs : ∀ z, ContDiffAt ℝ n (fun t => coeff t z) u)
    (hP : ∀ x y, ContDiffAt ℝ n (fun t => P t x y) u)
    (hC : ∀ x y, ContDiffAt ℝ n (fun t => C t x y) u)
    (hb : ∀ z j, j ≤ n → |iteratedDeriv j (fun t => coeff t z) u| ≤
      B * Real.exp (-a * wickStarLength root group dist z) * δ ^ j)
    (hPb : ∀ x y k j, j ≤ n → |iteratedDeriv j (fun t => P t (site (x,k)) y) u| ≤
      M * Real.exp (-a * dist x y) * δ ^ j)
    (hCb : ∀ x y k l j, j ≤ n →
      |iteratedDeriv j (fun t => C t (site (x,k)) (site (y,l))) u| ≤
      M * Real.exp (-a * dist x y) * δ ^ j) :
    let H := s.graph (A := A) anchor root group hc
    let K := s.kernels A root group dist a site coeff P C w
    (∀ e x, ContDiffAt ℝ n (fun t => K e t x) u) ∧
    (∀ e x j, j ≤ n → |iteratedDeriv j (fun t => K e t x) u| ≤
      (s.budget (U := U) B M) e *
        Real.exp (-a * dist (x (H.source e)) (x (H.target e))) * δ ^ j) := by
  intro H K
  constructor
  · intro e x
    exact wick_edge_line_smooth root group (A.position ∘ s.legSlot) _ _ dist coeff
      (fun i t => A.leg site (P t) (s.legSlot i) (w i))
      (fun p t => A.contraction site (C t) (s.endpoints p).1 (s.endpoints p).2)
      u a _ n (hs _) (fun i => A.leg_smooth site P u hP _ _ _ _)
      (fun p => A.contraction_smooth site C u hC _ _ _ _) _
  · intro e x j hj
    exact wick_edge_line_bound anchor root group (A.position ∘ s.legSlot) _ _ dist hzero coeff
      (fun i t => A.leg site (P t) (s.legSlot i) (w i))
      (fun p t => A.contraction site (C t) (s.endpoints p).1 (s.endpoints p).2)
      u a δ hδ _ j B (fun _ => M) (fun _ => M) (hb _ j hj)
      (fun i => A.leg_bound site P dist hzero hδ hM j (fun x y k => hPb x y k j hj)
        _ _ (hw i) _ _)
      (fun p => A.contraction_bound site C dist hδ (zero_le_one.trans hM) j
        (fun x y k l => hCb x y k l j hj) _ _ _ _) _

end

end SigmaModel.DriftMapRegularity
