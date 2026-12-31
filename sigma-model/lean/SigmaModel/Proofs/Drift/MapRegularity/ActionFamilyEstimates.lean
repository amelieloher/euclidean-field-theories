module

public import SigmaModel.Proofs.Drift.MapRegularity.FamilyBounds

/-!
# Estimates on all action diagrams, L2343–2348

Uniform kernel bounds apply to every shape in the two expectation
families and the connected covariance family.
-/

@[expose] public section

open Classical Finset
open scoped ENNReal

namespace SigmaModel.DriftMapRegularity

noncomputable section

variable {g : StepGrid} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] {d m k r n : ℕ}

omit [Fintype X] [Fintype Y] [DecidableEq X] in
theorem single_family_kernel_bounds (hg : g.IsLawful)
    (P : Periods X) (Q : Periods Y) (hPQ : P.IsCoarse g Q) (hm : 0 < m)
    (T T' : DriftTensor d X m) {a h B δ M : ℝ} (ha : 0 < a) (hh : 0 ≤ h)
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hM : 1 ≤ M) (hscale : a * m ≤ h * g.side)
    (hT : driftTensorNorm P.dist h T ≤ ENNReal.ofReal B)
    (hT' : driftTensorNorm P.dist h T' ≤ ENNReal.ofReal B)
    (hD : driftTensorNorm P.dist h (T' - T) ≤ ENNReal.ofReal δ)
    (Pr : ℝ → Matrix X Y ℝ) (C : ℝ → Matrix X X ℝ) (u : ℝ)
    (hu : u ∈ Set.Icc (-1) 2) (p q : ℝ) (w : Fin r → Amb d) (hw : ∀ i, ‖w i‖ ≤ 1)
    (hPr : ∀ x y, ContDiffAt ℝ n (fun t => Pr t x y) u)
    (hC : ∀ x y, ContDiffAt ℝ n (fun t => C t x y) u)
    (hPrb : ∀ j ≤ n, ∀ x y k, |iteratedDeriv j (fun t => Pr t
      (ObsEnergy.blockSiteEquiv hg hPQ (x,k)) y) u| ≤ M * Real.exp (-a * Q.dist x y) * δ^j)
    (hCb : ∀ j ≤ n, ∀ x y k l, |iteratedDeriv j (fun t => C t
      (ObsEnergy.blockSiteEquiv hg hPQ (x,k)) (ObsEnergy.blockSiteEquiv hg hPQ (y,l))) u| ≤
      M * Real.exp (-a * Q.dist x y) * δ^j) :
    let S := actionSingleShape (r := r) (k := k) (J := g.block) (d := d) hm
    let K := fun s => actionSingleKernel hm s (fun k => g.weight k.val)
      (ObsEnergy.blockSiteEquiv hg hPQ) Q.dist a
      (fun t I w => affineLine (T I w) (T' I w) t) p q Pr C w
    let W := fun s => actionSingleBudget hm s a B p q M
    (∀ s e, 0 ≤ W s e) ∧
    (∀ s e x, ContDiffAt ℝ n (fun t => K s e t x) u) ∧
    (∀ s e x j, j ≤ n → |iteratedDeriv j (fun t => K s e t x) u| ≤
      W s e * Real.exp (-a * Q.dist (x ((S s).source e)) (x ((S s).target e))) * δ^j) := by
  intro S K W
  obtain ⟨_, _, hmetric⟩ := TorusSiteDist.proof
  let site := ObsEnergy.blockSiteEquiv hg hPQ
  let ω := fun k : g.block => g.weight k.val
  let f (s : ActionChoice g.block d m k) (t : ℝ) (z : Fin (actionVertex s).sites → Y) :=
    actionVertexCoeff ω site (fun I w => affineLine (T I w) (T' I w) t) p q s z
  have hs (s : ActionChoice g.block d m k) (z : Fin (actionVertex s).sites → Y) :
      ContDiffAt ℝ n (fun t => f s t z) u := by
    simp_rw [f, action_coeff_affine]
    exact affine_line_smooth _ _ _ _
  have hb (s : ActionChoice g.block d m k) (z : Fin (actionVertex s).sites → Y) (j : ℕ) :
      |iteratedDeriv j (fun t => f s t z) u| ≤ actionBudget hm a B p q s *
        Real.exp (-a * wickStarLength (fun _ : Unit => actionRoot hm s) (fun _ => ())
          Q.dist z) * δ^j :=
    action_coeff_bound hg P Q hPQ hm T T' ha.le hh hB hδ hscale hT hT' hD p q u hu j s z
  have hkernel (s : ActionSingle g.block d m k r) :=
    fixed_shape_kernel_bounds s.2.2 (actionVertex s.1).layout (actionRoot hm s.1)
      (fun _ : Unit => actionRoot hm s.1) (fun _ => ()) (wick_graph_single _ _ _ _)
      Q.dist (hmetric Y Q).self a site (f s.1) Pr C w hw u δ
      (actionBudget hm a B p q s.1) M hδ hM (hs s.1) hPr hC
      (fun z j _ => hb s.1 z j) (fun x y k j hj => hPrb j hj x y k)
      (fun x y k l j hj => hCb j hj x y k l)
  exact ⟨fun s e => fixed_budget_nonneg s.2.2
    (actionBudget_nonneg hm a B p q s.1) (zero_le_one.trans hM) e,
    fun s => (hkernel s).1, fun s => (hkernel s).2⟩


omit [Fintype X] [Fintype Y] [DecidableEq X] in
theorem joined_family_kernel_bounds (hg : g.IsLawful)
    (P : Periods X) (Q : Periods Y) (hPQ : P.IsCoarse g Q) (hm : 0 < m)
    (T T' : DriftTensor d X m) {a h B δ M : ℝ} (ha : 0 < a) (hh : 0 ≤ h)
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hM : 1 ≤ M) (hscale : a * m ≤ h * g.side)
    (hT : driftTensorNorm P.dist h T ≤ ENNReal.ofReal B)
    (hT' : driftTensorNorm P.dist h T' ≤ ENNReal.ofReal B)
    (hD : driftTensorNorm P.dist h (T' - T) ≤ ENNReal.ofReal δ)
    (Pr : ℝ → Matrix X Y ℝ) (C : ℝ → Matrix X X ℝ) (u : ℝ)
    (hu : u ∈ Set.Icc (-1) 2) (p q : ℝ) (w : Fin r → Amb d) (hw : ∀ i, ‖w i‖ ≤ 1)
    (hPr : ∀ x y, ContDiffAt ℝ n (fun t => Pr t x y) u)
    (hC : ∀ x y, ContDiffAt ℝ n (fun t => C t x y) u)
    (hPrb : ∀ j ≤ n, ∀ x y k, |iteratedDeriv j (fun t => Pr t
      (ObsEnergy.blockSiteEquiv hg hPQ (x,k)) y) u| ≤ M * Real.exp (-a * Q.dist x y) * δ^j)
    (hCb : ∀ j ≤ n, ∀ x y k l, |iteratedDeriv j (fun t => C t
      (ObsEnergy.blockSiteEquiv hg hPQ (x,k)) (ObsEnergy.blockSiteEquiv hg hPQ (y,l))) u| ≤
      M * Real.exp (-a * Q.dist x y) * δ^j) :
    let S := actionJoinedShape (r := r) (k := k) (J := g.block) (d := d) hm
    let K := fun s => actionJoinedKernel hm s (fun k => g.weight k.val)
      (ObsEnergy.blockSiteEquiv hg hPQ) Q.dist a
      (fun t I w => affineLine (T I w) (T' I w) t) p q Pr C w
    let W := fun s => actionJoinedBudget hm s n a B p q M
    (∀ s e, 0 ≤ W s e) ∧
    (∀ s e x, ContDiffAt ℝ n (fun t => K s e t x) u) ∧
    (∀ s e x j, j ≤ n → |iteratedDeriv j (fun t => K s e t x) u| ≤
      W s e * Real.exp (-a * Q.dist (x ((S s).source e)) (x ((S s).target e))) * δ^j) := by
  intro S K W
  obtain ⟨_, _, hmetric⟩ := TorusSiteDist.proof
  let site := ObsEnergy.blockSiteEquiv hg hPQ
  let ω := fun k : g.block => g.weight k.val
  let f (s : ActionChoice g.block d m k) (t : ℝ) (z : Fin (actionVertex s).sites → Y) :=
    actionVertexCoeff ω site (fun I w => affineLine (T I w) (T' I w) t) p q s z
  have hs (s : ActionChoice g.block d m k) (z : Fin (actionVertex s).sites → Y) :
      ContDiffAt ℝ n (fun t => f s t z) u := by
    simp_rw [f, action_coeff_affine]
    exact affine_line_smooth _ _ _ _
  have hb (s : ActionChoice g.block d m k) (z : Fin (actionVertex s).sites → Y) (j : ℕ) :
      |iteratedDeriv j (fun t => f s t z) u| ≤ actionBudget hm a B p q s *
        Real.exp (-a * wickStarLength (fun _ : Unit => actionRoot hm s) (fun _ => ())
          Q.dist z) * δ^j :=
    action_coeff_bound hg P Q hPQ hm T T' ha.le hh hB hδ hscale hT hT' hD p q u hu j s z
  have hkernel (s : ActionJoined g.block d m k r) :=
    fixed_shape_kernel_bounds s.2.2.2.2 ((actionVertex s.1).joinLayout (actionVertex s.2.1))
      (Sum.inl (actionRoot hm s.1))
      (positionRoots (actionVertex s.1) (actionVertex s.2.1)
        (actionRoot hm s.1) (actionRoot hm s.2.1))
      (positionGroup (actionVertex s.1) (actionVertex s.2.1))
      (joined_layout_connected _ _ s.2.2 _ _)
      Q.dist (hmetric Y Q).self a site
      (fun t z => f s.1 t (z ∘ Sum.inl) * f s.2.1 t (z ∘ Sum.inr)) Pr C w hw u δ
      (actionBudget hm a B p q s.1 * actionBudget hm a B p q s.2.1 * (2 : ℝ)^n)
      M hδ hM
      (fun z => (hs s.1 (z ∘ Sum.inl)).mul (hs s.2.1 (z ∘ Sum.inr))) hPr hC
      (fun z j hj => by
        have ht := joined_coefficient_bound (f s.1) (f s.2.1) (actionRoot hm s.1)
          (actionRoot hm s.2.1) Q.dist z u a δ
          (actionBudget hm a B p q s.1) (actionBudget hm a B p q s.2.1) hδ
          (actionBudget_nonneg hm a B p q s.1) (actionBudget_nonneg hm a B p q s.2.1)
          (hs _ _) (hs _ _) (fun j _ => hb _ _ j) (fun j _ => hb _ _ j) j hj
        simpa only [wickStarLength, Fintype.sum_sum_type, positionRoots, positionGroup,
          Sum.elim_inl, Sum.elim_inr, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false] using ht)
      (fun x y k j hj => hPrb j hj x y k)
      (fun x y k l j hj => hCb j hj x y k l)
  exact ⟨fun s e => fixed_budget_nonneg s.2.2.2.2
    (mul_nonneg (mul_nonneg (actionBudget_nonneg hm a B p q s.1)
      (actionBudget_nonneg hm a B p q s.2.1)) (by positivity))
    (zero_le_one.trans hM) e, fun s => (hkernel s).1, fun s => (hkernel s).2⟩

end

end SigmaModel.DriftMapRegularity


