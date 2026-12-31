module

public import SigmaModel.Proofs.Drift.MapRegularity.JoinedDiagrams
public import SigmaModel.Proofs.Drift.MapRegularity.TensorVertexBounds

/-!
# Correction shape families for `DriftMapRegularity`

L2257–2270 and L2343. All action choices, contracted slot subsets,
pairings and permutations are independent of the quotient.
-/

@[expose] public section

open Finset

namespace SigmaModel.DriftMapRegularity

noncomputable section

abbrev ActionSingle (J : Type) (d m k r : ℕ) :=
  (s : ActionChoice J d m k) × SingleChoices (actionVertex s) r

abbrev ActionJoined (J : Type) (d m k r : ℕ) :=
  (s : ActionChoice J d m k) × (t : ActionChoice J d m k) ×
    JoinedChoices (actionVertex s) (actionVertex t) r

def actionSingleShape {J : Type} {d m k r : ℕ} (hm : 0 < m)
    (s : ActionSingle J d m k r) : DiagramShape r :=
  singleShape (actionVertex s.1) (actionRoot hm s.1) s.2

def actionJoinedShape {J : Type} {d m k r : ℕ} (hm : 0 < m)
    (s : ActionJoined J d m k r) : DiagramShape r :=
  joinedShape (actionVertex s.1) (actionVertex s.2.1) s.2.2
    (actionRoot hm s.1) (actionRoot hm s.2.1)

def actionSingleKernel {J X Y : Type} [Fintype J] [DecidableEq J] [DecidableEq Y]
    {d m k r : ℕ} (hm : 0 < m) (s : ActionSingle J d m k r)
    (ω : J → ℝ) (site : Y × J → X) (dist : Y → Y → ℝ) (a : ℝ)
    (T : ℝ → DriftTensor d X m) (p q : ℝ) (P : ℝ → Matrix X Y ℝ) (C : ℝ → Matrix X X ℝ)
    (w : Fin r → Amb d) :
    Fin (actionSingleShape hm s).edges → ℝ →
      (Fin (actionSingleShape hm s).internal ⊕ Fin r → Y) → ℝ :=
  singleKernels (actionVertex s.1) (actionRoot hm s.1) s.2 dist a site
    (fun u => actionVertexCoeff ω site (T u) p q s.1) P C w

def actionJoinedKernel {J X Y : Type} [Fintype J] [DecidableEq J] [DecidableEq Y]
    {d m k r : ℕ} (hm : 0 < m) (s : ActionJoined J d m k r)
    (ω : J → ℝ) (site : Y × J → X) (dist : Y → Y → ℝ) (a : ℝ)
    (T : ℝ → DriftTensor d X m) (p q : ℝ) (P : ℝ → Matrix X Y ℝ) (C : ℝ → Matrix X X ℝ)
    (w : Fin r → Amb d) :
    Fin (actionJoinedShape hm s).edges → ℝ →
      (Fin (actionJoinedShape hm s).internal ⊕ Fin r → Y) → ℝ :=
  joinedKernels (actionVertex s.1) (actionVertex s.2.1) s.2.2
    (actionRoot hm s.1) (actionRoot hm s.2.1) dist a site
    (fun u z => actionVertexCoeff ω site (T u) p q s.1 (z ∘ Sum.inl) *
      actionVertexCoeff ω site (T u) p q s.2.1 (z ∘ Sum.inr)) P C w

theorem action_single_diagrams_eq {J X Y : Type} [Fintype J] [DecidableEq J]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {d m k r : ℕ} (hm : 0 < m) (ω : J → ℝ) (site : Y × J → X)
    (dist : Y → Y → ℝ) (a : ℝ) (T : ℝ → DriftTensor d X m) (p q : ℝ)
    (P : ℝ → Matrix X Y ℝ) (C : ℝ → Matrix X X ℝ) (base : X)
    (I : Fin r → Y) (w : Fin r → Amb d) (u : ℝ) :
    (∑ s : PlacedVertex J Y d m k, actionWickCoeff ω site (T u) p q s *
      (actionWickVertex site (P u) base s).momentJet (tangentCovariance d (C u))
        (fun i => Pi.single (I i) (w i))) =
      ∑ s : ActionSingle J d m k r, (actionSingleShape hm s).sumValue I
        (actionSingleKernel hm s ω site dist a T p q P C w) u := by
  classical
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  apply sum_congr rfl
  intro s _
  exact single_diagrams_eq (actionVertex s) (actionRoot hm s) dist a site base
    (fun u => actionVertexCoeff ω site (T u) p q s) P C I w u

theorem action_joined_diagrams_eq {J X Y : Type} [Fintype J] [DecidableEq J]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {d m k r : ℕ} (hm : 0 < m) (ω : J → ℝ) (site : Y × J → X)
    (dist : Y → Y → ℝ) (a : ℝ) (T : ℝ → DriftTensor d X m) (p q : ℝ)
    (P : ℝ → Matrix X Y ℝ) (C : ℝ → Matrix X X ℝ) (base : X)
    (I : Fin r → Y) (w : Fin r → Amb d) (u : ℝ) :
    (∑ s : PlacedVertex J Y d m k, ∑ t : PlacedVertex J Y d m k,
      (actionWickCoeff ω site (T u) p q s * actionWickCoeff ω site (T u) p q t) *
      (actionWickVertex site (P u) base s).covarianceJet (tangentCovariance d (C u))
        (actionWickVertex site (P u) base t) (fun i => Pi.single (I i) (w i))) =
      ∑ s : ActionJoined J d m k r, (actionJoinedShape hm s).sumValue I
        (actionJoinedKernel hm s ω site dist a T p q P C w) u := by
  classical
  simp_rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro s _
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  have he := joined_diagrams_eq (actionVertex s) (actionVertex t) (actionRoot hm s)
    (actionRoot hm t) dist a site base
    (fun u z => actionVertexCoeff ω site (T u) p q s (z ∘ Sum.inl) *
      actionVertexCoeff ω site (T u) p q t (z ∘ Sum.inr)) P C I w u
  simp only [Fintype.sum_sigma] at he
  exact he

end

end SigmaModel.DriftMapRegularity
