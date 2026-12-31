module

public import SigmaModel.Proofs.Drift.MapRegularity.LayoutDiagrams

/-!
# Single-vertex shape expansion for `DriftMapRegularity`

L2257–2269 and L2343. The two expectations use the same construction,
with a quartic or sextic vertex and its period-independent noise mask.
-/

@[expose] public section

open Finset

namespace SigmaModel.DriftMapRegularity

open Bg Bg.WickPairings

noncomputable section

def BlockVertex.noiseMask {J : Type} {d : ℕ} (A : BlockVertex J d) : Finset (Fin A.arity) :=
  univ.filter (fun i => (A.offset i).isLeft)

abbrev SingleChoices {J : Type} {d : ℕ} (A : BlockVertex J d) (m : ℕ) :=
  (N : A.noiseMask.powerset) ×
    FixedWickChoices (m := m) (univ \ N.val) N.val (fun _ => True)

def singleShape {J : Type} {d m : ℕ} (A : BlockVertex J d) (root : Fin A.sites)
    (s : SingleChoices A m) : DiagramShape m :=
  s.2.graph (A := A.layout) root (fun _ : Unit => root) (fun _ => ())
    (wick_graph_single root _ _ _)

def singleKernels {J X Y : Type} [DecidableEq Y] {d m : ℕ} (A : BlockVertex J d)
    (root : Fin A.sites) (s : SingleChoices A m) (dist : Y → Y → ℝ) (a : ℝ)
    (site : Y × J → X) (coeff : ℝ → (Fin A.sites → Y) → ℝ)
    (P : ℝ → Matrix X Y ℝ) (C : ℝ → Matrix X X ℝ) (w : Fin m → Amb d) :
    Fin (singleShape A root s).edges → ℝ →
      (Fin (singleShape A root s).internal ⊕ Fin m → Y) → ℝ :=
  s.2.kernels A.layout (fun _ : Unit => root) (fun _ => ()) dist a site coeff P C w

theorem single_diagrams_eq {J X Y : Type} [Fintype Y] [DecidableEq Y] [Fintype X]
    [DecidableEq X] {d m : ℕ} (A : BlockVertex J d) (root : Fin A.sites)
    (dist : Y → Y → ℝ) (a : ℝ) (site : Y × J → X) (base : X)
    (coeff : ℝ → (Fin A.sites → Y) → ℝ) (P : ℝ → Matrix X Y ℝ) (C : ℝ → Matrix X X ℝ)
    (I : Fin m → Y) (w : Fin m → Amb d) (u : ℝ) :
    (∑ z, coeff u z * (A.wickVertex site z (P u) base).momentJet
      (tangentCovariance d (C u)) (fun i => Pi.single (I i) (w i))) =
      ∑ s : SingleChoices A m, (singleShape A root s).sumValue I
        (singleKernels A root s dist a site coeff P C w) u := by
  classical
  rw [Fintype.sum_sigma]
  let f (z : Fin A.sites → Y) (U : Finset (Fin A.arity)) :=
    sumWeights (blockWeight (tangentCovariance d (C u)) (A.layout.index site z base)) U *
      slotJet (univ \ U) (fun i => slotMean (P u) (A.layout.coordinate site z i))
        (fun i => Pi.single (I i) (w i))
  have he (z : Fin A.sites → Y) :
      (A.wickVertex site z (P u) base).momentJet (tangentCovariance d (C u))
        (fun i => Pi.single (I i) (w i)) = ∑ N : A.noiseMask.powerset, f z N.val := by
    change (∑ U ∈ (A.wickVertex site z (P u) base).noise.powerset, f z U) = _
    rw [show (A.wickVertex site z (P u) base).noise = A.noiseMask from
      A.wickVertex_noise site z (P u) base]
    exact (sum_coe_sort A.noiseMask.powerset (f z)).symm
  simp_rw [he, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro N _
  let hN := fun i (hi : i ∈ N.val) =>
    (mem_filter.mp (mem_powerset.mp N.property hi : i ∈ A.noiseMask)).2
  simp_rw [show ∀ s : FixedWickChoices (m := m) (univ \ N.val) N.val (fun _ => True),
      (singleShape A root ⟨N, s⟩).sumValue I
        (singleKernels A root ⟨N, s⟩ dist a site coeff P C w) u = _
      from fun s => fixed_shape_value s A.layout hN root (fun _ : Unit => root) (fun _ => ())
        (wick_graph_single root _ _ _) dist a site base coeff P C I w u]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  have h (s : FixedWickChoices (m := m) (univ \ N.val) N.val (fun _ => True)) :
      (coeff u z * ∏ i, slotMean (P u) (A.layout.coordinate site z (s.legSlot i))
        (Pi.single (I i) (w i))) *
        (∏ p : s.Pairs, tangentCovariance d (C u)
          (A.layout.index site z base (s.endpoints p).1)
          (A.layout.index site z base (s.endpoints p).2)) =
        coeff u z * ((∏ i, slotMean (P u) (A.layout.coordinate site z (s.legSlot i))
          (Pi.single (I i) (w i))) *
          ∏ p : s.Pairs, tangentCovariance d (C u)
            (A.layout.index site z base (s.endpoints p).1)
            (A.layout.index site z base (s.endpoints p).2)) := mul_assoc _ _ _
  simp_rw [h, ← mul_sum]
  congr 1
  dsimp only [f]
  have ht := fixed_wick_shapes_sum (m := m) (univ \ N.val) N.val (fun _ => True)
    (tangentCovariance d (C u)) (A.layout.index site z base)
    (fun i => slotMean (P u) (A.layout.coordinate site z i))
    (fun i => Pi.single (I i) (w i))
  refine Eq.trans ?_ ht
  congr 1
  unfold sumWeights PairingChoices pairingWeight
  simp only [and_true, blockWeight]

end

end SigmaModel.DriftMapRegularity


