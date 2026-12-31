module

public import SigmaModel.Defs.Hist.Weights
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-!
# Functions of states in ambient coordinates

For p.cpt.history/smooth (P2:L1815, L1878). A function of a state `(q, V)` is read on nonzero
ambient vectors through `lift`; a map of states gives the ambient map `lift (coords ∘ T)`, whose
values are unit vectors. Also the operator norm of a jet from its values on single-site
directions.
-/

@[expose] public section

open Set Filter SigmaModel.Compact SigmaModel.Hist
open scoped Topology

namespace SigmaModel.HistoryTrial

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ} {E : Type*}

/-- Ambient vectors, none of which vanishes. -/
def nonzero (X Y : Type) (n : ℕ) : Set (X ⊕ Y → Amb n) :=
  ambientChart (univ : Set (Config (X ⊕ Y) n))

/-- Unit ambient vectors. -/
def units (X Y : Type) (n : ℕ) : Set (X ⊕ Y → Amb n) := {u | ∀ z, ‖u z‖ = 1}

def coords (r : State X Y n) : X ⊕ Y → Amb n := fun z => (joinState r z : Amb n)

noncomputable def unitDir (u : X ⊕ Y → Amb n) : X ⊕ Y → Amb n := fun z => hat (u z)

/-- The open set of ambient vectors over a set of states. -/
def amb (D : Set (State X Y n)) : Set (X ⊕ Y → Amb n) := ambientChart (splitState ⁻¹' D)

noncomputable def lift [Zero E] (h : State X Y n → E) : (X ⊕ Y → Amb n) → E :=
  normalizedExtension (h ∘ splitState)

omit [Fintype X] [Fintype Y] in
theorem mem_nonzero {u : X ⊕ Y → Amb n} : u ∈ nonzero X Y n ↔ ∀ z, u z ≠ 0 :=
  ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩

noncomputable def point (u : X ⊕ Y → Amb n) (hu : u ∈ nonzero X Y n) : State X Y n :=
  splitState fun z => unitSpin (u z) (mem_nonzero.mp hu z)

theorem isOpen_nonzero : IsOpen (nonzero X Y n) :=
  CompactLocalCentres.isOpen_ambientChart _ isOpen_univ

omit [Fintype X] [Fintype Y] in
theorem continuous_splitState : Continuous (splitState : Config (X ⊕ Y) n → State X Y n) :=
  (continuous_pi fun x => continuous_apply (Sum.inl x)).prodMk
    (continuous_pi fun y => continuous_apply (Sum.inr y))

theorem isOpen_amb {D : Set (State X Y n)} (hD : IsOpen D) : IsOpen (amb D) :=
  CompactLocalCentres.isOpen_ambientChart _ (hD.preimage continuous_splitState)

omit [Fintype X] [Fintype Y] in
theorem mem_amb {D : Set (State X Y n)} {u : X ⊕ Y → Amb n} :
    u ∈ amb D ↔ ∃ hu : u ∈ nonzero X Y n, point u hu ∈ D :=
  ⟨fun ⟨h, hD⟩ => ⟨mem_nonzero.mpr h, hD⟩, fun ⟨h, hD⟩ => ⟨mem_nonzero.mp h, hD⟩⟩

omit [Fintype X] [Fintype Y] in
theorem amb_sub_nonzero (D : Set (State X Y n)) : amb D ⊆ nonzero X Y n :=
  fun _ h => (mem_amb.mp h).1

omit [Fintype X] [Fintype Y] in
theorem amb_univ : amb (univ : Set (State X Y n)) = nonzero X Y n := rfl

omit [Fintype X] [Fintype Y] in
theorem coords_mem_units (r : State X Y n) : coords r ∈ units X Y n := fun z =>
  mem_sphere_zero_iff_norm.mp (joinState r z).2

omit [Fintype X] [Fintype Y] in
theorem units_sub_nonzero : units X Y n ⊆ nonzero X Y n := fun u hu =>
  mem_nonzero.mpr fun z h => by
    have := hu z
    rw [h, norm_zero] at this
    exact zero_ne_one this

omit [Fintype X] [Fintype Y] in
theorem isCompact_units : IsCompact (units X Y n) := by
  have h : units X Y n = Set.pi univ fun _ => Metric.sphere (0 : Amb n) 1 := by
    ext u
    simp [units]
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_sphere _ _

omit [Fintype X] [Fintype Y] in
theorem coords_mem_nonzero (r : State X Y n) : coords r ∈ nonzero X Y n :=
  units_sub_nonzero (coords_mem_units r)

omit [Fintype X] [Fintype Y] in
theorem point_coords (r : State X Y n) : point (coords r) (coords_mem_nonzero r) = r := by
  have h : (fun z => unitSpin (coords r z) (mem_nonzero.mp (coords_mem_nonzero r) z)) =
      joinState r := funext fun z => CompactLocalCentres.unitSpin_coe _ _
  unfold point
  rw [h]
  rfl

omit [Fintype X] [Fintype Y] in
theorem coords_point (u : X ⊕ Y → Amb n) (hu : u ∈ nonzero X Y n) :
    coords (point u hu) = unitDir u := by
  funext z
  cases z <;> rfl

omit [Fintype X] [Fintype Y] in
theorem coords_injective : Function.Injective (coords : State X Y n → X ⊕ Y → Amb n) := by
  intro r r' h
  have h1 : joinState r = joinState r' := funext fun z => Subtype.ext (congrFun h z)
  exact congrArg splitState h1

omit [Fintype X] [Fintype Y] in
theorem continuous_coords : Continuous (coords : State X Y n → X ⊕ Y → Amb n) := by
  refine continuous_pi fun z => ?_
  cases z with
  | inl x => exact continuous_subtype_val.comp ((continuous_apply x).comp continuous_fst)
  | inr y => exact continuous_subtype_val.comp ((continuous_apply y).comp continuous_snd)

omit [Fintype X] [Fintype Y] in
theorem coords_mem_amb {D : Set (State X Y n)} {r : State X Y n} (hr : r ∈ D) :
    coords r ∈ amb D :=
  mem_amb.mpr ⟨coords_mem_nonzero r, by rwa [point_coords]⟩

omit [Fintype X] [Fintype Y] in
theorem eq_coords_of_units {u : X ⊕ Y → Amb n} (hu : u ∈ units X Y n) :
    coords (point u (units_sub_nonzero hu)) = u := by
  rw [coords_point]
  funext z
  simp [unitDir, hat, hu z]

omit [Fintype X] [Fintype Y] in
theorem lift_apply [Zero E] (h : State X Y n → E) {u : X ⊕ Y → Amb n}
    (hu : u ∈ nonzero X Y n) : lift h u = h (point u hu) := by
  unfold lift normalizedExtension
  rw [dite_eq_left (mem_nonzero.mp hu)]
  rfl

omit [Fintype X] [Fintype Y] in
theorem lift_coords [Zero E] (h : State X Y n → E) (r : State X Y n) :
    lift h (coords r) = h r := by
  rw [lift_apply h (coords_mem_nonzero r), point_coords]

omit [Fintype X] [Fintype Y] in
theorem unitDir_mem_units {u : X ⊕ Y → Amb n} (hu : u ∈ nonzero X Y n) :
    unitDir u ∈ units X Y n := by
  rw [← coords_point u hu]
  exact coords_mem_units _

omit [Fintype X] [Fintype Y] in
theorem lift_unitDir [Zero E] (h : State X Y n → E) {u : X ⊕ Y → Amb n}
    (hu : u ∈ nonzero X Y n) : lift h u = lift h (unitDir u) := by
  rw [← coords_point u hu, lift_coords, lift_apply h hu]

theorem contDiffOn_unitDir :
    ContDiffOn ℝ (⊤ : ℕ∞) (unitDir : (X ⊕ Y → Amb n) → _) (nonzero X Y n) := by
  refine contDiffOn_pi.mpr fun z => ?_
  have hz : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : X ⊕ Y → Amb n => u z) (nonzero X Y n) :=
    (contDiff_apply ℝ (Amb n) z).contDiffOn
  exact ((hz.norm ℝ fun u hu => mem_nonzero.mp hu z).inv fun u hu =>
    norm_ne_zero_iff.mpr (mem_nonzero.mp hu z)).smul hz

/-! ### Jets from their values on single sites -/

/-- A multilinear map on configurations of vectors is bounded by its values on single sites. -/
theorem opNorm_le_single {Z V F : Type*} [Fintype Z] [DecidableEq Z] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => Z → V) F) {K : ℝ} (hK : 0 ≤ K)
    (H : ∀ (I : Fin k → Z) (v : Fin k → V), (∀ i, ‖v i‖ ≤ 1) →
      ‖M fun i => Pi.single (I i) (v i)‖ ≤ K) :
    ‖M‖ ≤ Fintype.card (Fin k → Z) * K := by
  refine M.opNorm_le_bound (by positivity) fun w => ?_
  have hw : M w = ∑ I : Fin k → Z, M fun i => Pi.single (I i) (w i (I i)) := by
    rw [← M.map_sum (fun i z => Pi.single z (w i z))]
    exact congrArg M (funext fun i => (Finset.univ_sum_single (w i)).symm)
  have hb : ∀ I : Fin k → Z, ‖M fun i => Pi.single (I i) (w i (I i))‖ ≤ K * ∏ i, ‖w i‖ := by
    intro I
    have he : (fun i => (Pi.single (I i) (w i (I i)) : Z → V)) =
        fun i => ‖w i‖ • (Pi.single (I i) (‖w i‖⁻¹ • w i (I i)) : Z → V) := by
      funext i
      rw [← Pi.single_smul]
      by_cases h0 : ‖w i‖ = 0
      · rw [norm_eq_zero.mp h0]
        simp
      · rw [smul_inv_smul₀ h0]
    rw [he, M.map_smul_univ, norm_smul, Real.norm_of_nonneg
      (Finset.prod_nonneg fun _ _ => norm_nonneg _), mul_comm]
    refine mul_le_mul_of_nonneg_right (H I _ fun i => ?_)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    rw [norm_smul, norm_inv, norm_norm]
    refine (mul_le_mul_of_nonneg_left (norm_le_pi_norm (w i) (I i))
      (inv_nonneg.mpr (norm_nonneg _))).trans inv_mul_le_one
  rw [hw]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun I _ => hb I).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_assoc]

end SigmaModel.HistoryTrial
