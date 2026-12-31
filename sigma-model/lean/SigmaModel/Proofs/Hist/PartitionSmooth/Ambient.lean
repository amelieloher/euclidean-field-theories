module

public import SigmaModel.Defs.Hist.Weights
public import SigmaModel.Proofs.Compact.LocalCentres.Radial
public import SigmaModel.Proofs.Hist.PartitionSmooth.Jets

/-!
# Ambient coordinates for functions of a state

General facts used for `HistoryPartitionSmooth` (P2:L1815, L1878): the normalized extension of
a function of two spin fields, the action of a map of states on the ambient space, and jet bounds
at unit points which follow from bounds on the derivatives at single sites.
-/

@[expose] public section

namespace SigmaModel.HistoryPartitionSmooth

open Set Filter LiftFlatScore Compact Hist
open scoped Topology

variable {X Y : Type} {n : ℕ} {E : Type*}

/-- The unit point of the ambient space which represents a state. -/
def amb (r : State X Y n) : X ⊕ Y → Amb n := fun z => (joinState r z : Amb n)

/-- A function of a state in ambient coordinates. -/
noncomputable def lift [Zero E] (f : State X Y n → E) : (X ⊕ Y → Amb n) → E :=
  normalizedExtension (f ∘ splitState)

/-- The ambient points with nonzero spins. -/
def nonzero (X Y : Type) (n : ℕ) : Set (X ⊕ Y → Amb n) := {v | ∀ z, v z ≠ 0}

/-- The ambient points with unit spins. -/
def unitPoints (X Y : Type) (n : ℕ) : Set (X ⊕ Y → Amb n) :=
  range (amb : State X Y n → _)

/-- The state represented by an ambient point. -/
noncomputable def stateOf (v : X ⊕ Y → Amb n) (h : v ∈ nonzero X Y n) : State X Y n :=
  splitState fun z => unitSpin (v z) (h z)

/-- The radial projection onto the unit points. -/
noncomputable def radial (v : X ⊕ Y → Amb n) : X ⊕ Y → Amb n := fun z => ‖v z‖⁻¹ • v z

/-- A map of states in ambient coordinates. -/
noncomputable def transport (T : State X Y n → State X Y n) (v : X ⊕ Y → Amb n) :
    X ⊕ Y → Amb n :=
  fun z => lift (fun r => (joinState (T r) z : Amb n)) v

theorem joinState_splitState (w : Config (X ⊕ Y) n) : joinState (splitState w) = w := by
  funext z
  cases z <;> rfl

theorem lift_of_mem [Zero E] (f : State X Y n → E) {v : X ⊕ Y → Amb n}
    (h : v ∈ nonzero X Y n) : lift f v = f (stateOf v h) := by
  have h' : ∀ z, v z ≠ 0 := h
  rw [lift, normalizedExtension, dite_eq_left h']
  rfl

theorem lift_of_notMem [Zero E] (f : State X Y n → E) {v : X ⊕ Y → Amb n}
    (h : v ∉ nonzero X Y n) : lift f v = 0 := by
  have h' : ¬ ∀ z, v z ≠ 0 := h
  rw [lift, normalizedExtension, dite_eq_right h']

theorem lift_amb [Zero E] (f : State X Y n → E) (r : State X Y n) : lift f (amb r) = f r := by
  exact CompactLocalCentres.normalizedExtension_coe (f ∘ splitState) (joinState r)

theorem amb_mem_nonzero (r : State X Y n) : amb r ∈ nonzero X Y n := fun z =>
  CompactLocalCentres.spin_ne_zero (joinState r z)

theorem unitPoints_subset : unitPoints X Y n ⊆ nonzero X Y n := by
  rintro _ ⟨r, rfl⟩
  exact amb_mem_nonzero r

theorem radial_eq_amb {v : X ⊕ Y → Amb n} (h : v ∈ nonzero X Y n) :
    radial v = amb (stateOf v h) := by
  funext z
  rw [amb, stateOf, joinState_splitState]
  rfl

theorem lift_radial [Zero E] (f : State X Y n → E) {v : X ⊕ Y → Amb n}
    (h : v ∈ nonzero X Y n) : lift f (radial v) = lift f v := by
  rw [radial_eq_amb h, lift_amb, lift_of_mem f h]

theorem transport_of_mem (T : State X Y n → State X Y n) {v : X ⊕ Y → Amb n}
    (h : v ∈ nonzero X Y n) : transport T v = amb (T (stateOf v h)) := by
  funext z
  exact lift_of_mem _ h

theorem transport_amb (T : State X Y n → State X Y n) (r : State X Y n) :
    transport T (amb r) = amb (T r) := by
  funext z
  exact lift_amb _ r

theorem mapsTo_transport (T : State X Y n → State X Y n) :
    MapsTo (transport T) (unitPoints X Y n) (unitPoints X Y n) := by
  rintro _ ⟨r, rfl⟩
  exact ⟨T r, (transport_amb T r).symm⟩

theorem lift_comp [Zero E] (f : State X Y n → E) (T : State X Y n → State X Y n)
    {v : X ⊕ Y → Amb n} (h : v ∈ nonzero X Y n) :
    lift (fun r => f (T r)) v = lift f (transport T v) := by
  rw [transport_of_mem T h, lift_amb, lift_of_mem _ h]

theorem mem_ambientChart_iff (D : Set (State X Y n)) (v : X ⊕ Y → Amb n) :
    v ∈ ambientChart (splitState ⁻¹' D) ↔ ∃ h : v ∈ nonzero X Y n, stateOf v h ∈ D :=
  Iff.rfl

theorem continuous_splitState :
    Continuous (splitState : Config (X ⊕ Y) n → State X Y n) :=
  (continuous_pi fun x => continuous_apply (Sum.inl x)).prodMk
    (continuous_pi fun y => continuous_apply (Sum.inr y))

theorem continuous_amb : Continuous (amb : State X Y n → _) := by
  refine continuous_pi fun z => ?_
  cases z with
  | inl x => exact continuous_subtype_val.comp ((continuous_apply x).comp continuous_fst)
  | inr y => exact continuous_subtype_val.comp ((continuous_apply y).comp continuous_snd)

theorem isCompact_unitPoints : IsCompact (unitPoints X Y n) :=
  isCompact_range continuous_amb

theorem contDiffAt_radial [Fintype X] [Fintype Y] {r : ℕ} {v : X ⊕ Y → Amb n}
    (h : v ∈ nonzero X Y n) : ContDiffAt ℝ r (radial : (X ⊕ Y → Amb n) → _) v := by
  refine contDiffAt_pi.2 fun z => ?_
  have hz : ContDiffAt ℝ r (fun w : X ⊕ Y → Amb n => w z) v := contDiffAt_apply ℝ (Amb n) z v
  exact ((hz.norm ℝ (h z)).inv (norm_ne_zero_iff.mpr (h z))).smul hz

section Finite

variable [Fintype X] [Fintype Y]

theorem isOpen_chartSet {D : Set (State X Y n)} (hD : IsOpen D) :
    IsOpen (ambientChart (splitState ⁻¹' D)) :=
  CompactLocalCentres.isOpen_ambientChart _ (hD.preimage continuous_splitState)

theorem isOpen_nonzero : IsOpen (nonzero X Y n) := by
  have h : nonzero X Y n = ambientChart (splitState ⁻¹' (univ : Set (State X Y n))) := by
    ext v
    exact ⟨fun h => ⟨h, trivial⟩, fun ⟨h, _⟩ => h⟩
  rw [h]
  exact isOpen_chartSet isOpen_univ

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The operator norm of a jet is controlled by its values on single sites. -/
theorem norm_le_of_sites {Z : Type*} [Fintype Z] [DecidableEq Z] {m : ℕ}
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin m => Z → Amb n) E) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ (I : Fin m → Z) (v : Fin m → Amb n), (∀ i, ‖v i‖ ≤ 1) →
      ‖D (fun j => Pi.single (I j) (v j))‖ ≤ K) :
    ‖D‖ ≤ (Fintype.card Z : ℝ) ^ m * K := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun w => ?_
  have hw : w = fun j => ∑ z, Pi.single z (w j z) := by
    funext j
    exact (Finset.univ_sum_single (w j)).symm
  have hterm (I : Fin m → Z) :
      ‖D (fun j => Pi.single (I j) (w j (I j)))‖ ≤ K * ∏ j, ‖w j‖ := by
    let v : Fin m → Amb n := fun j => ‖w j‖⁻¹ • w j (I j)
    have he : (fun j => Pi.single (M := fun _ : Z => Amb n) (I j) (w j (I j))) =
        fun j => ‖w j‖ • Pi.single (I j) (v j) := by
      funext j
      rw [← Pi.single_smul]
      congr 1
      by_cases h0 : w j = 0
      · simp [v, h0]
      · rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr h0)]
    have hv : ∀ j, ‖v j‖ ≤ 1 := fun j => by
      rw [norm_smul, norm_inv, norm_norm]
      exact inv_mul_le_one_of_le₀ (norm_le_pi_norm (w j) (I j)) (norm_nonneg _)
    rw [he, D.map_smul_univ, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm K]
    exact mul_le_mul_of_nonneg_left (h I v hv) (by positivity)
  calc ‖D w‖ = ‖∑ I : Fin m → Z, D (fun j => Pi.single (I j) (w j (I j)))‖ := by
        conv_lhs => rw [hw]
        rw [D.map_sum]
    _ ≤ ∑ _I : Fin m → Z, K * ∏ j, ‖w j‖ := norm_sum_le_of_le _ fun I _ => hterm I
    _ = (Fintype.card Z : ℝ) ^ m * K * ∏ j, ‖w j‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, mul_assoc]

/-- Bounds of all derivatives in single site directions give uniform jets at unit points. -/
theorem uniformJets_of_sites [DecidableEq X] [DecidableEq Y] {ι : Type*}
    (f : ι → State X Y n → E)
    (hs : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (lift (f i)) (nonzero X Y n))
    (h : ∀ m : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ (i : ι) (I : Fin m → X ⊕ Y) (v : Fin m → Amb n)
      (r : State X Y n), (∀ j, ‖v j‖ ≤ 1) → ‖jet (f i ∘ splitState) (joinState r) I v‖ ≤ K) :
    UniformJets (fun _ => unitPoints X Y n) (fun i => lift (f i)) := fun r => by
  choose K hK hb using h
  refine ⟨∑ m ∈ Finset.range (r + 1), (Fintype.card (X ⊕ Y) : ℝ) ^ m * K m,
    fun i x hx => ⟨?_, fun j hj => ?_⟩⟩
  · exact ((hs i).contDiffAt (isOpen_nonzero.mem_nhds (unitPoints_subset hx))).of_le
      (by exact_mod_cast le_top)
  · obtain ⟨s, rfl⟩ := hx
    refine le_trans ?_ (Finset.single_le_sum (s := Finset.range (r + 1))
      (f := fun m => (Fintype.card (X ⊕ Y) : ℝ) ^ m * K m)
      (fun m _ => mul_nonneg (by positivity) (hK m).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
    exact norm_le_of_sites _ (hK j).le fun I v hv => hb j i I v s hv

end Finite

end SigmaModel.HistoryPartitionSmooth

end
