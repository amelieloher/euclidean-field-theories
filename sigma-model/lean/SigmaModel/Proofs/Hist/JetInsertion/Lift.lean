module

public import SigmaModel.Proofs.Hist.JetInsertion.Measurable
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
public import SigmaModel.Proofs.Compact.LocalCentres.Retraction

/-!
# HistoryJetInsertion: ambient lifts of state maps and uniform jet bounds

State maps are read on the ambient space by radial normalization. Their jets are bounded at unit
configurations, uniformly over the inverse attempts and hence over all words with a bounded
number of attempts (P2:L1714–1724, L1760, L2228–2241).
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist SigmaModel.LiftFlatScore

namespace SigmaModel.HistoryJetInsertion

/-! ### The ambient space of a state -/

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

/-- The ambient space of a state. -/
abbrev Ambient (X Y : Type) (n : ℕ) := X ⊕ Y → Amb n

/-- The ambient points with no vanishing coordinate. -/
@[expose] def nonzero (X Y : Type) (n : ℕ) : Set (Ambient X Y n) := {y | ∀ x, y x ≠ 0}

/-- The unit configuration of a state. -/
@[expose] def amb (s : State X Y n) : Ambient X Y n := fun x => (joinState s x : Amb n)

/-- A scalar function of the state, read on the ambient space. -/
@[expose] noncomputable def ext (f : State X Y n → ℝ) : Ambient X Y n → ℝ :=
  normalizedExtension (f ∘ splitState)

/-- A state map, read on the ambient space. -/
@[expose] noncomputable def lift (T : State X Y n → State X Y n) (y : Ambient X Y n) :
    Ambient X Y n :=
  fun x => normalizedExtension (fun q => (joinState (T (splitState q)) x : Amb n)) y

omit [Fintype X] [Fintype Y] in
theorem isOpen_nonzero [Finite X] [Finite Y] : IsOpen (nonzero X Y n) := by
  simp only [nonzero, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun x => isOpen_ne.preimage (continuous_apply x)

omit [Fintype X] [Fintype Y] in
theorem ambientChart_univ :
    ambientChart (splitState ⁻¹' (Set.univ : Set (State X Y n))) = nonzero X Y n := by
  ext y
  simp [ambientChart, nonzero]

omit [Fintype X] [Fintype Y] in
theorem amb_mem (s : State X Y n) : amb s ∈ nonzero X Y n := fun x =>
  ne_zero_of_mem_unit_sphere (joinState s x)

omit [Fintype X] [Fintype Y] in
theorem continuous_amb : Continuous (amb : State X Y n → Ambient X Y n) := by
  refine continuous_pi fun x => ?_
  cases x with
  | inl x => exact continuous_subtype_val.comp ((continuous_apply x).comp continuous_fst)
  | inr y => exact continuous_subtype_val.comp ((continuous_apply y).comp continuous_snd)

omit [Fintype X] [Fintype Y] in
theorem isCompact_range_amb : IsCompact (Set.range (amb : State X Y n → Ambient X Y n)) :=
  isCompact_range continuous_amb

/-- The state of an ambient point with no vanishing coordinate. -/
@[expose] noncomputable def stateOf (y : Ambient X Y n) (hy : y ∈ nonzero X Y n) : State X Y n :=
  splitState fun x => unitSpin (y x) (hy x)

omit [Fintype X] [Fintype Y] in
theorem ext_of_mem (f : State X Y n → ℝ) {y : Ambient X Y n} (hy : y ∈ nonzero X Y n) :
    ext f y = f (stateOf y hy) := by
  unfold ext normalizedExtension
  exact dite_eq_left hy

omit [Fintype X] [Fintype Y] in
theorem ext_of_not_mem (f : State X Y n → ℝ) {y : Ambient X Y n} (hy : y ∉ nonzero X Y n) :
    ext f y = 0 := by
  unfold ext normalizedExtension
  exact dite_eq_right hy

omit [Fintype X] [Fintype Y] in
theorem stateOf_amb (s : State X Y n) : stateOf (amb s) (amb_mem s) = s := by
  have : (fun x => unitSpin (amb s x) (amb_mem s x)) = joinState s := by
    funext x
    apply Subtype.ext
    have h1 : ‖(joinState s x : Amb n)‖ = 1 := mem_sphere_zero_iff_norm.mp (joinState s x).2
    change hat (joinState s x : Amb n) = (joinState s x : Amb n)
    simp [hat, h1]
  unfold stateOf
  rw [this]
  rfl

omit [Fintype X] [Fintype Y] in
theorem ext_amb (f : State X Y n → ℝ) (s : State X Y n) : ext f (amb s) = f s := by
  rw [ext_of_mem f (amb_mem s), stateOf_amb]

omit [Fintype X] [Fintype Y] in
theorem lift_of_mem (T : State X Y n → State X Y n) {y : Ambient X Y n}
    (hy : y ∈ nonzero X Y n) : lift T y = amb (T (stateOf y hy)) := by
  funext x
  unfold lift normalizedExtension
  exact dite_eq_left hy

omit [Fintype X] [Fintype Y] in
theorem ext_comp (f : State X Y n → ℝ) (T : State X Y n → State X Y n) {y : Ambient X Y n}
    (hy : y ∈ nonzero X Y n) : ext (f ∘ T) y = ext f (lift T y) := by
  rw [lift_of_mem T hy, ext_amb, ext_of_mem _ hy, Function.comp_apply]

omit [Fintype X] [Fintype Y] in
theorem lift_comp (T₁ T₂ : State X Y n → State X Y n) {y : Ambient X Y n}
    (hy : y ∈ nonzero X Y n) : lift (T₁ ∘ T₂) y = lift T₁ (lift T₂ y) := by
  rw [lift_of_mem T₂ hy, lift_of_mem _ (amb_mem _), lift_of_mem _ hy, stateOf_amb,
    Function.comp_apply]

omit [Fintype X] [Fintype Y] in
/-- Radial normalization does not change a function of the state. -/
theorem ext_eq_comp_lift_id (f : State X Y n → ℝ) {y : Ambient X Y n}
    (hy : y ∈ nonzero X Y n) : ext f y = ext f (lift id y) :=
  ext_comp f id hy

theorem contDiffOn_lift_id :
    ContDiffOn ℝ (⊤ : ℕ∞) (lift (id : State X Y n → State X Y n)) (nonzero X Y n) := by
  have h : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Ambient X Y n => fun x => ‖y x‖⁻¹ • y x)
      (nonzero X Y n) := by
    refine contDiffOn_pi.mpr fun x => ?_
    have hx : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Ambient X Y n => y x) (nonzero X Y n) :=
      (contDiff_apply ℝ (Amb n) x).contDiffOn
    exact ((hx.norm ℝ fun y hy => hy x).inv fun y hy => norm_ne_zero_iff.mpr (hy x)).smul hx
  refine h.congr fun y hy => ?_
  rw [lift_of_mem _ hy]
  funext x
  cases x <;> rfl

theorem norm_lift_le {T : State X Y n → State X Y n} {y : Ambient X Y n}
    (hy : y ∈ nonzero X Y n) : ‖lift T y‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x => ?_
  rw [lift_of_mem T hy]
  exact (mem_sphere_zero_iff_norm.mp (joinState (T (stateOf y hy)) x).2).le

end SigmaModel.HistoryJetInsertion
