module

public import SigmaModel.Statements.Grad.Projection
import SigmaModel.Proofs.Hist.InverseSupport.Histories
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The undo maps of a history collection (towards `GradHistoryCoupling`, P2:L3529–3559)

A collection moves a fine spin only if one of its members contains the block of the spin, so the
probability of a move is at most the first moment of `l.hist.inverse`. The undo map is smooth in
the state, its differential is a measurable function of the collection, and it preserves tangent
vectors.
-/

public section

open MeasureTheory Filter
open SigmaModel.Compact SigmaModel.Hist SigmaModel.Grad
open scoped Topology ENNReal

namespace SigmaModel.GradHistoryCoupling

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}

/-! ### Moves -/

omit [DecidableEq X] [DecidableEq Y] in
private theorem word_undo_fixed (hd : RuleProperties d C P c₀ cPath) (g : d.Word)
    (hg : Hist.Word.Valid g) (x : X) (hx : d.block x ∉ g.sites) (r : State X Y n) :
    (g.undo r).1 x = r.1 x := by
  have h : ∀ a ∈ g.attempts, ∀ z : State X Y n, ((attemptMap a).symm z).1 x = z.1 x := by
    intro a ha z
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    have hmem : (g.attempt i).1 ∈ g.1.1 :=
      HistoryInverseSupport.pending_subset g i.val (hg.2.1 i).1
    generalize g.attempt i = a at hmem ⊢
    obtain ⟨j, _ | mark⟩ := a
    · rfl
    have hmove : d.block x ∉ (d.rules j).moving := fun hm =>
      hx (Finset.mem_biUnion.2 ⟨j, hmem, (hd.locality j).1 hm⟩)
    have hfix := (hd.locality j).2.1 (((d.rules j).map mark).symm z) mark x hmove
    rw [Equiv.apply_symm_apply] at hfix
    exact hfix.symm
  have key : ∀ (l : List (Attempt d.rules)),
      (∀ a ∈ l, ∀ z : State X Y n, ((attemptMap a).symm z).1 x = z.1 x) →
      ∀ r : State X Y n, (l.foldl (fun z a => (attemptMap a).symm z) r).1 x = r.1 x := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons a l ih =>
      intro hl r
      rw [List.foldl_cons, ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)),
        hl a List.mem_cons_self]
  exact key _ (fun a ha => h a (List.mem_reverse.1 ha)) r

omit [DecidableEq X] [DecidableEq Y] in
private theorem exists_member_of_moved (hd : RuleProperties d C P c₀ cPath) (r : State X Y n)
    (γ : d.Collection) (hγ : Collection.Valid d.cap γ) (x : X)
    (hx : (Collection.undo γ r).1 x ≠ r.1 x) :
    ∃ j ∈ members γ, ∃ g : d.Word, γ j = Sum.inr g ∧ d.block x ∈ g.sites := by
  by_contra hcon
  apply hx
  have h : ∀ g ∈ memberList γ, ∀ z : State X Y n, (g.undo z).1 x = z.1 x := by
    intro g hg z
    obtain ⟨j, hj, hjg⟩ := List.mem_filterMap.1 hg
    have hjm : j ∈ members γ := (Finset.mem_sort _).1 hj
    have hjr : γ j = Sum.inr g := Sum.getRight?_eq_some_iff.1 hjg
    exact word_undo_fixed hd g (hγ.1 j g hjr).1.1 x
      (fun hm => hcon ⟨j, hjm, g, hjr, hm⟩) z
  have key : ∀ (l : List d.Word), (∀ g ∈ l, ∀ z : State X Y n, (g.undo z).1 x = z.1 x) →
      ∀ r : State X Y n, (l.foldl (fun z g => g.undo z) r).1 x = r.1 x := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons a l ih =>
      intro hl r
      rw [List.foldl_cons, ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)),
        hl a List.mem_cons_self]
  exact key _ h r

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
private theorem measurable_of_shape {budget : ℕ} {rules : J → MoveRule X Y (Site R R)
    d.block d.obsBlock n} (f : Shape J budget → ℝ) :
    Measurable fun g : Hist.Word rules (budget := budget) => f g.1 := by
  intro t _
  refine MeasurableSpace.measurableSet_iInf.2 fun s => ?_
  change MeasurableSet
    (Sigma.mk s ⁻¹' ((fun g : Hist.Word rules (budget := budget) => f g.1) ⁻¹' t))
  by_cases hs : f s ∈ t
  · convert MeasurableSet.univ
    exact Set.eq_univ_of_forall fun _ => hs
  · convert MeasurableSet.empty
    exact Set.eq_empty_of_forall_notMem fun _ h => hs h

omit [DecidableEq X] [DecidableEq Y] in
/-- A fine spin moves with probability at most the first history moment at its block. -/
theorem measure_moved_le (hd : RuleProperties d C P c₀ cPath) (r : State X Y n)
    [IsProbabilityMeasure (d.π ∅ r)] (hae : ∀ᵐ γ ∂d.π ∅ r, d.active ∅ r γ) (x : X) :
    d.π ∅ r {γ | (Collection.undo γ r).1 x ≠ r.1 x} ≤
      ENNReal.ofReal (d.moment ∅ r (d.block x) 1) := by
  classical
  set o := d.block x with ho
  set w : d.Word → ℝ := fun g =>
    if o ∈ g.sites then Real.exp (1 * (g.1.count + setDiameter g.sites)) else 0 with hw
  set F : d.Collection → ℝ := fun γ => ∑ j, Sum.elim (fun _ => (0 : ℝ)) w (γ j) with hF
  have hw0 : ∀ g, 0 ≤ w g := by
    intro g
    simp only [hw]
    split
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have hwB : ∀ g, w g ≤ Real.exp (d.budget + setDiameter (Finset.univ : Finset (Site R R))) := by
    intro g
    simp only [hw]
    split
    swap
    · exact (Real.exp_pos _).le
    rw [Real.exp_le_exp, one_mul]
    have h1 : g.1.count ≤ d.budget := by
      refine (Finset.card_le_univ _).trans ?_
      rw [Fintype.card_fin]
      exact Nat.le_of_lt_succ g.1.2.1.isLt
    have h2 : setDiameter g.sites ≤ setDiameter (Finset.univ : Finset (Site R R)) :=
      (Finset.sup_mono (Finset.subset_univ _)).trans
        (Finset.sup_mono_fun fun _ _ => Finset.sup_mono (Finset.subset_univ _))
    exact add_le_add (Nat.cast_le.2 h1) (Nat.cast_le.2 h2)
  have hwm : Measurable w :=
    measurable_of_shape (d := d) (rules := d.rules) (budget := d.budget) fun s =>
      if o ∈ (s.1.biUnion fun j => (d.rules j).patch) then
        Real.exp (1 * (s.count + setDiameter (s.1.biUnion fun j => (d.rules j).patch))) else 0
  have hF0 : ∀ γ, 0 ≤ F γ := fun γ => Finset.sum_nonneg fun j _ => by
    cases γ j with
    | inl u => exact le_rfl
    | inr g => exact hw0 g
  have hFm : Measurable F := Finset.measurable_sum _ fun j _ =>
    (measurable_const.sumElim hwm).comp (measurable_pi_apply j)
  have hFi : Integrable F (d.π ∅ r) := by
    refine Integrable.of_bound hFm.aestronglyMeasurable
      (∑ _j : J, Real.exp (d.budget + setDiameter (Finset.univ : Finset (Site R R))))
      (.of_forall fun γ => ?_)
    rw [Real.norm_of_nonneg (hF0 γ)]
    refine Finset.sum_le_sum fun j _ => ?_
    cases γ j with
    | inl u => exact (Real.exp_pos _).le
    | inr g => exact hwB g
  have hmom : d.moment ∅ r o 1 = ∫ γ, F γ ∂d.π ∅ r := by
    refine integral_congr_ae (.of_forall fun γ => ?_)
    dsimp only
    rw [Real.rpow_one]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans
      (Finset.sum_subset (Finset.subset_univ (members γ)) fun j _ hj => ?_)
    · cases γ j with
      | inl u => rfl
      | inr g => rfl
    · cases h : γ j with
      | inl u => rfl
      | inr g => exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ j, by rw [h]; rfl⟩) hj
  have h1 : d.π ∅ r {γ | (Collection.undo γ r).1 x ≠ r.1 x} ≤
      d.π ∅ r {γ | 1 ≤ ENNReal.ofReal (F γ)} := by
    refine measure_mono_ae ?_
    filter_upwards [hae] with γ hγ hmove
    obtain ⟨j, _, g, hj, hg⟩ := exists_member_of_moved hd r γ hγ.2.1 x hmove
    rw [ENNReal.one_le_ofReal]
    have h2 : (1 : ℝ) ≤ w g := by
      simp only [hw]
      rw [ite_eq_left (ho ▸ hg)]
      exact Real.one_le_exp (by positivity)
    have h3 : Sum.elim (fun _ => (0 : ℝ)) w (γ j) ≤ F γ :=
      Finset.single_le_sum (f := fun i => Sum.elim (fun _ => (0 : ℝ)) w (γ i))
        (fun i _ => by
          cases γ i with
          | inl u => exact le_rfl
          | inr g => exact hw0 g) (Finset.mem_univ j)
    rw [hj] at h3
    exact h2.trans h3
  refine h1.trans ?_
  have h4 := mul_meas_ge_le_lintegral (μ := d.π ∅ r) hFm.ennreal_ofReal 1
  rw [one_mul] at h4
  rw [hmom, ofReal_integral_eq_lintegral_ofReal hFi (.of_forall hF0)]
  exact h4

/-! ### Smoothness of the undo maps -/

private abbrev nz (X Y : Type) (n : ℕ) : Set (X ⊕ Y → Amb n) := ambientChart Set.univ

private noncomputable def amb (T : State X Y n → State X Y n) : (X ⊕ Y → Amb n) → X ⊕ Y → Amb n :=
  normalizedExtension fun q z => (joinState (T (splitState q)) z : Amb n)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
private theorem mem_nz {v : X ⊕ Y → Amb n} : v ∈ nz X Y n ↔ ∀ z, v z ≠ 0 :=
  ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, Set.mem_univ _⟩⟩

omit [DecidableEq X] [DecidableEq Y] in
private theorem isOpen_nz : IsOpen (nz X Y n) := by
  have h : nz X Y n = ⋂ z, {v : X ⊕ Y → Amb n | v z ≠ 0} := by
    ext v
    rw [mem_nz, Set.mem_iInter]
    rfl
  rw [h]
  exact isOpen_iInter_of_finite fun z => isOpen_ne.preimage (continuous_apply z)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
private theorem unit_coe (q : Config (X ⊕ Y) n) (h : ∀ z, (q z : Amb n) ≠ 0) :
    (fun z => unitSpin (q z : Amb n) (h z)) = q := by
  funext z
  refine Subtype.ext ?_
  change ‖(q z : Amb n)‖⁻¹ • (q z : Amb n) = (q z : Amb n)
  rw [norm_eq_of_mem_sphere, inv_one, one_smul]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
private theorem coe_ne (q : Config (X ⊕ Y) n) (z : X ⊕ Y) : (q z : Amb n) ≠ 0 :=
  Metric.ne_of_mem_sphere (q z).2 one_ne_zero

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
private theorem amb_eq (T : State X Y n → State X Y n) (v : X ⊕ Y → Amb n) (h : ∀ z, v z ≠ 0) :
    amb T v = fun z => (joinState (T (splitState fun w => unitSpin (v w) (h w))) z : Amb n) := by
  classical
  exact dite_eq_left h

private def Good (T : State X Y n → State X Y n) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) (amb T) (nz X Y n)

omit [DecidableEq X] [DecidableEq Y] in
private theorem good_id : Good (X := X) (Y := Y) (n := n) fun r => r := by
  have h : ContDiffOn ℝ (⊤ : ℕ∞) (fun (v : X ⊕ Y → Amb n) z => ‖v z‖⁻¹ • v z) (nz X Y n) := by
    refine contDiffOn_pi.2 fun z => ?_
    have hz : ContDiffOn ℝ (⊤ : ℕ∞) (fun v : X ⊕ Y → Amb n => v z) (nz X Y n) :=
      (contDiff_apply ℝ (Amb n) z).contDiffOn
    exact ((hz.norm ℝ fun v hv => mem_nz.1 hv z).inv fun v hv =>
      norm_ne_zero_iff.2 (mem_nz.1 hv z)).smul hz
  refine h.congr fun v hv => ?_
  rw [amb_eq _ v (mem_nz.1 hv)]
  funext z
  cases z <;> rfl

omit [DecidableEq X] [DecidableEq Y] in
private theorem good_comp {S T : State X Y n → State X Y n} (hS : Good S) (hT : Good T) :
    Good fun r => S (T r) := by
  have hmaps : Set.MapsTo (amb T) (nz X Y n) (nz X Y n) := by
    intro v hv
    rw [mem_nz, amb_eq T v (mem_nz.1 hv)]
    exact fun z => coe_ne _ z
  refine (hS.comp hT hmaps).congr fun v hv => ?_
  have h1 := amb_eq T v (mem_nz.1 hv)
  have h2 := mem_nz.1 (hmaps hv)
  rw [Function.comp_apply, amb_eq _ v (mem_nz.1 hv), amb_eq S _ h2]
  have h3 : (fun w => unitSpin (amb T v w) (h2 w)) =
      joinState (T (splitState fun w => unitSpin (v w) (mem_nz.1 hv w))) := by
    refine Eq.trans ?_ (unit_coe _ fun z => coe_ne _ z)
    funext w
    congr 1
    exact congrFun h1 w
  rw [h3]
  rfl

omit [Fintype J] [LinearOrder J] [NeZero R] in
private theorem good_attempt (hs : RuleSmooth d C P) (a : Attempt d.rules) :
    Good fun r => (attemptMap a).symm r := by
  obtain ⟨j, _ | mark⟩ := a
  · exact good_id
  refine contDiffOn_pi.2 fun z => ?_
  refine (hs.maps j mark z _ (Or.inr rfl)).congr fun v hv => ?_
  rw [amb_eq _ v (mem_nz.1 hv), normalizedExtension, dite_eq_left (mem_nz.1 hv)]
  rfl

omit [DecidableEq X] [DecidableEq Y] in
private theorem good_foldl {ι : Type*} (f : ι → State X Y n → State X Y n)
    (l : List ι) (hf : ∀ i ∈ l, Good (f i)) : Good fun r => l.foldl (fun z i => f i z) r := by
  induction l with
  | nil => exact good_id
  | cons a l ih =>
    exact good_comp (ih fun i hi => hf i (List.mem_cons_of_mem _ hi)) (hf a List.mem_cons_self)

omit [NeZero R] in
private theorem good_undo (hs : RuleSmooth d C P) (γ : d.Collection) :
    Good fun r : State X Y n => Collection.undo γ r :=
  good_foldl (fun g : d.Word => fun r => g.undo r) (memberList γ) fun g _ =>
    good_foldl (fun a => fun r => (attemptMap a).symm r) g.attempts.reverse fun a _ =>
      good_attempt hs a

/-- The fine field after undoing a collection, as a function of the ambient state. -/
@[expose] noncomputable def undoFine (d : StepData X Y (Site R R) J n) (γ : d.Collection) :
    (X ⊕ Y → Amb n) → X → Amb n :=
  normalizedExtension fun q => Bg.ambientConfig (Collection.undo γ (splitState q)).1

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem undoFine_eq (γ : d.Collection) (v : X ⊕ Y → Amb n) :
    undoFine d γ v = fun x => amb (fun r => Collection.undo γ r) v (.inl x) := by
  classical
  unfold undoFine amb normalizedExtension
  split
  · rfl
  · rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem undoFine_coe (γ : d.Collection) (r : State X Y n) :
    undoFine d γ (Bg.ambientConfig (joinState r)) =
      Bg.ambientConfig (Collection.undo γ r).1 := by
  have h : ∀ z, Bg.ambientConfig (joinState r) z ≠ 0 := coe_ne _
  classical
  unfold undoFine
  rw [normalizedExtension, dite_eq_left h]
  have hu : (fun z => unitSpin (Bg.ambientConfig (joinState r) z) (h z)) = joinState r :=
    unit_coe _ h
  rw [hu]
  rfl

omit [NeZero R] in
private theorem differentiableAt_undoFine (hs : RuleSmooth d C P) (γ : d.Collection)
    {v : X ⊕ Y → Amb n} (hv : ∀ z, v z ≠ 0) : DifferentiableAt ℝ (undoFine d γ) v := by
  have h : ContDiffOn ℝ (⊤ : ℕ∞) (undoFine d γ) (nz X Y n) := by
    refine contDiffOn_pi.2 fun x => ?_
    refine (contDiffOn_pi.1 (good_undo hs γ) (.inl x)).congr fun w _ => ?_
    rw [undoFine_eq]
  exact (h.contDiffAt (isOpen_nz.mem_nhds (mem_nz.2 hv))).differentiableAt (by simp)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem norm_undoFine (γ : d.Collection) {v : X ⊕ Y → Amb n} (hv : ∀ z, v z ≠ 0)
    (x : X) : ‖undoFine d γ v x‖ = 1 := by
  classical
  unfold undoFine
  rw [normalizedExtension, dite_eq_left hv]
  exact norm_eq_of_mem_sphere _

/-- The differential of the undo map sends every vector to a tangent vector. -/
theorem tangent_undoVelocity (hs : RuleSmooth d C P) (r : State X Y n) (γ : d.Collection)
    (u : X ⊕ Y → Amb n) : Tangent (Collection.undo γ r).1 (gradUndoVelocity d r γ u) := by
  intro x
  have h0 : ∀ z, Bg.ambientConfig (joinState r) z ≠ 0 := coe_ne _
  have hd := differentiableAt_undoFine hs γ h0
  have hx := (differentiableAt_pi.1 hd x).hasFDerivAt.norm_sq
  have hev : (fun v => ‖undoFine d γ v x‖ ^ 2) =ᶠ[𝓝 (Bg.ambientConfig (joinState r))]
      fun _ => (1 : ℝ) := by
    filter_upwards [isOpen_nz.mem_nhds (mem_nz.2 h0)] with v hv
    rw [norm_undoFine γ (mem_nz.1 hv), one_pow]
  have h1 := hx.unique ((hasFDerivAt_const (1 : ℝ) _).congr_of_eventuallyEq hev)
  have h2 := DFunLike.congr_fun h1 u
  have h3 : undoFine d γ (Bg.ambientConfig (joinState r)) x =
      ((Collection.undo γ r).1 x : Amb n) := by
    rw [undoFine_coe]
    rfl
  have h4 : fderiv ℝ (fun v => undoFine d γ v x) (Bg.ambientConfig (joinState r)) u =
      gradUndoVelocity d r γ u x := by
    have h5 := fderiv_pi (differentiableAt_pi.1 hd)
    exact (DFunLike.congr_fun (congrArg (fun L => (ContinuousLinearMap.proj x).comp L) h5) u).symm
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, zero_apply] at h2
  rw [h3, h4] at h2
  simpa using h2

/-! ### Measurability -/

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem measurable_undoFine
    (hm : Measurable fun p : State X Y n × d.Collection => (Collection.undo p.2 p.1).1) :
    Measurable fun p : d.Collection × (X ⊕ Y → Amb n) => undoFine d p.1 p.2 := by
  classical
  set S := {p : d.Collection × (X ⊕ Y → Amb n) | ∀ z, p.2 z ≠ 0} with hS
  have hSm : MeasurableSet S := by
    have e : S = ⋂ z, {p : d.Collection × (X ⊕ Y → Amb n) | p.2 z ≠ 0} := by
      ext p
      rw [Set.mem_iInter]
      rfl
    rw [e]
    exact MeasurableSet.iInter fun z =>
      (measurableSet_eq_fun ((measurable_pi_apply z).comp measurable_snd)
        measurable_const).compl
  have hu : Measurable fun p : S => (fun z => unitSpin (p.1.2 z) (p.2 z)) := by
    refine measurable_pi_iff.2 fun z => Measurable.subtype_mk ?_
    unfold hat
    have h : Measurable fun p : S => p.1.2 z :=
      (measurable_pi_apply z).comp (measurable_snd.comp measurable_subtype_coe)
    exact h.norm.inv.smul h
  have hs : Measurable (splitState : Config (X ⊕ Y) n → State X Y n) :=
    (measurable_pi_iff.2 fun x => measurable_pi_apply _).prodMk
      (measurable_pi_iff.2 fun x => measurable_pi_apply _)
  have hf : Measurable fun p : S => Bg.ambientConfig (Collection.undo p.1.1
      (splitState fun z => unitSpin (p.1.2 z) (p.2 z))).1 := by
    have h := hm.comp ((hs.comp hu).prodMk (measurable_fst.comp measurable_subtype_coe))
    exact measurable_pi_iff.2 fun x =>
      measurable_subtype_coe.comp ((measurable_pi_apply x).comp h)
  have h := Measurable.dite (s := S) (g := fun _ => (0 : X → Amb n)) hf measurable_const hSm
  refine (congrArg Measurable (funext fun p => ?_)).mpr h
  unfold undoFine normalizedExtension
  by_cases hp : p ∈ S
  · rw [dite_eq_left (show ∀ z, p.2 z ≠ 0 from hp), dite_eq_left hp]
  · rw [dite_eq_right (show ¬∀ z, p.2 z ≠ 0 from hp), dite_eq_right hp]

/-- The undo differential is measurable in the state, the collection and the vector. -/
theorem measurable_undoVelocity (hs : RuleSmooth d C P)
    (hm : Measurable fun p : State X Y n × d.Collection => (Collection.undo p.2 p.1).1)
    {α : Type*} [MeasurableSpace α] (r : α → State X Y n) (γ : α → d.Collection)
    (u : α → X ⊕ Y → Amb n) (hr : Measurable fun a => Bg.ambientConfig (joinState (r a)))
    (hγ : Measurable γ) (hu : Measurable u) :
    Measurable fun a => gradUndoVelocity d (r a) (γ a) (u a) := by
  set x₀ := fun a => Bg.ambientConfig (joinState (r a)) with hx₀
  have h0 : ∀ a z, x₀ a z ≠ 0 := fun a => coe_ne _
  have hG := measurable_undoFine hm
  refine measurable_of_tendsto_metrizable (f := fun (k : ℕ) a =>
    ((k : ℝ) + 1) • (undoFine d (γ a) (x₀ a + ((k : ℝ) + 1)⁻¹ • u a) -
      undoFine d (γ a) (x₀ a))) (fun k => ?_) (tendsto_pi_nhds.2 fun a => ?_)
  · have h1 := hG.comp (hγ.prodMk (hr.add (hu.const_smul ((k : ℝ) + 1)⁻¹)))
    have h2 := hG.comp (hγ.prodMk hr)
    exact (h1.sub h2).const_smul ((k : ℝ) + 1)
  have hd' := (differentiableAt_undoFine hs (γ a) (h0 a)).hasFDerivAt
  have hc : Tendsto (fun k : ℕ => ‖(k : ℝ) + 1‖) atTop atTop := by
    refine tendsto_norm_atTop_atTop.comp ?_
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact hd'.lim (u a) hc

end SigmaModel.GradHistoryCoupling
