module

public import SigmaModel.Proofs.Hist.JetInsertion.Lift
public import SigmaModel.Proofs.Tools.Jet.Composition
public import SigmaModel.Proofs.Tools.Jet.Products
public import SigmaModel.Statements.Hist.Rates
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# HistoryJetInsertion: the smooth factors of the weight

A globally smooth copy of the energy, the local weights cut to histories and the product formed
from them have jets at unit configurations that are bounded uniformly in the collection
(P2:L1714–1724, L1760, L2228–2241).
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist SigmaModel.LiftFlatScore

namespace SigmaModel.HistoryJetInsertion

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}

/-! ### Inverse attempts -/

/-- The inverse of a list of attempts, applied in the order of the list. -/
@[expose] def backList {rules : J → MoveRule X Y (Site R R) d.block d.obsBlock n}
    (l : List (Attempt rules)) (s : State X Y n) : State X Y n :=
  l.foldl (fun z a => (attemptMap a).symm z) s

/-- A change of state whose ambient lift is smooth at nonzero configurations. -/
@[expose] def SmoothMap (T : State X Y n → State X Y n) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) (lift T) (nonzero X Y n)

omit [DecidableEq X] [DecidableEq Y] in
theorem contDiffAt_of_on_nonzero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Ambient X Y n → E} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (nonzero X Y n))
    {y : Ambient X Y n} (hy : y ∈ nonzero X Y n) : ContDiffAt ℝ 9 f y :=
  (hf.contDiffAt (isOpen_nonzero.mem_nhds hy)).of_le (by norm_cast)

omit [DecidableEq X] [DecidableEq Y] in
theorem jetAt_lift_id_range :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ u ∈ Set.range (amb : State X Y n → Ambient X Y n),
      JetAt 9 (lift (id : State X Y n → State X Y n)) u B := by
  refine JetAt.compact isCompact_range_amb ?_
  rintro u ⟨s, rfl⟩
  exact contDiffAt_of_on_nonzero contDiffOn_lift_id (amb_mem s)

omit [Fintype J] [LinearOrder J] [NeZero R] in
theorem contDiffOn_lift_attempt (hs : RuleSmooth d C P) (a : Attempt d.rules) :
    SmoothMap (attemptMap a).symm := by
  obtain ⟨j, _ | mark⟩ := a
  · exact contDiffOn_lift_id
  · refine contDiffOn_pi.mpr fun z => ?_
    have h := hs.maps j mark z _ (Or.inr rfl)
    rw [ambientChart] at h
    exact h.mono fun y hy => ⟨hy, Set.mem_univ _⟩

omit [Fintype J] [LinearOrder J] [NeZero R] in
/-- One bound for the jets of all inverse attempts at unit configurations. -/
theorem jetAt_lift_attempt (hs : RuleSmooth d C P) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (a : Attempt d.rules),
      ∀ u ∈ Set.range (amb : State X Y n → Ambient X Y n),
        JetAt 9 (lift (attemptMap a).symm) u B := by
  obtain ⟨B₀, hB₀, hid⟩ := jetAt_lift_id_range (X := X) (Y := Y) (n := n)
  set N : ℝ := max 1 (Fintype.card (X ⊕ Y) * n : ℝ) with hN
  set B : ℝ := max B₀ (N ^ 9 * max C 1) with hB
  refine ⟨B, hB₀.trans (le_max_left _ _), fun a u hu => ?_⟩
  obtain ⟨j, _ | mark⟩ := a
  · exact (hid u hu).mono (le_max_left _ _)
  obtain ⟨s, rfl⟩ := hu
  have hsm := contDiffOn_lift_attempt hs ⟨j, some mark⟩
  have hat : ContDiffAt ℝ 9 (lift ((d.rules j).map mark).symm) (amb s) :=
    contDiffAt_of_on_nonzero hsm (amb_mem s)
  refine ⟨hat, fun k hk => ?_⟩
  change ‖iteratedFDeriv ℝ k (lift ((d.rules j).map mark).symm) (amb s)‖ ≤ B
  have hN1 : 1 ≤ N := le_max_left _ _
  have hC1 : (1 : ℝ) ≤ max C 1 := le_max_right _ _
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [norm_iteratedFDeriv_zero]
    exact (norm_lift_le (amb_mem s)).trans (hB₀.trans (le_max_left _ _))
  refine (opNorm_le_of_basis _ (B := max C 1) (zero_le_one.trans hC1) fun I e => ?_).trans ?_
  · refine (pi_norm_le_iff_of_nonneg (zero_le_one.trans hC1)).mpr fun z => ?_
    have hz : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => lift ((d.rules j).map mark).symm y z)
        (nonzero X Y n) := contDiffOn_pi.mp hsm z
    have hcomp : iteratedFDeriv ℝ k (fun y => lift ((d.rules j).map mark).symm y z) (amb s) =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ⊕ Y => Amb n)
          z).compContinuousMultilinearMap
          (iteratedFDeriv ℝ k (lift ((d.rules j).map mark).symm) (amb s)) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ⊕ Y => Amb n) z).iteratedFDeriv_comp_left
        hat (by exact_mod_cast hk)
    have hbound := (hs.mapBound k I (fun i => EuclideanSpace.single (e i) 1) s hk0 (by omega)
      (fun i => by simp) j mark z).2
    unfold vectorJet jet at hbound
    change ‖iteratedFDeriv ℝ k (fun y => lift ((d.rules j).map mark).symm y z) (amb s)
      (fun i => Pi.single (I i) (EuclideanSpace.single (e i) 1))‖ ≤ C at hbound
    rw [hcomp] at hbound
    exact hbound.trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right B₀ _)
    refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hC1)
    exact (pow_le_pow_left₀ (by positivity) (le_max_right _ _) k).trans
      (pow_le_pow_right₀ hN1 hk)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
private theorem backList_cons {rules : J → MoveRule X Y (Site R R) d.block d.obsBlock n}
    (a : Attempt rules) (l : List (Attempt rules)) :
    backList (a :: l) = backList l ∘ (attemptMap a).symm := rfl

omit [Fintype J] [LinearOrder J] [NeZero R] in
/-- Words with a bounded number of attempts have uniformly bounded jets. -/
theorem jetAt_lift_backList (hs : RuleSmooth d C P)
    (N : ℕ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ l : List (Attempt d.rules), l.length ≤ N →
      SmoothMap (backList l) ∧ ∀ u ∈ Set.range (amb : State X Y n → Ambient X Y n),
        JetAt 9 (lift (backList l)) u B := by
  obtain ⟨A, hA, hatt⟩ := jetAt_lift_attempt hs
  induction N with
  | zero =>
    obtain ⟨B₀, hB₀, hid⟩ := jetAt_lift_id_range (X := X) (Y := Y) (n := n)
    refine ⟨B₀, hB₀, fun l hl => ?_⟩
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)
    exact ⟨contDiffOn_lift_id, hid⟩
  | succ N ih =>
    obtain ⟨B, hB, hl⟩ := ih
    set B' : ℝ := max B ((Nat.factorial 9 : ℝ) * B * A ^ 9) with hB'
    refine ⟨B', hB.trans (le_max_left _ _), fun l hlen => ?_⟩
    cases l with
    | nil =>
      obtain ⟨h1, h2⟩ := hl [] (Nat.zero_le _)
      exact ⟨h1, fun u hu => (h2 u hu).mono (le_max_left _ _)⟩
    | cons a l =>
      obtain ⟨h1, h2⟩ := hl l (by simpa using hlen)
      have ha := contDiffOn_lift_attempt hs a
      have heq : ∀ y ∈ nonzero X Y n, lift (backList (a :: l)) y =
          (lift (backList l) ∘ lift (attemptMap a).symm) y := by
        intro y hy
        rw [backList_cons, lift_comp _ _ hy, Function.comp_apply]
      have hmaps : Set.MapsTo (lift (attemptMap a).symm) (nonzero X Y n) (nonzero X Y n) := by
        intro y hy
        rw [lift_of_mem _ hy]
        exact amb_mem _
      refine ⟨(h1.comp ha hmaps).congr heq, fun u hu => ?_⟩
      have hu' : u ∈ nonzero X Y n := by
        obtain ⟨s, rfl⟩ := hu
        exact amb_mem s
      have hmem : lift (attemptMap a).symm u ∈
          Set.range (amb : State X Y n → Ambient X Y n) := by
        rw [lift_of_mem _ hu']
        exact ⟨_, rfl⟩
      have hc := (hatt a u hu).comp (h2 _ hmem)
      rw [max_eq_right hA] at hc
      refine (hc.congr ?_).mono (le_max_right _ _)
      exact Filter.eventuallyEq_of_mem (isOpen_nonzero.mem_nhds hu') heq

/-- All attempts of the words of a collection, in the order in which they are undone. -/
@[expose] def flatAttempts (γ : d.Collection) : List (Attempt d.rules) :=
  (memberList γ).flatMap fun g => g.attempts.reverse

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem undo_eq_backList (γ : d.Collection) :
    (fun s => Collection.undo γ s) = backList (flatAttempts γ) := by
  funext s
  unfold Hist.Collection.undo backList flatAttempts
  rw [List.foldl_flatMap]
  rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem length_flatAttempts (γ : d.Collection) :
    (flatAttempts γ).length ≤ Fintype.card J * d.budget := by
  unfold flatAttempts
  rw [List.length_flatMap]
  refine (List.sum_le_length_nsmul _ d.budget fun x hx => ?_).trans ?_
  · obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx
    rw [List.length_reverse]
    unfold Hist.Word.attempts
    rw [List.length_ofFn]
    exact Nat.le_of_lt_succ g.1.2.1.isLt
  · rw [List.length_map, smul_eq_mul]
    refine Nat.mul_le_mul_right _ ?_
    unfold memberList
    refine (List.length_filterMap_le _ _).trans ?_
    rw [Finset.length_sort]
    exact Finset.card_le_univ _

omit [NeZero R] in
theorem jetAt_lift_undo (hs : RuleSmooth d C P) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ γ : d.Collection,
      SmoothMap (fun s => Collection.undo γ s) ∧
      ∀ u ∈ Set.range (amb : State X Y n → Ambient X Y n),
        JetAt 9 (lift (fun s => Collection.undo γ s)) u B := by
  obtain ⟨B, hB, hl⟩ := jetAt_lift_backList hs (Fintype.card J * d.budget)
  refine ⟨B, hB, fun γ => ?_⟩
  rw [undo_eq_backList]
  exact hl _ (length_flatAttempts γ)

/-! ### The energy -/

omit [DecidableEq X] [DecidableEq Y] in
/-- A globally smooth function on the ambient space that reads the energy on a compact part of
the chart. -/
theorem exists_smooth_energy (h : RuleProperties d C P c₀ cPath) {K : Set (State X Y n)}
    (hK : IsCompact K) (hKc : K ⊆ d.chart) :
    ∃ H : Ambient X Y n → ℝ, ContDiff ℝ (⊤ : ℕ∞) H ∧ ∀ s ∈ K, H (amb s) = d.energy s := by
  set U : Set (Ambient X Y n) := ambientChart (splitState ⁻¹' d.chart) with hU
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (ext d.energy) U := h.energy.2
  have hsplit : Continuous (splitState : Config (X ⊕ Y) n → State X Y n) :=
    (continuous_pi fun x => continuous_apply (Sum.inl x)).prodMk
      (continuous_pi fun y => continuous_apply (Sum.inr y))
  have hUo : IsOpen U :=
    CompactLocalCentres.isOpen_ambientChart _ (h.domains.1.preimage hsplit)
  have hAc : IsCompact (amb '' K) := hK.image continuous_amb
  have hAU : amb '' K ⊆ U := by
    rintro _ ⟨s, hsK, rfl⟩
    refine ⟨amb_mem s, ?_⟩
    change stateOf (amb s) (amb_mem s) ∈ d.chart
    rw [stateOf_amb]
    exact hKc hsK
  obtain ⟨δ, hδ, hsub⟩ := hAc.exists_cthickening_subset_open hUo hAU
  obtain ⟨χ, hχ, _, h0, h1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed
    (n := (⊤ : ℕ∞)) (s := (Metric.thickening δ (amb '' K))ᶜ) (t := amb '' K)
    Metric.isOpen_thickening.isClosed_compl hAc.isClosed
    (Set.disjoint_compl_left_iff_subset.mpr (Metric.self_subset_thickening hδ _))
  refine ⟨fun y => χ y * ext d.energy y, ?_, ?_⟩
  · refine contDiff_iff_contDiffAt.mpr fun y => ?_
    by_cases hy : y ∈ U
    · exact hχ.contDiffAt.mul (hsm.contDiffAt (hUo.mem_nhds hy))
    · have hy' : y ∉ Metric.cthickening δ (amb '' K) := fun hc => hy (hsub hc)
      have hz : (fun y => χ y * ext d.energy y) =ᶠ[nhds y] fun _ => 0 := by
        refine Filter.eventuallyEq_of_mem
          (Metric.isClosed_cthickening.isOpen_compl.mem_nhds hy') fun z hz => ?_
        have : χ z = 0 := (h0 z).mp fun hzt => hz (Metric.thickening_subset_cthickening _ _ hzt)
        simp [this]
      exact contDiffAt_const.congr_of_eventuallyEq hz
  · intro s hsK
    have : χ (amb s) = 1 := (h1 _).mp ⟨s, hsK, rfl⟩
    simp only [this, one_mul, ext_amb]

/-! ### Local weights -/

/-- The local weight, cut to histories. -/
@[expose] noncomputable def locW (d : StepData X Y (Site R R) J n) (g : d.Word)
    (s : State X Y n) : ℝ := by
  classical
  exact if g.IsHistory d.cap then d.localWeight g s else 0

/-- The factor of one slot. -/
@[expose] noncomputable def slotW (d : StepData X Y (Site R R) J n) (x : Unit ⊕ d.Word)
    (s : State X Y n) : ℝ :=
  Sum.elim (fun _ => 1) (fun g => locW d g s) x

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem locW_of_isHistory (g : d.Word) (hg : g.IsHistory d.cap) :
    locW d g = d.localWeight g := by
  funext s
  exact ite_eq_left hg

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem ext_locW_of_not (g : d.Word) (hg : ¬g.IsHistory d.cap) :
    ext (locW d g) = fun _ => 0 := by
  funext y
  by_cases hy : y ∈ nonzero X Y n
  · rw [ext_of_mem _ hy]
    exact ite_eq_right hg
  · exact ext_of_not_mem _ hy

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem contDiffOn_ext_locW
    (hsm : ∀ g : d.Word, g.IsHistory d.cap → SmoothOn (d.localWeight g) Set.univ)
    (g : d.Word) : ContDiffOn ℝ (⊤ : ℕ∞) (ext (locW d g)) (nonzero X Y n) := by
  by_cases hg : g.IsHistory d.cap
  · rw [locW_of_isHistory g hg, ← ambientChart_univ]
    exact hsm g hg
  · rw [ext_locW_of_not g hg]
    exact contDiffOn_const

omit [NeZero R] in
theorem jetAt_ext_locW
    (hsm : ∀ g : d.Word, g.IsHistory d.cap → SmoothOn (d.localWeight g) Set.univ)
    {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ g : d.Word, g.IsHistory d.cap → ∀ r m (I : Fin m → X ⊕ Y) v, m ≤ 9 →
      (∀ i, ‖v i‖ ≤ 1) → |jointJet (d.localWeight g) r I v| ≤ Real.exp (M * g.1.count)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ g : d.Word, ∀ u ∈ Set.range (amb : State X Y n → Ambient X Y n),
      JetAt 9 (ext (locW d g)) u B := by
  set N : ℝ := max 1 (Fintype.card (X ⊕ Y) * n : ℝ) with hN
  set E : ℝ := Real.exp (M * d.cap) with hE
  have hN1 : 1 ≤ N := le_max_left _ _
  have hE1 : 1 ≤ E := Real.one_le_exp (mul_nonneg hM (Nat.cast_nonneg _))
  refine ⟨N ^ 9 * E, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN1) hE1, fun g u hu => ?_⟩
  obtain ⟨s, rfl⟩ := hu
  refine ⟨contDiffAt_of_on_nonzero (contDiffOn_ext_locW hsm g) (amb_mem s), fun k hk => ?_⟩
  refine (opNorm_le_of_basis _ (B := E) (zero_le_one.trans hE1) fun I e => ?_).trans ?_
  · by_cases hg : g.IsHistory d.cap
    · have h := hb g hg s k I (fun i => EuclideanSpace.single (e i) 1) hk fun i => by simp
      rw [locW_of_isHistory g hg, Real.norm_eq_abs]
      refine h.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hM))
      exact_mod_cast hg.2.2.2
    · rw [ext_locW_of_not g hg]
      rcases k with _ | k
      · simp [zero_le_one.trans hE1]
      · rw [iteratedFDeriv_succ_const]
        simpa using zero_le_one.trans hE1
  · refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hE1)
    exact (pow_le_pow_left₀ (by positivity) (le_max_right _ _) k).trans
      (pow_le_pow_right₀ hN1 hk)

end SigmaModel.HistoryJetInsertion
