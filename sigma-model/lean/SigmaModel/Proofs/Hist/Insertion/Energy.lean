module

public import SigmaModel.Proofs.Hist.Insertion.Moves
import SigmaModel.Proofs.Hist.Insertion.Affine
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# `HistoryInsertionSmallness`: jets of the undone energy (P2:L2232–2235)

Chain rule for the energy after a list of inverse moves. Each derivative group differentiates
one block map, so only the attempts moving a differentiated block enter, and the constants do
not depend on the volume. Where no attempt moves a differentiated block, the jet of the undone
energy is the jet of the energy at the undone state.
-/

public section

open Filter Set SigmaModel.Compact SigmaModel.Hist
open scoped Topology Nat

namespace SigmaModel.HistoryInsertionSmallness

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n}

/-- The derivative of the composition through order nine grows by this factor per attempt. -/
@[expose] noncomputable def growth (C : ℝ) : ℝ := (9 ! : ℕ) * C ^ 2

/-- The constant of the chain rule. -/
@[expose] noncomputable def chainConst (C : ℝ) : ℝ :=
  (∑ k ∈ Finset.range 10, (Fintype.card (OrderedFinpartition k) : ℝ)) * C ^ 10

theorem one_le_growth {C : ℝ} (hC : 1 ≤ C) : 1 ≤ growth C := by
  have h : (1 : ℝ) ≤ (9 ! : ℕ) := by exact_mod_cast Nat.factorial_pos 9
  exact one_le_mul_of_one_le_of_one_le h (one_le_pow₀ hC)

theorem chainConst_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ chainConst C :=
  mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (pow_nonneg hC _)

/-- A bound on unit directions at single coordinates extends by homogeneity. -/
private theorem norm_single_le {ι V G : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => ι → V) G) (w : Fin k → ι)
    {C : ℝ} (h : ∀ u : Fin k → V, (∀ i, ‖u i‖ ≤ 1) → ‖M fun i => Pi.single (w i) (u i)‖ ≤ C)
    (u : Fin k → V) : ‖M fun i => Pi.single (w i) (u i)‖ ≤ C * ∏ i, ‖u i‖ := by
  set u' : Fin k → V := fun i => ‖u i‖⁻¹ • u i with hu'
  have h1 : ∀ i, ‖u' i‖ ≤ 1 := fun i => by
    rw [hu']
    simp only [norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  have h2 : (fun i => (Pi.single (w i) (u i) : ι → V)) =
      fun i => ‖u i‖ • (Pi.single (w i) (u' i) : ι → V) := by
    funext i
    rw [← Pi.single_smul']
    congr 1
    rcases eq_or_ne (u i) 0 with h0 | h0
    · simp [hu', h0]
    · rw [hu', smul_inv_smul₀ (norm_ne_zero_iff.mpr h0)]
  rw [h2, M.map_smul_univ, norm_smul, Real.norm_of_nonneg
    (Finset.prod_nonneg fun i _ => norm_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (h _ h1) (Finset.prod_nonneg fun i _ => norm_nonneg _)

omit [DecidableEq X] [DecidableEq Y] in
private theorem component_jet {f : (X ⊕ Y → Amb n) → (X ⊕ Y → Amb n)} {x : X ⊕ Y → Amb n}
    {k : ℕ} (hf : ContDiffAt ℝ k f x) (h : Fin k → X ⊕ Y → Amb n) (z : X ⊕ Y) :
    iteratedFDeriv ℝ k f x h z = iteratedFDeriv ℝ k (fun v => f v z) x h := by
  have e := (ContinuousLinearMap.proj z :
    (X ⊕ Y → Amb n) →L[ℝ] Amb n).iteratedFDeriv_comp_left hf (i := k) le_rfl
  exact (congrArg (fun M => M h) e).symm

omit [DecidableEq X] [DecidableEq Y] in
private theorem norm_coe_le (q : Config (X ⊕ Y) n) : ‖fun z => (q z : Amb n)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun z =>
    (CompactMinimumTools.norm_unitSpin (q z)).le

omit [Fintype J] [LinearOrder J] [NeZero R] in
private theorem comp_smooth {C : ℝ} {P : ℕ} (hs : RuleSmooth d C P)
    (l : List (Attempt d.rules)) (hl : ∀ a ∈ l, a.2.isSome) :
    ContDiffOn ℝ (⊤ : ℕ∞) (comp d l) (nonzero X Y n) := by
  induction l with
  | nil => exact contDiffOn_id
  | cons a l ih =>
      have ha : ContDiffOn ℝ (⊤ : ℕ∞) (amb (attemptMap a).symm) (nonzero X Y n) := by
        refine contDiffOn_pi.2 fun z => ?_
        obtain ⟨j, _ | mark⟩ := a
        · exact absurd (hl _ List.mem_cons_self) (by simp)
        · exact hs.maps j mark z _ (Or.inr rfl)
      exact (ih fun b hb => hl b (List.mem_cons_of_mem _ hb)).comp ha
        fun v hv => amb_mem _ hv

private theorem step_component_jet {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
    (hd : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P) (a : Attempt d.rules)
    (ha : a.2.isSome) (z : X ⊕ Y) (q : Config (X ⊕ Y) n) {k : ℕ} (hk : 1 ≤ k)
    (hk9 : k ≤ 9) (h : Fin k → X ⊕ Y → Amb n) :
    ‖iteratedFDeriv ℝ k (fun v => amb (attemptMap a).symm v z) (fun w => (q w : Amb n)) h‖ ≤
      C ^ (k + 1) * ∏ i, ‖h i‖ := by
  set f : (X ⊕ Y → Amb n) → Amb n := fun v => amb (attemptMap a).symm v z with hf
  set x : X ⊕ Y → Amb n := fun w => (q w : Amb n) with hx
  have hC : 1 ≤ C := hd.positive.1
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hxm : x ∈ nonzero X Y n := mem_nonzero.2 fun w => CompactMinimumTools.spin_ne_zero _
  have hfs : ContDiffOn ℝ k f (nonzero X Y n) := by
    have h1 := contDiffOn_pi.1 (comp_smooth hs [a] (by simpa using ha)) z
    exact h1.of_le (WithTop.coe_le_coe.2 le_top)
  set F : Finset (X ⊕ Y) := Finset.univ.filter fun w => d.blockOf w = d.blockOf z with hF
  set M := iteratedFDeriv ℝ k f x with hM
  have hzero : ∀ (w : Fin k → X ⊕ Y) (u : Fin k → Amb n), (∃ i, w i ∉ F) →
      M (fun i => Pi.single (w i) (u i)) = 0 := by
    intro w u ⟨i, hi⟩
    refine HistoryAffine.iteratedFDeriv_eq_zero_of_unread isOpen_nonzero hfs hxm
      (fun w => d.blockOf w = d.blockOf z) ?_ _ ⟨i, fun y hy => ?_⟩
    · filter_upwards [isOpen_nonzero.mem_nhds hxm] with v hv
      have hv' : (fun w => if d.blockOf w = d.blockOf z then v w else x w) ∈ nonzero X Y n := by
        refine mem_nonzero.2 fun w => ?_
        split_ifs
        exacts [mem_nonzero.1 hv w, mem_nonzero.1 hxm w]
      exact comp_blockAgree d hd.blockMap [a] hv hv' (o := d.blockOf z)
        (fun w hw => (ite_eq_left hw).symm) z rfl
    · refine Pi.single_eq_of_ne (fun hyw => hi ?_) _
      rw [hF, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hyw ▸ hy⟩
  have hexp : M h = ∑ w ∈ Fintype.piFinset (fun _ : Fin k => F),
      M fun i => Pi.single (w i) (h i (w i)) := by
    rw [HistoryAffine.multilinear_eq_sum_single M (fun _ => Finset.univ) h
      (fun _ w hw => absurd (Finset.mem_univ w) hw)]
    refine (Finset.sum_subset (fun w _ => by simp) fun w _ hw => ?_).symm
    exact hzero w _ (by simpa [Fintype.mem_piFinset] using hw)
  have hterm : ∀ w : Fin k → X ⊕ Y,
      ‖M fun i => Pi.single (w i) (h i (w i))‖ ≤ C * ∏ i, ‖h i‖ := by
    intro w
    refine (norm_single_le M w (C := C) (fun u hu => ?_) _).trans ?_
    · obtain ⟨j, _ | mark⟩ := a
      · exact absurd ha (by simp)
      have hb := (hs.mapBound k w u (splitState q) hk (by omega) hu j mark z).2
      rw [vectorJet, jet, joinState_splitState] at hb
      exact hb
    · exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        fun i _ => norm_le_pi_norm (h i) _) hC0
  have hFc : (F.card : ℝ) ≤ C := hd.blockSize (d.blockOf z)
  rw [hexp]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun w _ => hterm w).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Nat.cast_pow, pow_succ, mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hFc _)
    (mul_nonneg hC0 (Finset.prod_nonneg fun _ _ => norm_nonneg _))

private theorem step_jet {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
    (hd : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P) (a : Attempt d.rules)
    (ha : a.2.isSome) (q : Config (X ⊕ Y) n) {k : ℕ} (hk : 1 ≤ k) (hk9 : k ≤ 9) :
    ‖iteratedFDeriv ℝ k (amb (attemptMap a).symm) (fun w => (q w : Amb n))‖ ≤ C ^ (k + 1) := by
  have hC0 : 0 ≤ C := zero_le_one.trans hd.positive.1
  have hxm : (fun w => (q w : Amb n)) ∈ nonzero X Y n :=
    mem_nonzero.2 fun w => CompactMinimumTools.spin_ne_zero _
  have hfs : ContDiffAt ℝ k (amb (attemptMap a).symm) (fun w => (q w : Amb n)) := by
    have h1 := comp_smooth hs [a] (by simpa using ha)
    exact (h1.contDiffAt (isOpen_nonzero.mem_nhds hxm)).of_le (WithTop.coe_le_coe.2 le_top)
  refine ContinuousMultilinearMap.opNorm_le_bound (pow_nonneg hC0 _) fun h => ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (pow_nonneg hC0 _)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _))).2 fun z => ?_
  rw [component_jet hfs]
  exact step_component_jet hd hs a ha z q hk hk9 h

omit [DecidableEq X] [DecidableEq Y] in
private theorem id_jet (x : X ⊕ Y → Amb n) {k : ℕ} (hk : 1 ≤ k) :
    ‖iteratedFDeriv ℝ k (id : (X ⊕ Y → Amb n) → X ⊕ Y → Amb n) x‖ ≤ 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv]
  have h : fderiv ℝ (id : (X ⊕ Y → Amb n) → X ⊕ Y → Amb n) =
      fun _ => ContinuousLinearMap.id ℝ _ := funext fun _ => fderiv_id
  rw [h]
  rcases eq_or_ne j 0 with rfl | hj
  · rw [norm_iteratedFDeriv_zero]
    exact ContinuousLinearMap.norm_id_le
  · rw [iteratedFDeriv_const_of_ne hj]
    simp

private theorem comp_jet {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
    (hd : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (l : List (Attempt d.rules)) (hl : ∀ a ∈ l, a.2.isSome) (q : Config (X ⊕ Y) n) {k : ℕ}
    (hk : 1 ≤ k) (hk9 : k ≤ 9) :
    ‖iteratedFDeriv ℝ k (comp d l) (fun w => (q w : Amb n))‖ ≤ growth C ^ (k * l.length) := by
  have hC : 1 ≤ C := hd.positive.1
  have hΛ := one_le_growth hC
  induction l generalizing q k with
  | nil => simpa [comp] using id_jet (fun w => (q w : Amb n)) hk
  | cons a l ih =>
      have ha : a.2.isSome := hl a List.mem_cons_self
      have hl' : ∀ b ∈ l, b.2.isSome := fun b hb => hl b (List.mem_cons_of_mem _ hb)
      have hO : IsOpen (nonzero X Y n) := isOpen_nonzero
      have hxm : (fun w => (q w : Amb n)) ∈ nonzero X Y n :=
        mem_nonzero.2 fun w => CompactMinimumTools.spin_ne_zero _
      obtain ⟨q', hq'⟩ : ∃ q' : Config (X ⊕ Y) n,
          amb (attemptMap a).symm (fun w => (q w : Amb n)) = fun w => (q' w : Amb n) :=
        comp_coe d [a] q
      have hym : (fun w => (q' w : Amb n)) ∈ nonzero X Y n :=
        mem_nonzero.2 fun w => CompactMinimumTools.spin_ne_zero _
      have hC' : ∀ i ≤ k, ‖iteratedFDerivWithin ℝ i (comp d l) (nonzero X Y n)
          (amb (attemptMap a).symm fun w => (q w : Amb n))‖ ≤ growth C ^ (k * l.length) := by
        intro i hi
        rw [hq', iteratedFDerivWithin_of_isOpen i hO hym]
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · rw [norm_iteratedFDeriv_zero]
          obtain ⟨q'', h''⟩ := comp_coe d l q'
          rw [h'']
          exact (norm_coe_le q'').trans (one_le_pow₀ hΛ)
        · exact (ih hl' q' hi0 (hi.trans hk9)).trans
            (pow_le_pow_right₀ hΛ (Nat.mul_le_mul_right _ hi))
      have hD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDerivWithin ℝ i (amb (attemptMap a).symm)
          (nonzero X Y n) (fun w => (q w : Amb n))‖ ≤ (C ^ 2) ^ i := by
        intro i hi hik
        rw [iteratedFDerivWithin_of_isOpen i hO hxm, ← pow_mul]
        exact (step_jet hd hs a ha q hi (hik.trans hk9)).trans
          (pow_le_pow_right₀ hC (by omega))
      have hm : ((k : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
      have h := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := comp d l)
        (f := amb (attemptMap a).symm) (n := k) (s := nonzero X Y n) (t := nonzero X Y n)
        (x := fun w => (q w : Amb n)) (N := ((⊤ : ℕ∞) : WithTop ℕ∞)) (comp_smooth hs l hl')
        (comp_smooth hs [a] (by simpa using ha)) hm hO.uniqueDiffOn hO.uniqueDiffOn
        (fun v hv => amb_mem _ hv) hxm hC' hD
      rw [iteratedFDerivWithin_of_isOpen k hO hxm] at h
      refine h.trans ?_
      have hfac : (k ! : ℝ) * (C ^ 2) ^ k ≤ growth C ^ k := by
        unfold growth
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h1 : k ! ≤ (9 !) ^ k := (Nat.factorial_le hk9).trans
          (Nat.le_self_pow (by omega) _)
        exact_mod_cast h1
      rw [List.length_cons, Nat.mul_add, Nat.mul_one, pow_add]
      calc (k ! : ℝ) * growth C ^ (k * l.length) * (C ^ 2) ^ k
          = growth C ^ (k * l.length) * ((k ! : ℝ) * (C ^ 2) ^ k) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hfac (pow_nonneg (zero_le_one.trans hΛ) _)

/-! ### The energy after the inverse moves -/

/-- Each block is read through the attempts which move it. -/
private noncomputable def blockwiseComp (l : List (Attempt d.rules)) (v : X ⊕ Y → Amb n) :
    X ⊕ Y → Amb n :=
  fun z => comp d (l.filter (keep d (d.blockOf z))) v z

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
private theorem filter_isSome (l : List (Attempt d.rules)) (o : Site R R) :
    ∀ a ∈ l.filter (keep d o), a.2.isSome := by
  intro a ha
  have h := (List.mem_filter.1 ha).2
  rw [keep, Bool.and_eq_true] at h
  exact h.1

omit [Fintype J] [LinearOrder J] [NeZero R] in
private theorem blockwiseComp_smooth {C : ℝ} {P : ℕ} (hs : RuleSmooth d C P)
    (l : List (Attempt d.rules)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (blockwiseComp l) (nonzero X Y n) :=
  contDiffOn_pi.2 fun _ => contDiffOn_pi.1 (comp_smooth hs _ (filter_isSome l _)) _

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
private theorem blockwiseComp_mem (l : List (Attempt d.rules)) {v : X ⊕ Y → Amb n}
    (hv : v ∈ nonzero X Y n) : blockwiseComp l v ∈ nonzero X Y n :=
  mem_nonzero.2 fun _ => mem_nonzero.1 (comp_mem d _ hv) _

omit [DecidableEq X] [DecidableEq Y] in
private theorem blockwiseComp_unit {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
    (hd : RuleProperties d C P c₀ cPath) (l : List (Attempt d.rules)) {v : X ⊕ Y → Amb n}
    (hv : v ∈ nonzero X Y n) :
    unitState (blockwiseComp l v) (mem_nonzero.1 (blockwiseComp_mem l hv)) =
      undoList d l (unitState v (mem_nonzero.1 hv)) := by
  have hj : ∀ (w : X ⊕ Y → Amb n) (hw : ∀ z, w z ≠ 0) (z : X ⊕ Y),
      joinState (unitState w hw) z = unitSpin (w z) (hw z) := fun w hw z => by
    rw [unitState, joinState_splitState]
  have h : joinState (unitState (blockwiseComp l v)
      (mem_nonzero.1 (blockwiseComp_mem l hv))) =
      joinState (undoList d l (unitState v (mem_nonzero.1 hv))) := by
    funext z
    have h1 := mem_nonzero.1 (comp_mem d (l.filter (keep d (d.blockOf z))) hv)
    have h2 := comp_unit d (l.filter (keep d (d.blockOf z))) (mem_nonzero.1 hv) h1
    have h3 := undoList_filter hd.blockMap hd.locality (d.blockOf z) l
      (r := unitState v (mem_nonzero.1 hv)) (r' := unitState v (mem_nonzero.1 hv))
      (fun _ _ => rfl) z rfl
    rw [h3, ← h2, hj, hj]
    rfl
  exact congrArg splitState h

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
private theorem blockwiseComp_coe (l : List (Attempt d.rules)) (q : Config (X ⊕ Y) n) :
    ∃ q' : Config (X ⊕ Y) n,
      blockwiseComp l (fun w => (q w : Amb n)) = fun w => (q' w : Amb n) := by
  have h : ∀ z, ∃ s : Sph n, blockwiseComp l (fun w => (q w : Amb n)) z = (s : Amb n) := by
    intro z
    obtain ⟨q', hq'⟩ := comp_coe d (l.filter (keep d (d.blockOf z))) q
    exact ⟨q' z, congrFun hq' z⟩
  choose s hs using h
  exact ⟨s, funext hs⟩

omit [DecidableEq X] [DecidableEq Y] in
private theorem undone_ext {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
    (hd : RuleProperties d C P c₀ cPath) (l : List (Attempt d.rules)) {v : X ⊕ Y → Amb n}
    (hv : v ∈ nonzero X Y n) :
    normalizedExtension ((fun r => d.energy (undoList d l r)) ∘ splitState) v =
      normalizedExtension (d.energy ∘ splitState) (blockwiseComp l v) := by
  rw [normalizedExtension, normalizedExtension, dite_eq_left (mem_nonzero.1 hv),
    dite_eq_left (mem_nonzero.1 (blockwiseComp_mem l hv))]
  exact congrArg d.energy (blockwiseComp_unit hd l hv).symm

omit [DecidableEq X] [DecidableEq Y] in
/-- The states at which the base point and its undone state sit. -/
private theorem base_data {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
    (hd : RuleProperties d C P c₀ cPath) (l : List (Attempt d.rules)) (r : State X Y n) :
    (fun w => (joinState r w : Amb n)) ∈ nonzero X Y n ∧
      blockwiseComp l (fun w => (joinState r w : Amb n)) =
        fun w => (joinState (undoList d l r) w : Amb n) := by
  have hx : (fun w => (joinState r w : Amb n)) ∈ nonzero X Y n :=
    mem_nonzero.2 fun w => CompactMinimumTools.spin_ne_zero _
  refine ⟨hx, ?_⟩
  obtain ⟨q', hq'⟩ := blockwiseComp_coe l (joinState r)
  have h := blockwiseComp_unit hd l hx
  rw [unitState_of_coe _ q' hq', unitState_of_coe _ (joinState r) rfl] at h
  rw [hq']
  have h' : q' = joinState (undoList d l r) := by
    rw [← joinState_splitState q']
    exact congrArg joinState h
  rw [h']

omit [DecidableEq X] [DecidableEq Y] in
private theorem energy_smoothAt {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
    (hd : RuleProperties d C P c₀ cPath) {r : State X Y n} (hr : r ∈ d.chart) :
    ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension (d.energy ∘ splitState))
      (fun w => (joinState r w : Amb n)) := by
  have hO : IsOpen (ambientChart (splitState ⁻¹' d.chart :
      Set (Config (X ⊕ Y) n))) :=
    CompactMinimumTools.isOpen_ambientChart (hd.domains.1.preimage
      ((continuous_pi fun a => continuous_apply (Sum.inl a)).prodMk
        (continuous_pi fun a => continuous_apply (Sum.inr a))))
  refine hd.energy.2.contDiffAt (hO.mem_nhds ?_)
  exact CompactMinimumTools.chart_ambient_coe _ (q := joinState r) hr

/-- The energy and the undone energy are smooth at a state whose undone state is in the
chart. -/
theorem undone_smoothAt {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
    (hd : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (l : List (Attempt d.rules)) {r : State X Y n} (hr : undoList d l r ∈ d.chart) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (normalizedExtension ((fun r => d.energy (undoList d l r)) ∘ splitState))
      (fun w => (joinState r w : Amb n)) := by
  obtain ⟨hx, hHx⟩ := base_data hd l r
  have hH : ContDiffAt ℝ (⊤ : ℕ∞) (blockwiseComp l) (fun w => (joinState r w : Amb n)) :=
    (blockwiseComp_smooth hs l).contDiffAt (isOpen_nonzero.mem_nhds hx)
  have hE := energy_smoothAt hd hr
  rw [← hHx] at hE
  refine (hE.comp _ hH).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_nonzero.mem_nhds hx] with v hv
  exact undone_ext hd l hv

/-- P2:L2232–2235: the chain rule bound for the undone energy. -/
theorem undone_jet_le {C : ℝ} {P : ℕ} {c₀ cPath α : ℝ} {sStar : ℕ}
    (hd : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (hi : Incoming d C P α sStar) (hα : 0 ≤ α) (l : List (Attempt d.rules))
    {r : State X Y n} (hr : undoList d l r ∈ d.chart) {m : ℕ} (I : Fin m → X ⊕ Y)
    (v : Fin m → Amb n) (hI : admissibleJet I) (hv : ∀ i, ‖v i‖ ≤ 1) {N : ℕ}
    (hN : ∀ i, (l.filter (keep d (d.blockOf (I i)))).length ≤ N) :
    |jointJet (fun r => d.energy (undoList d l r)) r I v| ≤
      chainConst C * d.b ^ P * growth C ^ (9 * N) := by
  have hC : 1 ≤ C := hd.positive.1
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hΛ := one_le_growth hC
  have hΛ0 : 0 ≤ growth C := zero_le_one.trans hΛ
  have hb : 0 ≤ d.b := zero_le_one.trans hd.positive.2.1
  have hm : 1 ≤ m := hI.1
  have hm9 : m ≤ 9 := by rcases hI.2 with h | h <;> omega
  obtain ⟨hx, hHx⟩ := base_data hd l r
  set x : X ⊕ Y → Amb n := fun w => (joinState r w : Amb n) with hxdef
  set y : X ⊕ Y → Amb n := fun w => (joinState (undoList d l r) w : Amb n) with hydef
  set e : Fin m → X ⊕ Y → Amb n := fun i => Pi.single (I i) (v i) with he
  set E := normalizedExtension (d.energy ∘ splitState) with hE
  set H := blockwiseComp l with hHdef
  have hH : ContDiffAt ℝ (⊤ : ℕ∞) H x :=
    (blockwiseComp_smooth hs l).contDiffAt (isOpen_nonzero.mem_nhds hx)
  have hEy : ContDiffAt ℝ (⊤ : ℕ∞) E y := energy_smoothAt hd hr
  have hmt : ((m : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  have hjet : jointJet (fun r => d.energy (undoList d l r)) r I v =
      iteratedFDeriv ℝ m (E ∘ H) x e := by
    have h : normalizedExtension ((fun r => d.energy (undoList d l r)) ∘ splitState)
        =ᶠ[𝓝 x] E ∘ H := by
      filter_upwards [isOpen_nonzero.mem_nhds hx] with w hw
      exact undone_ext hd l hw
    change iteratedFDeriv ℝ m (normalizedExtension
      ((fun r => d.energy (undoList d l r)) ∘ splitState)) x e = _
    rw [(h.iteratedFDeriv ℝ m).eq_of_nhds]
  rw [← hHx] at hEy
  rw [hjet, iteratedFDeriv_comp hEy hH hmt]
  simp only [FormalMultilinearSeries.taylorComp, sum_apply]
  have hterm : ∀ c : OrderedFinpartition m,
      ‖(ftaylorSeries ℝ E (H x)).compAlongOrderedFinpartition (ftaylorSeries ℝ H x) c e‖ ≤
        C ^ 10 * d.b ^ P * growth C ^ (9 * N) := by
    intro c
    set w : Fin c.length → X ⊕ Y → Amb n := fun j =>
      iteratedFDeriv ℝ (c.partSize j) H x (fun i => e (c.emb j i)) with hw
    change ‖iteratedFDeriv ℝ c.length E (H x) w‖ ≤ _
    rw [hHx]
    have hs9 : ∀ j, c.partSize j ≤ 9 := fun j => (c.partSize_le j).trans hm9
    have hcomp : ∀ j z, w j z = iteratedFDeriv ℝ (c.partSize j)
        (fun v => comp d (l.filter (keep d (d.blockOf z))) v z) x
          (fun i => e (c.emb j i)) := by
      intro j z
      exact component_jet (hH.of_le (WithTop.coe_le_coe.2 le_top)) _ z
    have hfs : ∀ j z, ContDiffOn ℝ (c.partSize j)
        (fun v => comp d (l.filter (keep d (d.blockOf z))) v z) (nonzero X Y n) := by
      intro j z
      exact (contDiffOn_pi.1 (comp_smooth hs _ (filter_isSome l _)) z).of_le
        (WithTop.coe_le_coe.2 le_top)
    have hpatch : ∀ (S : X ⊕ Y → Prop) [DecidablePred S], ∀ u ∈ nonzero X Y n,
        (fun w => if S w then u w else x w) ∈ nonzero X Y n := by
      intro S _ u hu
      refine mem_nonzero.2 fun w => ?_
      split_ifs
      exacts [mem_nonzero.1 hu w, mem_nonzero.1 hx w]
    have hblock : ∀ j z, w j z ≠ 0 → ∀ i, d.blockOf (I (c.emb j i)) = d.blockOf z := by
      intro j z hne i
      by_contra hcon
      refine hne ?_
      rw [hcomp]
      refine HistoryAffine.iteratedFDeriv_eq_zero_of_unread isOpen_nonzero (hfs j z) hx
        (fun w => d.blockOf w = d.blockOf z) ?_ _ ⟨i, fun a ha => ?_⟩
      · filter_upwards [isOpen_nonzero.mem_nhds hx] with u hu
        exact comp_blockAgree d hd.blockMap _ hu (hpatch _ u hu) (o := d.blockOf z)
          (fun w hw => (ite_eq_left hw).symm) z rfl
      · exact Pi.single_eq_of_ne (fun h : a = I (c.emb j i) => hcon (h ▸ ha)) _
    have hfine : (∀ i, (I i).isRight) → ∀ j z, w j z ≠ 0 → z.isRight := by
      intro hR j z hne
      obtain x0 | y0 := z
      swap
      · rfl
      refine absurd ?_ hne
      rw [hcomp]
      have hpos := c.partSize_pos j
      refine HistoryAffine.iteratedFDeriv_eq_zero_of_unread isOpen_nonzero (hfs j _) hx
        (fun w => w.isLeft = true) ?_ _ ⟨⟨0, hpos⟩, fun a ha => ?_⟩
      · filter_upwards [isOpen_nonzero.mem_nhds hx] with u hu
        exact comp_fine d _ hu (hpatch _ u hu) (fun _ => (ite_eq_left rfl).symm) x0
      · refine Pi.single_eq_of_ne (fun h : a = I (c.emb j ⟨0, hpos⟩) => ?_) _
        have h' := hR (c.emb j ⟨0, hpos⟩)
        rw [← h] at h'
        cases a <;> simp at ha h'
    have hnorm : ∀ j z, ‖w j z‖ ≤ growth C ^ (c.partSize j * N) := by
      intro j z
      rcases eq_or_ne (w j z) 0 with h0 | h0
      · rw [h0, norm_zero]
        exact pow_nonneg hΛ0 _
      have hlen : (l.filter (keep d (d.blockOf z))).length ≤ N := by
        rw [← hblock j z h0 ⟨0, c.partSize_pos j⟩]
        exact hN _
      have hpos : 1 ≤ c.partSize j := c.partSize_pos j
      have hcs : ContDiffAt ℝ (c.partSize j) (comp d (l.filter (keep d (d.blockOf z)))) x :=
        ((comp_smooth hs _ (filter_isSome l _)).contDiffAt
          (isOpen_nonzero.mem_nhds hx)).of_le (WithTop.coe_le_coe.2 le_top)
      rw [hcomp, ← component_jet hcs]
      refine (norm_le_pi_norm _ _).trans ((ContinuousMultilinearMap.le_opNorm _ _).trans ?_)
      have h1 := comp_jet hd hs _ (filter_isSome l (d.blockOf z)) (joinState r) hpos (hs9 j)
      have h2 : ∏ i, ‖e (c.emb j i)‖ ≤ 1 := Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        fun i _ => by
          rw [he]
          exact (Pi.norm_single _).le.trans (hv _)
      refine (mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        (pow_nonneg hΛ0 _)).trans ?_
      rw [mul_one]
      exact pow_le_pow_right₀ hΛ (Nat.mul_le_mul_left _ hlen)
    set A : Fin c.length → Finset (X ⊕ Y) := fun j => Finset.univ.filter fun z =>
      d.blockOf z = d.blockOf (I (c.emb j ⟨0, c.partSize_pos j⟩)) with hA
    have hsupp : ∀ j z, z ∉ A j → w j z = 0 := by
      intro j z hz
      by_contra hne
      exact hz (by rw [hA]; simpa using (hblock j z hne _).symm)
    rw [HistoryAffine.multilinear_eq_sum_single _ A w hsupp]
    set M := iteratedFDeriv ℝ c.length E y with hM
    have hsum : ∑ j, c.partSize j = m := by
      have h := Fintype.card_congr c.equivSigma
      simpa [Fintype.card_sigma] using h
    have hsingle : ∀ z : Fin c.length → X ⊕ Y,
        ‖M fun j => Pi.single (z j) (w j (z j))‖ ≤ C * d.b ^ P * growth C ^ (m * N) := by
      intro z
      have hrhs : 0 ≤ C * d.b ^ P * growth C ^ (m * N) :=
        mul_nonneg (mul_nonneg hC0 (pow_nonneg hb _)) (pow_nonneg hΛ0 _)
      by_cases h0 : ∃ j, w j (z j) = 0
      · obtain ⟨j, hj⟩ := h0
        rw [M.map_coord_zero j (by rw [hj, Pi.single_zero]), norm_zero]
        exact hrhs
      push Not at h0
      have hadm : admissibleJet z := by
        refine ⟨c.length_pos (by omega), ?_⟩
        have hlm : c.length ≤ m := c.length_le
        by_cases h8 : c.length ≤ 8
        · exact Or.inl h8
        refine Or.inr ⟨by omega, fun j => ?_⟩
        rcases hI.2 with h | h
        · omega
        · exact hfine h.2 j _ (h0 j)
      have hunit : ∀ u : Fin c.length → Amb n, (∀ i, ‖u i‖ ≤ 1) →
          ‖M fun j => Pi.single (z j) (u j)‖ ≤ C * d.b ^ P := by
        intro u hu
        have h := hi.bounds _ hr c.length z u hadm hu
        refine le_trans h (mul_le_of_le_one_right (mul_nonneg hC0 (pow_nonneg hb _)) ?_)
        rw [Real.exp_le_one_iff, neg_mul, neg_nonpos]
        positivity
      refine (norm_single_le M z hunit _).trans
        (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC0 (pow_nonneg hb _)))
      refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => hnorm j _).trans ?_
      rw [Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul, hsum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun z _ => hsingle z).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset]
    have hcard : ((∏ j, (A j).card : ℕ) : ℝ) ≤ C ^ 9 := by
      rw [Nat.cast_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
        fun j _ => hd.blockSize _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_right₀ hC (c.length_le.trans hm9)
    have h10 : C ^ 10 * d.b ^ P * growth C ^ (9 * N) =
        C ^ 9 * (C * d.b ^ P * growth C ^ (9 * N)) := by ring
    rw [h10]
    refine mul_le_mul hcard (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hΛ (Nat.mul_le_mul_right _ hm9))
      (mul_nonneg hC0 (pow_nonneg hb _))) ?_ (pow_nonneg hC0 _)
    exact mul_nonneg (mul_nonneg hC0 (pow_nonneg hb _)) (pow_nonneg hΛ0 _)
  rw [← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ => hterm c).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, chainConst]
  have h1 : (Fintype.card (OrderedFinpartition m) : ℝ) ≤
      ∑ k ∈ Finset.range 10, (Fintype.card (OrderedFinpartition k) : ℝ) :=
    Finset.single_le_sum (f := fun k => (Fintype.card (OrderedFinpartition k) : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.2 (by omega))
  refine (mul_le_mul_of_nonneg_right h1 (mul_nonneg (mul_nonneg (pow_nonneg hC0 _)
    (pow_nonneg hb _)) (pow_nonneg hΛ0 _))).trans (le_of_eq ?_)
  ring

/-- Where no attempt moves a differentiated block, the jet of the undone energy is the jet
of the energy at the undone state. -/
theorem undone_jet_eq {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
    (hd : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (l : List (Attempt d.rules)) {r : State X Y n} (hr : undoList d l r ∈ d.chart) {m : ℕ}
    (I : Fin m → X ⊕ Y) (v : Fin m → Amb n)
    (h0 : ∀ i, l.filter (keep d (d.blockOf (I i))) = []) :
    jointJet (fun r => d.energy (undoList d l r)) r I v =
      jointJet d.energy (undoList d l r) I v := by
  obtain ⟨hx, hHx⟩ := base_data hd l r
  set x : X ⊕ Y → Amb n := fun w => (joinState r w : Amb n) with hxdef
  set y : X ⊕ Y → Amb n := fun w => (joinState (undoList d l r) w : Amb n) with hydef
  set e : Fin m → X ⊕ Y → Amb n := fun i => Pi.single (I i) (v i) with he
  set E := normalizedExtension (d.energy ∘ splitState) with hE
  set F := normalizedExtension ((fun r => d.energy (undoList d l r)) ∘ splitState) with hF
  set L : (Fin m → ℝ) →L[ℝ] (X ⊕ Y → Amb n) :=
    ∑ i, (ContinuousLinearMap.proj i).smulRight (e i) with hLdef
  have hL : ∀ t, L t = ∑ i, t i • e i := fun t => by simp [hLdef]
  have hL1 : ∀ k, L (Pi.single k 1) = e k := fun k => by
    simp [hL, Pi.single_apply, ite_smul]
  have hL0 : x + L 0 = x := by simp
  have hL0' : y + L 0 = y := by simp
  have hshift : ∀ᶠ t in 𝓝 (0 : Fin m → ℝ), F (x + L t) = E (y + L t) := by
    have hmem : ∀ᶠ t in 𝓝 (0 : Fin m → ℝ), x + L t ∈ nonzero X Y n := by
      refine (continuous_const.add L.continuous).continuousAt.preimage_mem_nhds ?_
      change nonzero X Y n ∈ 𝓝 (x + L 0)
      rw [hL0]
      exact isOpen_nonzero.mem_nhds hx
    filter_upwards [hmem] with t ht
    have hHt : blockwiseComp l (x + L t) = y + L t := by
      funext z
      by_cases hz : ∃ i, d.blockOf (I i) = d.blockOf z
      · obtain ⟨i, hi⟩ := hz
        have hnil : l.filter (keep d (d.blockOf z)) = [] := hi ▸ h0 i
        have hyz : y z = x z := by
          rw [← hHx]
          change comp d (l.filter (keep d (d.blockOf z))) x z = x z
          rw [hnil]
          rfl
        change comp d (l.filter (keep d (d.blockOf z))) (x + L t) z = y z + L t z
        rw [hnil, hyz]
        rfl
      · have hLz : L t z = 0 := by
          rw [hL, Finset.sum_apply]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [Pi.smul_apply, he]
          dsimp only
          rw [Pi.single_eq_of_ne (fun h : z = I i => hz ⟨i, h ▸ rfl⟩), smul_zero]
        have hyz : y z = blockwiseComp l x z := by rw [hHx]
        rw [Pi.add_apply, hLz, add_zero, hyz]
        refine comp_blockAgree d hd.blockMap _ ht hx (o := d.blockOf z) (fun w hw => ?_) z rfl
        have hLw : L t w = 0 := by
          rw [hL, Finset.sum_apply]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [Pi.smul_apply, he]
          dsimp only
          rw [Pi.single_eq_of_ne (fun h : w = I i => hz ⟨i, h ▸ hw⟩), smul_zero]
        rw [Pi.add_apply, hLw, add_zero]
    rw [hF, undone_ext hd l ht, hHt]
  have hmt : ((m : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  have hpull : ∀ (G : (X ⊕ Y → Amb n) → ℝ) (z : X ⊕ Y → Amb n),
      ContDiffAt ℝ (⊤ : ℕ∞) G z → z + L 0 = z →
      iteratedFDeriv ℝ m (fun t => G (z + L t)) 0 (fun i => Pi.single i 1) =
        iteratedFDeriv ℝ m G z e := by
    intro G z hG hz
    obtain ⟨U, hUmem, hU⟩ := (hG.of_le hmt).contDiffOn le_rfl (by simp)
    obtain ⟨V, hVU, hVo, hzV⟩ := mem_nhds_iff.1 hUmem
    rw [HistoryAffine.iteratedFDeriv_comp_affine hVo (hU.mono hVU) z L 0 (by rwa [hz]), hz]
    simp only [hL1]
  have hFs : ContDiffAt ℝ (⊤ : ℕ∞) F x := undone_smoothAt hd hs l hr
  have hEs : ContDiffAt ℝ (⊤ : ℕ∞) E y := energy_smoothAt hd hr
  change iteratedFDeriv ℝ m F x e = iteratedFDeriv ℝ m E y e
  rw [← hpull F x hFs hL0, ← hpull E y hEs hL0',
    (EventuallyEq.iteratedFDeriv ℝ hshift m).eq_of_nhds]

end SigmaModel.HistoryInsertionSmallness
