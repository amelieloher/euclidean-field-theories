module

public import SigmaModel.Defs.Grad.Metric
public import SigmaModel.Proofs.Hist.PartitionSmooth.Factors
public import SigmaModel.Proofs.Hist.InverseExists.Collections

/-!
# The differential of the reconstructed spins, block by block

Used for `GradHistoryBlock` (P2:L3538–3541). The inverse moves act blockwise with bounded
derivatives and fix untouched blocks; the moves which act on one block belong to one history of
a collection, and their number is at most the number of failures of that history.
-/

public section

open Set Filter SigmaModel.Compact SigmaModel.Hist SigmaModel.Grad
open scoped Topology

namespace SigmaModel.GradHistoryBlock

open HistoryPartitionSmooth

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  (d : StepData X Y (Site R R) J n) {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}

/-- The sum of the norms of the velocities at the sites of one block. -/
@[expose] noncomputable def blockNorm (o : Site R R) (w : X ⊕ Y → Amb n) : ℝ :=
  ∑ z ∈ Finset.univ.filter (fun z => d.blockOf z = o), ‖w z‖

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] [NeZero R] in
theorem blockNorm_nonneg (o : Site R R) (w : X ⊕ Y → Amb n) : 0 ≤ blockNorm d o w :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- The number of accepted moves of a list of attempts which act on a block. -/
def moves (o : Site R R) (l : List (Attempt d.rules)) : ℕ :=
  l.countP fun a => a.2.isSome && decide (o ∈ (d.rules a.1).moving)

omit [Fintype J] [LinearOrder J] [NeZero R] in
private theorem differentiableAt_attempt (hs : RuleSmooth d C P) (a : Attempt d.rules)
    (s : State X Y n) : DifferentiableAt ℝ (transport (attemptMap a).symm) (amb s) := by
  obtain ⟨B, hB⟩ := uniformJets_attempt d hs 1
  exact (hB a (amb s) ⟨s, rfl⟩).smooth.differentiableAt (by simp)

omit [Fintype J] [LinearOrder J] [NeZero R] in
theorem differentiableAt_back (hs : RuleSmooth d C P) (l : List (Attempt d.rules))
    (s : State X Y n) : DifferentiableAt ℝ (transport (back d l)) (amb s) := by
  obtain ⟨B, hB⟩ := uniformJets_back d hs l.length 1
  exact (hB ⟨l, le_rfl⟩ (amb s) ⟨s, rfl⟩).smooth.differentiableAt (by simp)

omit [DecidableEq X] [DecidableEq Y] in
private theorem fderiv_transport_comp {T₁ T₂ : State X Y n → State X Y n} {s : State X Y n}
    (h₁ : DifferentiableAt ℝ (transport T₁) (amb s))
    (h₂ : DifferentiableAt ℝ (transport T₂) (amb (T₁ s))) (w : X ⊕ Y → Amb n) :
    fderiv ℝ (transport (fun r => T₂ (T₁ r))) (amb s) w =
      fderiv ℝ (transport T₂) (amb (T₁ s)) (fderiv ℝ (transport T₁) (amb s) w) := by
  have he : transport (fun r => T₂ (T₁ r)) =ᶠ[𝓝 (amb s)] transport T₂ ∘ transport T₁ := by
    filter_upwards [isOpen_nonzero.mem_nhds (amb_mem_nonzero s)] with v hv
    rw [Function.comp_apply, transport_of_mem _ hv, transport_of_mem _ hv, transport_amb]
  rw [← transport_amb T₁ s] at h₂ ⊢
  rw [he.fderiv_eq, fderiv_comp _ h₂ h₁]
  rfl

omit [DecidableEq X] [DecidableEq Y] in
private theorem hasFDerivAt_site {T : State X Y n → State X Y n} {p : X ⊕ Y → Amb n}
    (h : DifferentiableAt ℝ (transport T) p) (z : X ⊕ Y) :
    HasFDerivAt (fun v => transport T v z)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ⊕ Y => Amb n) z).comp
        (fderiv ℝ (transport T) p)) p :=
  hasFDerivAt_pi'.mp h.hasFDerivAt z

omit [DecidableEq X] [DecidableEq Y] in
/-- The differential of a map of states sends every velocity to a tangent velocity. -/
theorem tangent_fderiv_transport {T : State X Y n → State X Y n} {s : State X Y n}
    (h : DifferentiableAt ℝ (transport T) (amb s)) (w : X ⊕ Y → Amb n) :
    Tangent (joinState (T s)) (fderiv ℝ (transport T) (amb s) w) := by
  intro z
  have hc : (fun v => ‖transport T v z‖ ^ 2) =ᶠ[𝓝 (amb s)] fun _ => (1 : ℝ) := by
    filter_upwards [isOpen_nonzero.mem_nhds (amb_mem_nonzero s)] with v hv
    rw [transport_of_mem _ hv]
    simp [amb]
  have h1 := (hasFDerivAt_site h z).norm_sq
  have h2 := (h1.congr_of_eventuallyEq hc.symm).unique (hasFDerivAt_const (1 : ℝ) (amb s))
  have h3 := congrArg (fun L => L w) h2
  have h4 : transport T (amb s) z = (joinState (T s) z : Amb n) :=
    congrFun (transport_amb T s) z
  simpa [h4] using h3

omit [DecidableEq X] [DecidableEq Y] in
/-- A tangent velocity is unchanged at a site which the map fixes. -/
private theorem fderiv_transport_fixed {T : State X Y n → State X Y n} {s : State X Y n}
    (h : DifferentiableAt ℝ (transport T) (amb s)) {z : X ⊕ Y}
    (hz : ∀ r, joinState (T r) z = joinState r z) (w : X ⊕ Y → Amb n)
    (hw : inner ℝ (amb s z) (w z) = 0) : fderiv ℝ (transport T) (amb s) w z = w z := by
  set p := amb s with hp
  have h1 : ‖p z‖ = 1 := by simp [hp, amb]
  have he : (fun v => transport T v z) =ᶠ[𝓝 p] fun v => (Real.sqrt (‖v z‖ ^ 2))⁻¹ • v z := by
    filter_upwards [isOpen_nonzero.mem_nhds (amb_mem_nonzero s)] with v hv
    change lift (fun r => (joinState (T r) z : Amb n)) v = _
    rw [lift_of_mem _ hv, hz, stateOf, joinState_splitState, Real.sqrt_sq (norm_nonneg _)]
    rfl
  have hproj : HasFDerivAt (fun v : X ⊕ Y → Amb n => v z)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ⊕ Y => Amb n) z) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ⊕ Y => Amb n) z).hasFDerivAt
  have hsq := hproj.norm_sq
  have hsqrt := hsq.sqrt (by rw [h1]; norm_num)
  have hinv := (hasDerivAt_inv (x := Real.sqrt (‖p z‖ ^ 2))
    (by rw [h1]; norm_num)).comp_hasFDerivAt p hsqrt
  have hmul := hinv.smul hproj
  have h2 := ((hasFDerivAt_site h z).congr_of_eventuallyEq he.symm).unique hmul
  have h3 := congrArg (fun L => L w) h2
  simpa [h1, hw] using h3

/-- The differential of one inverse move at one site sees only the block of that site. -/
private theorem norm_fderiv_moved (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (j : J) (mark : (d.rules j).Mark) (s : State X Y n) (w : X ⊕ Y → Amb n) (z : X ⊕ Y) :
    ‖fderiv ℝ (transport ((d.rules j).map mark).symm) (amb s) w z‖ ≤
      C * blockNorm d (d.blockOf z) w := by
  classical
  set T : State X Y n → State X Y n := ⇑((d.rules j).map mark).symm with hT
  have hd : DifferentiableAt ℝ (transport T) (amb s) :=
    differentiableAt_attempt d hs ⟨j, some mark⟩ s
  set f : (X ⊕ Y → Amb n) → Amb n := fun v => transport T v z with hf
  have hfd : DifferentiableAt ℝ f (amb s) := (hasFDerivAt_site hd z).differentiableAt
  have hcomp : fderiv ℝ (transport T) (amb s) w z = fderiv ℝ f (amb s) w := by
    rw [hf, (hasFDerivAt_site hd z).fderiv]
    rfl
  have hC : 0 ≤ C := zero_le_one.trans hp.positive.1
  have hsingle (y : X ⊕ Y) (e : Amb n) : ‖fderiv ℝ f (amb s) (Pi.single y e)‖ ≤ C * ‖e‖ := by
    by_cases he : e = 0
    · subst he
      simp
    have hu : ‖‖e‖⁻¹ • e‖ ≤ 1 := (norm_smul_inv_norm (𝕜 := ℝ) he).le
    have hb := (hs.mapBound 1 (fun _ => y) (fun _ => ‖e‖⁻¹ • e) s le_rfl (by norm_num)
      (fun _ => hu) j mark z).2
    unfold vectorJet jet at hb
    rw [iteratedFDeriv_one_apply] at hb
    change ‖fderiv ℝ f (amb s) (Pi.single y (‖e‖⁻¹ • e))‖ ≤ C at hb
    rw [Pi.single_smul, map_smul, norm_smul, norm_inv, norm_norm,
      inv_mul_le_iff₀ (norm_pos_iff.mpr he), mul_comm] at hb
    exact hb
  have hzero (y : X ⊕ Y) (hy : d.blockOf y ≠ d.blockOf z) (e : Amb n) :
      fderiv ℝ f (amb s) (Pi.single y e) = 0 := by
    set u : X ⊕ Y → Amb n := Pi.single y e with hu
    have hγ : HasDerivAt (fun t : ℝ => amb s + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (amb s)
    have hline : HasDerivAt (fun t : ℝ => f (amb s + t • u)) (fderiv ℝ f (amb s) u) 0 :=
      hfd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by simp)
    have hnear : ∀ᶠ t : ℝ in 𝓝 0, amb s + t • u ∈ nonzero X Y n :=
      hγ.continuousAt.preimage_mem_nhds (isOpen_nonzero.mem_nhds (by
        simpa using amb_mem_nonzero s))
    have hconst : (fun t : ℝ => f (amb s + t • u)) =ᶠ[𝓝 0]
        fun _ => (joinState (T s) z : Amb n) := by
      filter_upwards [hnear] with t ht
      change lift (fun r => (joinState (T r) z : Amb n)) _ = _
      rw [lift_of_mem _ ht]
      set s' := stateOf _ ht with hs'
      have hag (z' : X ⊕ Y) (hz' : d.blockOf z' = d.blockOf z) :
          joinState s' z' = joinState s z' := by
        have hne : z' ≠ y := fun h => hy (h ▸ hz')
        apply Subtype.ext
        rw [hs', stateOf, joinState_splitState]
        change hat ((amb s + t • u) z') = _
        rw [Pi.add_apply, Pi.smul_apply, hu, Pi.single_eq_of_ne hne, smul_zero, add_zero, hat,
          amb, norm_eq_of_mem_sphere, inv_one, one_smul]
      have hb := ((hp.blockMap j) mark).2 (d.blockOf z) s' s
        (fun x hx => hag (.inl x) hx) (fun y' hy' => hag (.inr y') hy')
      refine congrArg Subtype.val ?_
      cases z with
      | inl x => exact hb.1 x rfl
      | inr y' => exact hb.2 y' rfl
    exact hline.unique ((hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hconst)
  have hw : w = ∑ y, Pi.single y (w y) := (Finset.univ_sum_single w).symm
  rw [hcomp]
  conv_lhs => rw [hw]
  rw [map_sum, blockNorm, Finset.mul_sum, Finset.sum_filter]
  refine norm_sum_le_of_le _ fun y _ => ?_
  split_ifs with hy
  · exact hsingle y (w y)
  · rw [hzero y hy, norm_zero]

omit [DecidableEq X] [DecidableEq Y] in
/-- An accepted move or a success which does not act on the block fixes its sites. -/
private theorem attempt_fixed (hp : RuleProperties d C P c₀ cPath) {o : Site R R}
    {a : Attempt d.rules} (ha : ¬(a.2.isSome && decide (o ∈ (d.rules a.1).moving)) = true)
    {z : X ⊕ Y} (hz : d.blockOf z = o) (r : State X Y n) :
    joinState ((attemptMap a).symm r) z = joinState r z := by
  obtain ⟨j, _ | mark⟩ := a
  · rfl
  have ho : o ∉ (d.rules j).moving := by simpa using ha
  have hl := hp.locality j
  change joinState (((d.rules j).map mark).symm r) z = joinState r z
  set r' := ((d.rules j).map mark).symm r with hr'
  have hr : (d.rules j).map mark r' = r := Equiv.apply_symm_apply _ _
  cases z with
  | inl x =>
    have hx : d.block x = o := hz
    have := hl.2.1 r' mark x (hx ▸ ho)
    rw [hr] at this
    exact this.symm
  | inr y =>
    have hy : d.obsBlock y = o := hz
    have := hl.2.2.1 r' mark y (hy ▸ ho)
    rw [hr] at this
    exact this.symm

/-- The inverse moves of a list: the block norm grows by at most `C²` for each accepted move on
the block, and a tangent velocity is unchanged there if there is none. -/
private theorem back_bound (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (o : Site R R) (l : List (Attempt d.rules)) (s : State X Y n) (w : X ⊕ Y → Amb n)
    (hw : Tangent (joinState s) w) :
    blockNorm d o (fderiv ℝ (transport (back d l)) (amb s) w) ≤
        (C * C) ^ moves d o l * blockNorm d o w ∧
      (moves d o l = 0 → ∀ z, d.blockOf z = o →
        fderiv ℝ (transport (back d l)) (amb s) w z = w z) := by
  have hC : 1 ≤ C := hp.positive.1
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  induction l generalizing s w with
  | nil =>
    have hz (z : X ⊕ Y) : fderiv ℝ (transport (back d [])) (amb s) w z = w z :=
      fderiv_transport_fixed (differentiableAt_back d hs [] s) (fun _ => rfl) w (hw z)
    have h0 : moves d o [] = 0 := rfl
    refine ⟨?_, fun _ z _ => hz z⟩
    rw [h0, pow_zero, one_mul]
    exact (Finset.sum_congr rfl fun z _ => by rw [hz]).le
  | cons a l ih =>
    have h₁ := differentiableAt_attempt d hs a s
    set T : State X Y n → State X Y n := ⇑(attemptMap a).symm with hT
    set w₁ := fderiv ℝ (transport T) (amb s) w with hw₁
    have htan : Tangent (joinState (T s)) w₁ := tangent_fderiv_transport h₁ w
    have hD : fderiv ℝ (transport (back d (a :: l))) (amb s) w =
        fderiv ℝ (transport (back d l)) (amb (T s)) w₁ :=
      fderiv_transport_comp h₁ (differentiableAt_back d hs l (T s)) w
    rw [hD]
    obtain ⟨hb, h0⟩ := ih (T s) w₁ htan
    have hnn := blockNorm_nonneg d o w
    by_cases ha : (a.2.isSome && decide (o ∈ (d.rules a.1).moving)) = true
    · have hm : moves d o (a :: l) = moves d o l + 1 := List.countP_cons_of_pos ha
      have h1 : blockNorm d o w₁ ≤ (C * C) * blockNorm d o w := by
        obtain ⟨j, _ | mark⟩ := a
        · simp at ha
        have hz (z : X ⊕ Y) (hz : z ∈ Finset.univ.filter fun z => d.blockOf z = o) :
            ‖w₁ z‖ ≤ C * blockNorm d o w := by
          have := norm_fderiv_moved d hp hs j mark s w z
          rw [(Finset.mem_filter.mp hz).2] at this
          exact this
        refine (Finset.sum_le_card_nsmul _ _ _ hz).trans ?_
        rw [nsmul_eq_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (hp.blockSize o) (mul_nonneg hC0 hnn)
      refine ⟨?_, fun h => absurd h (by omega)⟩
      rw [hm, pow_succ, mul_assoc]
      exact hb.trans (mul_le_mul_of_nonneg_left h1 (pow_nonneg (mul_nonneg hC0 hC0) _))
    · have hm : moves d o (a :: l) = moves d o l := List.countP_cons_of_neg ha
      have h1 (z : X ⊕ Y) (hz : d.blockOf z = o) : w₁ z = w z :=
        fderiv_transport_fixed h₁ (attempt_fixed d hp ha hz) w (hw z)
      have h2 : blockNorm d o w₁ = blockNorm d o w :=
        Finset.sum_congr rfl fun z hz => by rw [h1 z (Finset.mem_filter.mp hz).2]
      rw [hm]
      refine ⟨h2 ▸ hb, fun h z hz => ?_⟩
      rw [h0 h z hz, h1 z hz]

omit [DecidableEq X] [DecidableEq Y] in
/-- A move on the block in a valid word is made at one of its failing labels. -/
private theorem failing_of_moves (hp : RuleProperties d C P c₀ cPath) {o : Site R R}
    {g : d.Word} (hg : g.Valid) (h : moves d o g.attempts.reverse ≠ 0) :
    ∃ j ∈ g.1.failures, o ∈ (d.rules j).patch ∧ o ∈ (d.rules j).moving := by
  rw [moves, List.countP_reverse, ← Nat.pos_iff_ne_zero, List.countP_pos_iff] at h
  obtain ⟨a, ha, hpred⟩ := h
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  rw [Bool.and_eq_true, decide_eq_true_eq] at hpred
  have hfail : (g.1.2.2 i).2 = true := (hg.2.1 i).2.1 ▸ hpred.1
  refine ⟨(g.attempt i).1, ?_, (hp.locality _).1 hpred.2, hpred.2⟩
  exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfail⟩, rfl⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem moves_le_count (o : Site R R) {g : d.Word} (hg : g.Valid) :
    moves d o g.attempts.reverse ≤ g.1.count := by
  have h1 : moves d o g.attempts.reverse ≤
      (List.finRange g.1.2.1.val).countP fun i => (g.1.2.2 i).2 := by
    rw [moves, List.countP_reverse, Word.attempts, List.ofFn_eq_map, List.countP_map]
    refine List.countP_mono_left fun i _ hi => ?_
    rw [Function.comp_apply, Bool.and_eq_true] at hi
    exact (hg.2.1 i).2.1 ▸ hi.1
  refine h1.trans_eq ?_
  rw [Shape.count, Finset.card_def, Finset.filter_val, Fin.univ_def,
    ← Multiset.countP_eq_card_filter]
  simp

omit [DecidableEq X] [DecidableEq Y] in
/-- All the moves on one block belong to one history of the collection. -/
private theorem moves_collection (hp : RuleProperties d C P c₀ cPath) (o : Site R R)
    {γ : d.Collection} (hγ : Collection.Valid d.cap γ)
    (h : moves d o ((memberList γ).flatMap fun g => g.attempts.reverse) ≠ 0) :
    ∃ j g, γ j = Sum.inr g ∧ o ∈ g.sites ∧
      moves d o ((memberList γ).flatMap fun g => g.attempts.reverse) ≤ g.1.count := by
  set F : J → ℕ := fun j => Sum.elim (fun _ => 0) (fun g => moves d o g.attempts.reverse) (γ j)
    with hF
  have hlist (L : List J) :
      moves d o ((L.filterMap fun j => (γ j).getRight?).flatMap fun g => g.attempts.reverse) =
        (L.map F).sum := by
    induction L with
    | nil => rfl
    | cons j L ih =>
      rcases hj : γ j with u | g
      · rw [List.filterMap_cons_none (by rw [hj]; rfl), List.map_cons, List.sum_cons, ← ih]
        simp [hF, hj]
      · rw [List.filterMap_cons_some (b := g) (by rw [hj]; rfl), List.flatMap_cons,
          List.map_cons, List.sum_cons, ← ih, moves, List.countP_append]
        simp [hF, hj, moves]
  have hsum : moves d o ((memberList γ).flatMap fun g => g.attempts.reverse) =
      ∑ j ∈ members γ, F j := by
    rw [memberList, hlist, ← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  have hsome (j : J) (hj : F j ≠ 0) :
      ∃ g, γ j = Sum.inr g ∧ moves d o g.attempts.reverse ≠ 0 := by
    rcases hg : γ j with u | g
    · exact absurd (by simp [hF, hg]) hj
    · exact ⟨g, rfl, by simpa [hF, hg] using hj⟩
  rw [hsum] at h ⊢
  obtain ⟨j, hjm, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨g, hg, hgm⟩ := hsome j hj
  have hgH := (hγ.1 j g hg).1
  obtain ⟨j₁, hj₁, ho₁, -⟩ := failing_of_moves d hp hgH.1 hgm
  have hj₁g : j₁ ∈ g.1.1 := HistoryInverseExists.failures_subset hgH hj₁
  have hothers : ∀ k ∈ members γ, k ≠ j → F k = 0 := by
    intro k _ hkj
    by_contra hk
    obtain ⟨g', hg', hgm'⟩ := hsome k hk
    have hgH' := (hγ.1 k g' hg').1
    obtain ⟨k₁, hk₁, ho₂, -⟩ := failing_of_moves d hp hgH'.1 hgm'
    have hk₁g' : k₁ ∈ g'.1.1 := HistoryInverseExists.failures_subset hgH' hk₁
    have hadj : adjacent d.rules j₁ k₁ :=
      Finset.nonempty_iff_ne_empty.mp ⟨o, Finset.mem_inter.mpr ⟨ho₁, ho₂⟩⟩
    have hk₁g : k₁ ∈ g.1.1 := by
      rw [hgH.2.2.1]
      refine Finset.mem_biUnion.mpr ⟨j₁, hj₁, ?_⟩
      classical
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
    exact Finset.disjoint_left.mp (hγ.2 j k g g' hkj.symm hg hg') hk₁g hk₁g'
  refine ⟨j, g, hg, Finset.mem_biUnion.mpr ⟨j₁, hj₁g, ho₁⟩, ?_⟩
  rw [Finset.sum_eq_single_of_mem j hjm hothers]
  simpa [hF, hg] using moves_le_count d o hgH.1

/-- The differential of the reconstructed spins of a valid collection at one block. There are
`N` accepted moves on the block, and if there is one they belong to one history, which has at
least `N` failures. P2:L3538–3541. -/
theorem undo_block_bound (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (o : Site R R) {γ : d.Collection} (hγ : Collection.Valid d.cap γ) (s : State X Y n)
    (w : X ⊕ Y → Amb n) (hw : Tangent (joinState s) w) :
    ∃ N : ℕ,
      blockNorm d o (fderiv ℝ (transport (Collection.undo γ)) (amb s) w) ≤
        (C * C) ^ N * blockNorm d o w ∧
      (N = 0 → ∀ z, d.blockOf z = o →
        fderiv ℝ (transport (Collection.undo γ)) (amb s) w z = w z) ∧
      (N ≠ 0 → ∃ j g, γ j = Sum.inr g ∧ o ∈ g.sites ∧ N ≤ g.1.count) := by
  set l := (memberList γ).flatMap fun g => g.attempts.reverse with hl
  have he : Collection.undo γ = back d l := funext fun r => undo_eq_back d (memberList γ) r
  rw [he]
  obtain ⟨h1, h2⟩ := back_bound d hp hs o l s w hw
  exact ⟨moves d o l, h1, h2, moves_collection d hp o hγ⟩

end SigmaModel.GradHistoryBlock

end
