module

public import SigmaModel.Proofs.Drift.MapRegularity.SingleDiagrams

/-!
# Joined-vertex shape expansion for `DriftMapRegularity`

L2262–2269, L2300 and L2343. Subtraction of the product of means removes
the disconnected pairings. A surviving covariance joins the two roots.
-/

@[expose] public section

open Classical Finset

namespace SigmaModel.DriftMapRegularity

open Bg Bg.WickPairings

noncomputable section

variable {J : Type} {d : ℕ}

def BlockVertex.leftSlots (A B : BlockVertex J d) : Fin A.arity ↪ Fin (A.arity + B.arity) :=
  Fin.castAddEmb B.arity

def BlockVertex.rightSlots (A B : BlockVertex J d) : Fin B.arity ↪ Fin (A.arity + B.arity) :=
  Fin.natAddEmb A.arity

private theorem layout_left_slots (A B : BlockVertex J d) (i : Fin A.arity) :
    finSumFinEquiv.symm (A.leftSlots B i) = Sum.inl i :=
  finSumFinEquiv.symm_apply_eq.mpr (finSumFinEquiv_apply_left i).symm

private theorem layout_right_slots (A B : BlockVertex J d) (i : Fin B.arity) :
    finSumFinEquiv.symm (A.rightSlots B i) = Sum.inr i :=
  finSumFinEquiv.symm_apply_eq.mpr (finSumFinEquiv_apply_right i).symm

def joinedAllowed {S : Type} [DecidableEq S] (U V : Finset S) :
    Finpartition (U ∪ V) → Prop :=
  fun π => ¬ ∀ b ∈ π.parts, b ⊆ U ∨ b ⊆ V

abbrev JoinedChoices (A B : BlockVertex J d) (m : ℕ) :=
  (U : (A.noiseMask.map (A.leftSlots B)).powerset) ×
    (V : (B.noiseMask.map (A.rightSlots B)).powerset) ×
    FixedWickChoices (m := m)
      (((univ.map (A.leftSlots B)) \ U.val) ∪ ((univ.map (A.rightSlots B)) \ V.val))
      (U.val ∪ V.val) (joinedAllowed U.val V.val)

def positionGroup (A B : BlockVertex J d) : Fin A.sites ⊕ Fin B.sites → Fin 2 :=
  Sum.elim (fun _ => 0) (fun _ => 1)

def positionRoots (A B : BlockVertex J d) (a : Fin A.sites) (b : Fin B.sites) :
    Fin 2 → Fin A.sites ⊕ Fin B.sites :=
  fun i => if i = 0 then .inl a else .inr b

private theorem pair_mem_endpoints {S : Type} [LinearOrder S] {p : Finset S}
    (hc : p.card = 2) (hn : p.Nonempty) :
    ∀ i ∈ p, i = p.min' hn ∨ i = p.max' hn := by
  have hlt := p.min'_lt_max'_of_card (by omega : 1 < p.card)
  have hsub : {p.min' hn, p.max' hn} ⊆ p :=
    insert_subset_iff.mpr ⟨min'_mem _ _, singleton_subset_iff.mpr (max'_mem _ _)⟩
  have he := eq_of_subset_of_card_le hsub (by rw [hc, card_pair hlt.ne])
  intro i hi
  have hm : i ∈ ({p.min' hn, p.max' hn} : Finset S) := he.symm ▸ hi
  exact (mem_insert.mp hm).imp id mem_singleton.mp

theorem joined_layout_fine (A B : BlockVertex J d) {m : ℕ} (s : JoinedChoices A B m)
    (i : Fin (A.arity + B.arity)) (hi : i ∈ s.1.val ∪ s.2.1.val) :
    ((A.joinLayout B).offset i).isLeft := by
  rcases mem_union.mp hi with hi | hi
  · obtain ⟨j, hj, rfl⟩ := mem_map.mp (mem_powerset.mp s.1.property hi)
    simpa only [BlockVertex.joinLayout, Function.comp_apply, layout_left_slots, Sum.elim_inl]
      using (mem_filter.mp hj).2
  · obtain ⟨j, hj, rfl⟩ := mem_map.mp (mem_powerset.mp s.2.1.property hi)
    simpa only [BlockVertex.joinLayout, Function.comp_apply, layout_right_slots, Sum.elim_inr]
      using (mem_filter.mp hj).2

theorem joined_layout_cross (A B : BlockVertex J d) {m : ℕ} (s : JoinedChoices A B m) :
    ∃ p : s.2.2.Pairs,
      positionGroup A B ((A.joinLayout B).position (s.2.2.endpoints p).1) ≠
        positionGroup A B ((A.joinLayout B).position (s.2.2.endpoints p).2) := by
  let U := s.1.val
  let V := s.2.1.val
  let f : Fin (A.arity + B.arity) → Fin 2 :=
    positionGroup A B ∘ (A.joinLayout B).position
  have hU : ∀ i ∈ U, f i = 0 := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_map.mp (mem_powerset.mp s.1.property hi)
    simp [f, positionGroup, BlockVertex.joinLayout, layout_left_slots]
  have hV : ∀ i ∈ V, f i = 1 := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_map.mp (mem_powerset.mp s.2.1.property hi)
    simp [f, positionGroup, BlockVertex.joinLayout, layout_right_slots]
  have h := ((@Finset.mem_filter _ (fun p => IsPairing p ∧ joinedAllowed U V p)
    (Classical.decPred _) univ s.2.2.2.1.val).mp s.2.2.2.1.property).2.2
  change ¬ ∀ p ∈ s.2.2.2.1.val.parts, p ⊆ U ∨ p ⊆ V at h
  by_contra! hn
  apply h
  intro p hp
  let q : s.2.2.Pairs := ⟨p, hp⟩
  have hne : p.Nonempty := card_pos.mp (by rw [s.2.2.pair_card q]; decide)
  have he : f (p.min' hne) = f (p.max' hne) := hn q
  have hconst (i : Fin (A.arity + B.arity)) (hi : i ∈ p) : f i = f (p.min' hne) :=
    (pair_mem_endpoints (s.2.2.pair_card q) hne i hi).elim (fun hi => congrArg f hi)
      (fun hi => (congrArg f hi).trans he.symm)
  have hsub : p ⊆ U ∪ V := s.2.2.2.1.val.le hp
  rcases mem_union.mp (hsub (min'_mem _ hne)) with hu | hv
  · refine Or.inl fun i hi => (mem_union.mp (hsub hi)).resolve_right fun hv => ?_
    have he := hconst i hi
    rw [hU _ hu, hV _ hv] at he
    exact (by decide : (0 : Fin 2) ≠ 1) he.symm
  · refine Or.inr fun i hi => (mem_union.mp (hsub hi)).resolve_left fun hu => ?_
    have he := hconst i hi
    rw [hU _ hu, hV _ hv] at he
    exact (by decide : (0 : Fin 2) ≠ 1) he

theorem joined_layout_connected (A B : BlockVertex J d) {m : ℕ} (s : JoinedChoices A B m)
    (a : Fin A.sites) (b : Fin B.sites) :
    let W := A.joinLayout B
    let S := s.2.2
    DiagramConnected (wickGraphSrc (positionRoots A B a b) (positionGroup A B)
      (W.position ∘ S.legSlot) (fun p => W.position (S.endpoints p).1))
      (wickGraphDst (fun p => W.position (S.endpoints p).2)) := by
  obtain ⟨p, hp⟩ := joined_layout_cross A B s
  exact wick_graph_joined _ _ _ _ _ p hp

def joinedShape (A B : BlockVertex J d) {m : ℕ} (s : JoinedChoices A B m)
    (a : Fin A.sites) (b : Fin B.sites) : DiagramShape m :=
  s.2.2.graph (A := A.joinLayout B) (.inl a) (positionRoots A B a b)
    (positionGroup A B) (joined_layout_connected A B s a b)

def joinedKernels {X Y : Type} [DecidableEq Y] (A B : BlockVertex J d) {m : ℕ}
    (s : JoinedChoices A B m) (a : Fin A.sites) (b : Fin B.sites) (dist : Y → Y → ℝ)
    (r : ℝ) (site : Y × J → X) (coeff : ℝ → (Fin A.sites ⊕ Fin B.sites → Y) → ℝ)
    (P : ℝ → Matrix X Y ℝ) (C : ℝ → Matrix X X ℝ) (w : Fin m → Amb d) :
    Fin (joinedShape A B s a b).edges → ℝ →
      (Fin (joinedShape A B s a b).internal ⊕ Fin m → Y) → ℝ :=
  s.2.2.kernels (A.joinLayout B) (positionRoots A B a b) (positionGroup A B) dist r site
    coeff P C w

theorem joined_diagrams_eq {X Y : Type} [Fintype Y] [DecidableEq Y] [Fintype X]
    [DecidableEq X] {m : ℕ} (A B : BlockVertex J d) (a : Fin A.sites) (b : Fin B.sites)
    (dist : Y → Y → ℝ) (r : ℝ) (site : Y × J → X) (base : X)
    (coeff : ℝ → (Fin A.sites ⊕ Fin B.sites → Y) → ℝ)
    (P : ℝ → Matrix X Y ℝ) (C : ℝ → Matrix X X ℝ)
    (I : Fin m → Y) (w : Fin m → Amb d) (u : ℝ) :
    (∑ x : Fin A.sites → Y, ∑ y : Fin B.sites → Y, coeff u (Sum.elim x y) *
      (A.wickVertex site x (P u) base).covarianceJet (tangentCovariance d (C u))
        (B.wickVertex site y (P u) base) (fun i => Pi.single (I i) (w i))) =
      ∑ s : JoinedChoices A B m, (joinedShape A B s a b).sumValue I
        (joinedKernels A B s a b dist r site coeff P C w) u := by
  classical
  let e := Equiv.sumArrowEquivProdArrow (Fin A.sites) (Fin B.sites) Y
  have he (f : (Fin A.sites ⊕ Fin B.sites → Y) → ℝ) :
      ∑ x : Fin A.sites → Y, ∑ y : Fin B.sites → Y, f (Sum.elim x y) = ∑ z, f z := by
    exact (Fintype.sum_prod_type (f ∘ e.symm)).symm.trans (e.symm.sum_comp f)
  have hz (s : JoinedChoices A B m) :
      (joinedShape A B s a b).sumValue I (joinedKernels A B s a b dist r site coeff P C w) u =
        ∑ x : Fin A.sites → Y, ∑ y : Fin B.sites → Y,
          coeff u (Sum.elim x y) *
            (∏ i, (A.wickVertex site x (P u) base).joinMean (B.wickVertex site y (P u) base)
              (s.2.2.legSlot i) (Pi.single (I i) (w i))) *
            ∏ p : s.2.2.Pairs, tangentCovariance d (C u)
              ((A.wickVertex site x (P u) base).joinIndex (B.wickVertex site y (P u) base)
                (s.2.2.endpoints p).1)
              ((A.wickVertex site x (P u) base).joinIndex (B.wickVertex site y (P u) base)
                (s.2.2.endpoints p).2) := by
    unfold joinedShape joinedKernels
    rw [fixed_shape_value s.2.2 (A.joinLayout B) (joined_layout_fine A B s) _ _ _ _ _ _ _ base]
    rw [← he]
    simp_rw [join_layout_index A B site _ _ (P u) base, join_layout_mean A B site _ _ (P u) base]
  simp_rw [hz]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [Fintype.sum_sigma]
  simp_rw [Fintype.sum_sigma, mul_assoc (coeff u (Sum.elim x y)), ← mul_sum]
  congr 1
  let J₀ : Finset (Fin (A.arity+B.arity)) := univ.map (A.leftSlots B)
  let J₁ : Finset (Fin (A.arity+B.arity)) := univ.map (A.rightSlots B)
  let f (i : Fin (A.arity+B.arity)) := (A.wickVertex site x (P u) base).joinIndex
    (B.wickVertex site y (P u) base) i
  let l (i : Fin (A.arity+B.arity)) := (A.wickVertex site x (P u) base).joinMean
    (B.wickVertex site y (P u) base) i
  let F (U V : Finset (Fin (A.arity+B.arity))) :=
    joiningWeight (tangentCovariance d (C u)) f U V *
      slotJet ((J₀ \ U) ∪ (J₁ \ V)) l (fun i => Pi.single (I i) (w i))
  change (∑ U ∈ ((A.wickVertex site x (P u) base).noise.map (A.leftSlots B)).powerset,
    ∑ V ∈ ((B.wickVertex site y (P u) base).noise.map (A.rightSlots B)).powerset,
      F U V) = _
  rw [show (A.wickVertex site x (P u) base).noise = A.noiseMask from
    A.wickVertex_noise site x (P u) base,
    show (B.wickVertex site y (P u) base).noise = B.noiseMask from
    B.wickVertex_noise site y (P u) base]
  rw [← sum_coe_sort (s := (A.noiseMask.map (A.leftSlots B)).powerset)]
  simp_rw [← sum_coe_sort (s := (B.noiseMask.map (A.rightSlots B)).powerset)]
  apply sum_congr rfl
  intro U _
  apply sum_congr rfl
  intro V _
  dsimp only [F]
  have ht := fixed_wick_shapes_sum (m := m) ((J₀ \ U.val) ∪ (J₁ \ V.val))
    (U.val ∪ V.val) (joinedAllowed U.val V.val) (tangentCovariance d (C u)) f l
      (fun i => Pi.single (I i) (w i))
  refine Eq.trans ?_ ht
  congr 1
  unfold joiningWeight PairingChoices joinedAllowed
  rw [filter_filter]
  congr 1
  ext π
  simp

end

end SigmaModel.DriftMapRegularity


