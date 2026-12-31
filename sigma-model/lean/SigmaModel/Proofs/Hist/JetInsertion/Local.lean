module

public import SigmaModel.Proofs.Hist.JetInsertion.Bounds

/-!
# HistoryJetInsertion: locality of the local weights

Local weights are nonnegative and depend only on the spins on the sites of their word. So their
jets vanish outside the closed support and at labels away from the sites (P2:L2232–2241).
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist Filter
open scoped Topology

namespace SigmaModel.HistoryJetInsertion

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}

/-! ### Signs -/

omit [DecidableEq X] [DecidableEq Y] in
theorem localWeight_nonneg (h : RuleProperties d C P c₀ cPath) (g : d.Word) (r : State X Y n) :
    0 ≤ d.localWeight g r := by
  rw [localWeight_eq]
  refine mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => ?_)
    (Finset.prod_nonneg fun i _ => ?_)) (Finset.prod_nonneg fun z _ => ((h.cutoff z).2.2 _).1)
  · unfold jacFactor
    split
    · exact zero_le_one
    · exact ((h.jacobian _ _).2.2 _).1.le
  · split
    · exact zero_le_one
    · unfold densFactor
      split
      · obtain ⟨_, _, _, _, _, _, _, hpass, _⟩ := h.normalized (g.attempt i).1
        exact (hpass _).1
      · obtain ⟨_, _, _, _, _, _, _, _, hfail, _⟩ := h.normalized (g.attempt i).1
        exact hfail _

omit [DecidableEq X] [DecidableEq Y] in
theorem locW_nonneg (h : RuleProperties d C P c₀ cPath) (g : d.Word) (r : State X Y n) :
    0 ≤ locW d g r := by
  unfold locW
  split
  · exact localWeight_nonneg h g r
  · exact le_rfl

/-! ### Agreement on sites -/

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem agree_iff (A : Finset (Site R R)) (r r' : State X Y n) :
    d.Agree A r r' ↔ (∀ x, d.block x ∈ A → r.1 x = r'.1 x) ∧
      ∀ y, d.obsBlock y ∈ A → r.2 y = r'.2 y :=
  ⟨fun h => ⟨fun x hx => h (Sum.inl x) hx, fun y hy => h (Sum.inr y) hy⟩,
    fun h z => Sum.casesOn (motive := fun z => d.blockOf z ∈ A → joinState r z = joinState r' z)
      z h.1 h.2⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem agree_blockwise {T : State X Y n → State X Y n}
    (hT : Blockwise d.block d.obsBlock T) {A : Finset (Site R R)} {r r' : State X Y n}
    (h : d.Agree A r r') : d.Agree A (T r) (T r') := by
  rw [agree_iff] at h ⊢
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · exact (hT (d.block x) r r' (fun x' e => h.1 x' (e ▸ hx)) fun y' e => h.2 y' (e ▸ hx)).1 x rfl
  · exact (hT (d.obsBlock y) r r' (fun x' e => h.1 x' (e ▸ hy))
      fun y' e => h.2 y' (e ▸ hy)).2 y rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem agree_backList (hb : ∀ j, (d.rules j).BlockMaps) (l : List (Attempt d.rules))
    {A : Finset (Site R R)} {r r' : State X Y n} (h : d.Agree A r r') :
    d.Agree A (backList l r) (backList l r') := by
  induction l generalizing r r' with
  | nil => exact h
  | cons a l ih =>
    refine ih (agree_blockwise ?_ h)
    obtain ⟨j, _ | mark⟩ := a
    · exact fun o s s' h1 h2 => ⟨h1, h2⟩
    · exact (hb j mark).2

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem failures_subset {g : d.Word} (hg : g.IsHistory d.cap) : g.1.failures ⊆ g.1.1 := by
  intro j hj
  rw [hg.2.2.1]
  refine Finset.mem_biUnion.mpr ⟨j, hj, ?_⟩
  unfold neighbours
  classical
  exact Finset.mem_insert_self _ _

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem pending_subset (g : d.Word) (k : ℕ) : g.pending k ⊆ g.1.1 := by
  unfold Hist.Word.pending
  refine List.foldlRecOn (motive := fun A => A ⊆ g.1.1) _ _ (Finset.Subset.refl _)
    fun A hA a _ => ?_
  split
  · exact (Finset.erase_subset _ _).trans hA
  · exact Finset.union_subset hA Finset.inter_subset_right

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem patch_subset_sites {g : d.Word} {j : J} (hj : j ∈ g.1.1) :
    (d.rules j).patch ⊆ g.sites :=
  Finset.subset_biUnion_of_mem (fun j => (d.rules j).patch) hj

omit [DecidableEq X] [DecidableEq Y] in
/-- A history's local weight depends only on the spins on its sites. -/
theorem localWeight_congr (h : RuleProperties d C P c₀ cPath) {g : d.Word}
    (hg : g.IsHistory d.cap) {r r' : State X Y n} (hr : d.Agree g.sites r r') :
    d.localWeight g r = d.localWeight g r' := by
  have hmem : ∀ i : Fin g.1.2.1.val, (g.attempt i).1 ∈ g.1.1 := fun i =>
    pending_subset g _ (hg.1.2.1 i).1
  have hpre : ∀ k, d.Agree g.sites (d.preTest g r k) (d.preTest g r' k) := fun k =>
    agree_backList h.blockMap _ hr
  have hloc : ∀ (i : Fin g.1.2.1.val) (k : ℕ), d.Agree (d.rules (g.attempt i).1).patch
      (d.preTest g r k) (d.preTest g r' k) := fun i k z hz =>
    hpre k z (patch_subset_sites (hmem i) hz)
  have hundo : d.Agree g.sites (g.undo r) (g.undo r') := agree_backList h.blockMap _ hr
  rw [localWeight_eq, localWeight_eq]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_)
    (Finset.prod_congr rfl fun i _ => ?_)) (Finset.prod_congr rfl fun z hz => ?_)
  · unfold jacFactor
    split
    · rfl
    · exact h.jacLocal _ _ _ _ (hloc i _)
  · refine ite_congr rfl (fun _ => rfl) fun _ => ?_
    have hl := (agree_iff _ _ _).mp (hloc i i.val)
    have key := (h.locality (g.attempt i).1).2.2.2 _ _ hl.1 hl.2
    unfold densFactor
    split
    · exact key.1
    · exact key.2.1 _
  · refine h.cutoffLocal _ _ _ fun w hw => hundo w ?_
    have hz' : (d.cutoffPatch z ∩ g.moving).Nonempty := (Finset.mem_filter.mp hz).2
    obtain ⟨x, hx⟩ := hz'
    rw [Finset.mem_inter] at hx
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx.2
    exact patch_subset_sites (failures_subset hg hj)
      (h.cutoffPatch z j ⟨x, Finset.mem_inter.mpr ⟨hx.1, hxj⟩⟩ hw)

/-! ### Jets -/

omit [NeZero R] [DecidableEq Y] [DecidableEq X] in
theorem subsetJet_eq_iteratedFDeriv [DecidableEq X] [DecidableEq Y] (f : State X Y n → ℝ)
    (r : State X Y n) (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) (A : Finset (Fin m)) :
    subsetJet f r I v A = iteratedFDeriv ℝ A.card (ext f) (amb r)
      (fun i => Pi.single (I (A.orderEmbOfFin rfl i)) (v (A.orderEmbOfFin rfl i))) := rfl

/-- The directions of the labels, as one linear map. -/
@[expose] noncomputable def sliceMap (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) :
    (Fin m → ℝ) →L[ℝ] Ambient X Y n :=
  ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).smulRight
    (Pi.single (I i) (v i))

omit [Fintype X] [Fintype Y] in
theorem sliceMap_single (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) (j : Fin m) :
    sliceMap I v (Pi.single j 1) = Pi.single (I j) (v j) := by
  simp only [sliceMap, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, one_smul]
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi, zero_smul]
  · exact fun h => absurd (Finset.mem_univ j) h

/-- The affine slice through a state in the directions of the labels. -/
@[expose] noncomputable def slice (f : State X Y n → ℝ) (r : State X Y n) (I : Fin m → X ⊕ Y)
    (v : Fin m → Amb n) : (Fin m → ℝ) → ℝ :=
  fun t => ext f (amb r + sliceMap I v t)

theorem contDiffAt_slice {f : State X Y n → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (ext f) (nonzero X Y n)) (r : State X Y n)
    (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) (k : ℕ) :
    ContDiffAt ℝ k (slice f r I v) 0 := by
  have h0 : amb r + sliceMap I v 0 ∈ nonzero X Y n := by
    rw [map_zero, add_zero]
    exact amb_mem r
  have h : ContDiffAt ℝ (⊤ : ℕ∞) (ext f) (amb r + sliceMap I v 0) :=
    hf.contDiffAt (isOpen_nonzero.mem_nhds h0)
  exact (h.comp (0 : Fin m → ℝ)
    (contDiff_const.add (sliceMap I v).contDiff).contDiffAt).of_le (by exact_mod_cast le_top)

/-- Jets of the statement are mixed derivatives of the slice. -/
theorem subsetJet_eq_probMixedJet {f : State X Y n → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (ext f) (nonzero X Y n)) (r : State X Y n)
    (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) (A : Finset (Fin m)) :
    subsetJet f r I v A = probMixedJet A (slice f r I v) 0 := by
  have h0 : amb r + sliceMap I v 0 ∈ nonzero X Y n := by
    rw [map_zero, add_zero]
    exact amb_mem r
  rw [subsetJet_eq_iteratedFDeriv]
  unfold probMixedJet slice
  rw [iteratedFDeriv_affine isOpen_nonzero hf (amb r) (sliceMap I v) h0,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, add_zero]
  simp only [sliceMap_single]

/-- A function that is zero near a state has no jets there. -/
theorem subsetJet_eq_zero_of_eventually {f : State X Y n → ℝ} {r : State X Y n}
    (hf : ext f =ᶠ[𝓝 (amb r)] fun _ => 0) (I : Fin m → X ⊕ Y) (v : Fin m → Amb n)
    (A : Finset (Fin m)) : subsetJet f r I v A = 0 := by
  rw [subsetJet_eq_iteratedFDeriv, (hf.iteratedFDeriv ℝ A.card).eq_of_nhds]
  rcases A.card.eq_zero_or_pos with h0 | h0
  · have : ∀ k, k = 0 → ∀ dirs : Fin k → Ambient X Y n,
        iteratedFDeriv ℝ k (fun _ : Ambient X Y n => (0 : ℝ)) (amb r) dirs = 0 := by
      rintro k rfl dirs
      rw [iteratedFDeriv_zero_apply]
    exact this _ h0 _
  · rw [iteratedFDeriv_const_of_ne h0.ne']
    rfl

/-- A function that does not read one coordinate has no jets in that coordinate. -/
theorem subsetJet_eq_zero_of_indep {f : State X Y n → ℝ}
    (hsm : ContDiffOn ℝ (⊤ : ℕ∞) (ext f) (nonzero X Y n)) (z : X ⊕ Y)
    (hf : ∀ s s' : State X Y n, (∀ w, w ≠ z → joinState s w = joinState s' w) → f s = f s')
    (r : State X Y n) (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) {A : Finset (Fin m)}
    (hz : z ∈ A.image I) : subsetJet f r I v A = 0 := by
  classical
  obtain ⟨a, ha, haz⟩ := Finset.mem_image.mp hz
  obtain ⟨i₀, hi₀⟩ : ∃ i, A.orderEmbOfFin rfl i = a := by
    have : a ∈ Set.range (A.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact ha
    exact this
  set Q : Ambient X Y n →L[ℝ] Ambient X Y n := ContinuousLinearMap.pi fun w =>
    if w = z then 0 else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ⊕ Y => Amb n) w
    with hQ
  set c : Ambient X Y n := Pi.single z (amb r z) with hc
  have hval : ∀ (y : Ambient X Y n) (w : X ⊕ Y),
      (c + Q y) w = if w = z then amb r z else y w := by
    intro y w
    by_cases hw : w = z
    · subst hw
      simp [c, Q]
    · simp [c, Q, hw]
  have hfix : c + Q (amb r) = amb r := by
    funext w
    rw [hval]
    split
    · next hw => rw [hw]
    · rfl
  have heq : ext f =ᶠ[𝓝 (amb r)] fun y => ext f (c + Q y) := by
    refine eventuallyEq_of_mem (isOpen_nonzero.mem_nhds (amb_mem r)) fun y hy => ?_
    have hy' : c + Q y ∈ nonzero X Y n := by
      intro w
      rw [hval]
      split
      · exact amb_mem r z
      · exact hy w
    rw [ext_of_mem _ hy, ext_of_mem _ hy']
    refine hf _ _ fun w hw => ?_
    have h1 : ∀ (u : Ambient X Y n) (hu : u ∈ nonzero X Y n),
        (joinState (stateOf u hu) w : Amb n) = hat (u w) := by
      intro u hu
      unfold stateOf
      cases w <;> rfl
    refine Subtype.ext ?_
    rw [h1, h1, hval, ite_eq_right hw]
  have h0 : c + Q (amb r) ∈ nonzero X Y n := by
    rw [hfix]
    exact amb_mem r
  rw [subsetJet_eq_iteratedFDeriv, (heq.iteratedFDeriv ℝ A.card).eq_of_nhds,
    iteratedFDeriv_affine isOpen_nonzero hsm c Q h0,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine ContinuousMultilinearMap.map_coord_zero _ i₀ ?_
  funext w
  by_cases hw : w = z
  · subst hw
    simp [Q]
  · have : w ≠ I (A.orderEmbOfFin rfl i₀) := by
      rw [hi₀, haz]
      exact hw
    simp [Q, hw, this]

end SigmaModel.HistoryJetInsertion
