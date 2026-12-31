module

public import SigmaModel.Proofs.Cal.RestrictedLipschitz.SphereLipschitz
public import SigmaModel.Proofs.Cal.RestrictedLipschitz.AreaBound
public import SigmaModel.Proofs.Hist.JointLaw.Factor
public import SigmaModel.Proofs.Hist.Areas.RuleAreas
public import SigmaModel.Statements.Cal.ForwardSteps

/-!
# Lipschitz estimates for one move of a history step

The maps, pass and failure densities and inverse area Jacobians of one attempt are Lipschitz in
the spins of the blocks of the patch, with constants which do not depend on the period. Used for
`CalRestrictedLipschitz` (P2:L4803–4807).
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ContDiff ENNReal

namespace SigmaModel.CalRestrictedLipschitz

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n P : ℕ} [NeZero R] {C c₀ cPath : ℝ}
  {d : StepData X Y (Site R R) J n}

/-! ### Smooth functions of a state -/

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem split_join (r : State X Y n) : splitState (joinState r) = r := rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem join_split (p : Config (X ⊕ Y) n) : joinState (splitState p) = p := by
  funext z
  cases z <;> rfl

omit [DecidableEq X] [DecidableEq Y] in
/-- A function of a state with a smooth normalized extension is continuous. -/
theorem continuous_of_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : State X Y n → E} {m : WithTop ℕ∞}
    (hf : ContDiffOn ℝ m (normalizedExtension (f ∘ splitState)) (ambientChart Set.univ)) :
    Continuous f := by
  have hj : Continuous (fun r : State X Y n => Bg.ambientConfig (joinState r)) := by
    refine continuous_pi fun z => ?_
    cases z with
    | inl x => exact continuous_subtype_val.comp ((continuous_apply x).comp continuous_fst)
    | inr y => exact continuous_subtype_val.comp ((continuous_apply y).comp continuous_snd)
  have h := hf.continuousOn.comp_continuous hj fun r => ambient_mem_chart _
  refine h.congr fun r => ?_
  exact ext_ambient (f ∘ splitState) (joinState r)

/-- A Lipschitz bound for a smooth function of a state which reads the coordinates of `K`. -/
theorem state_lipschitz (hn : 3 ≤ n) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : State X Y n → E}
    (hf : ContDiffOn ℝ ∞ (normalizedExtension (f ∘ splitState)) (ambientChart Set.univ))
    (K : Finset (X ⊕ Y))
    (hloc : ∀ r r' : State X Y n, (∀ z ∈ K, joinState r z = joinState r' z) → f r = f r')
    {M : ℝ} (hM : 0 ≤ M)
    (hder : ∀ r : State X Y n, ∀ z ∈ K, ∀ h : Amb n, ‖h‖ ≤ 1 →
      ‖fderiv ℝ (normalizedExtension (f ∘ splitState)) (Bg.ambientConfig (joinState r))
        (Pi.single z h)‖ ≤ M)
    {r r' : State X Y n} {δ : ℝ}
    (hδ : ∀ z ∈ K, ‖(joinState r z : Amb n) - joinState r' z‖ ≤ δ) :
    ‖f r - f r'‖ ≤ 4 * M * K.card * δ := by
  have h := norm_sub_le_of_derivative (by omega) (f ∘ splitState) (hf.of_le (by simp)) K
    (fun p q hpq => hloc _ _ fun z hz => by rw [join_split, join_split]; exact hpq z hz) hM
    (fun p z hz v hv => by
      have := hder (splitState p) z hz v hv
      rwa [join_split] at this)
    (joinState r) (joinState r') hδ
  simpa only [Function.comp_apply, split_join] using h

private theorem fderiv_eq_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : State X Y n → E) (r : State X Y n) (z : X ⊕ Y)
    (h : Amb n) :
    fderiv ℝ (normalizedExtension (f ∘ splitState)) (Bg.ambientConfig (joinState r))
        (Pi.single z h) =
      jet (f ∘ splitState) (joinState r) (fun _ : Fin 1 => z) (fun _ => h) := by
  unfold jet
  rw [iteratedFDeriv_one_apply]
  rfl

/-! ### Coordinates of a set of blocks -/

/-- The fine and observation labels of the blocks in `K`. -/
@[expose] def coords (d : StepData X Y (Site R R) J n) (K : Finset (Site R R)) :
    Finset (X ⊕ Y) :=
  Finset.univ.filter fun z => d.blockOf z ∈ K

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] [NeZero R] in
theorem mem_coords {K : Finset (Site R R)} {z : X ⊕ Y} : z ∈ coords d K ↔ d.blockOf z ∈ K := by
  simp [coords]

/-- The two states differ by at most `δ` at every label of the blocks in `K`. -/
@[expose] def Near (d : StepData X Y (Site R R) J n) (K : Finset (Site R R)) (δ : ℝ)
    (r r' : State X Y n) : Prop :=
  ∀ z ∈ coords d K, ‖(joinState r z : Amb n) - joinState r' z‖ ≤ δ

omit [DecidableEq X] [DecidableEq Y] in
theorem card_coords_le (h : RuleProperties d C P c₀ cPath) (K : Finset (Site R R)) :
    ((coords d K).card : ℝ) ≤ C * K.card := by
  have h1 : (coords d K).card =
      ∑ x ∈ K, (Finset.univ.filter fun z => d.blockOf z = x).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := d.blockOf) (t := K)
      (fun z hz => mem_coords.mp hz)]
    refine Finset.sum_congr rfl fun x hx => congrArg Finset.card ?_
    ext z
    simp only [Finset.mem_filter, mem_coords, Finset.mem_univ, true_and]
    exact ⟨fun hz => hz.2, fun hz => ⟨hz ▸ hx, hz⟩⟩
  rw [h1, Nat.cast_sum, mul_comm, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun x _ => h.blockSize x

/-! ### One move -/

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- A map of states read on joint configurations. -/
theorem exists_joint (T : State X Y n ≃ State X Y n) :
    ∃ F : Config (X ⊕ Y) n ≃ Config (X ⊕ Y) n,
      (∀ q, F q = joinState (T (splitState q))) ∧
        ∀ q, F.symm q = joinState (T.symm (splitState q)) := by
  refine ⟨HistoryRuleAreas.stateEquiv T, fun q => ?_, fun q => ?_⟩
  · rw [HistoryRuleAreas.stateEquiv_apply]
    rfl
  · rw [HistoryRuleAreas.stateEquiv_symm_apply]
    rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
/-- The map of a mark fixes the labels outside its moving blocks, and so does its inverse. -/
theorem symm_off (h : ∀ j, (d.rules j).Local) (j : J) (mark : (d.rules j).Mark)
    (r : State X Y n) (z : X ⊕ Y) (hz : d.blockOf z ∉ (d.rules j).moving) :
    joinState (((d.rules j).map mark).symm r) z = joinState r z := by
  have hfix : ∀ s : State X Y n, joinState ((d.rules j).map mark s) z = joinState s z := by
    intro s
    cases z with
    | inl x => exact (h j).2.1 s mark x hz
    | inr y => exact (h j).2.2.1 s mark y hz
  have := hfix (((d.rules j).map mark).symm r)
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] [NeZero R] in
/-- The map of a mark and its inverse read only the labels of the patch on the patch. -/
theorem maps_local (h : ∀ j, (d.rules j).Local) (j : J) (mark : (d.rules j).Mark)
    (T : State X Y n → State X Y n)
    (hT : T = (d.rules j).map mark ∨ T = ((d.rules j).map mark).symm)
    {r r' : State X Y n}
    (hr : ∀ w ∈ coords d (d.rules j).patch, joinState r w = joinState r' w)
    (z : X ⊕ Y) (hz : z ∈ coords d (d.rules j).patch) :
    joinState (T r) z = joinState (T r') z := by
  set A : Set (X ⊕ Y) := {w | d.blockOf w ∈ (d.rules j).patch} with hA
  obtain ⟨F, hFa, hFs⟩ := exists_joint (X := X) (Y := Y) ((d.rules j).map mark)
  have hoff : ∀ (q : Config (X ⊕ Y) n) i, d.blockOf i ∉ (d.rules j).moving → F q i = q i := by
    intro q i hi
    rw [hFa]
    cases i with
    | inl x => exact (h j).2.1 (splitState q) mark x hi
    | inr y => exact (h j).2.2.1 (splitState q) mark y hi
  have hfix : ∀ q i, i ∉ A → F q i = q i := fun q i hi =>
    hoff q i fun hm => hi ((h j).1 hm)
  have hlocal : ∀ q s, (∀ i ∈ A, q i = s i) → ∀ i ∈ A, F q i = F s i := by
    intro q s hqs i hi
    by_cases hm : d.blockOf i ∈ (d.rules j).moving
    · have hp := (h j).2.2.2 (splitState q) (splitState s)
        (fun x hx => hqs (.inl x) hx) (fun y hy => hqs (.inr y) hy)
      rw [hFa, hFa]
      cases i with
      | inl x => exact hp.2.2.1 mark x hm
      | inr y => exact hp.2.2.2 mark y hm
    · rw [hoff q i hm, hoff s i hm]
      exact hqs i hi
  have hagree : ∀ i ∈ A, joinState r i = joinState r' i := fun i hi =>
    hr i (mem_coords.mpr hi)
  have hzA : z ∈ A := mem_coords.mp hz
  rcases hT with rfl | rfl
  · have := hlocal _ _ hagree z hzA
    rwa [hFa, hFa, split_join, split_join] at this
  · have := (HistoryRuleAreas.symm_preserves_patch A F hfix hlocal).2 _ _ hagree z hzA
    rwa [hFs, hFs, split_join, split_join] at this

/-- The growth factor of one move; `N` bounds the number of blocks of a patch. -/
@[expose] def growth (C N : ℝ) : ℝ := 1 + 4 * C * (C * N)

theorem one_le_growth {C N : ℝ} (hC : 0 ≤ C) (hN : 0 ≤ N) : 1 ≤ growth C N := by
  unfold growth
  have : 0 ≤ 4 * C * (C * N) := by positivity
  linarith

omit [DecidableEq X] [DecidableEq Y] in
private theorem card_patch_coords (h : RuleProperties d C P c₀ cPath) (j : J) {N : ℝ}
    (hN : ((d.rules j).patch.card : ℝ) ≤ N) :
    ((coords d (d.rules j).patch).card : ℝ) ≤ C * N :=
  (card_coords_le h _).trans
    (mul_le_mul_of_nonneg_left hN (zero_le_one.trans h.positive.1))

section

variable (hn : 3 ≤ n) (h : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P) {N δ : ℝ}
  {K : Finset (Site R R)} {r r' : State X Y n}

include hn h hs in
private theorem near_mark (j : J) (mark : (d.rules j).Mark)
    (T : State X Y n → State X Y n)
    (hT : T = (d.rules j).map mark ∨ T = ((d.rules j).map mark).symm)
    (hK : (d.rules j).patch ⊆ K) (hN : ((d.rules j).patch.card : ℝ) ≤ N)
    (hδ : 0 ≤ δ) (hr : Near d K δ r r') : Near d K (growth C N * δ) (T r) (T r') := by
  intro z hz
  have hC : 0 ≤ C := zero_le_one.trans h.positive.1
  have hN0 : 0 ≤ N := le_trans (Nat.cast_nonneg _) hN
  have hgr : 4 * C * (C * N) ≤ growth C N := by
    unfold growth
    linarith
  by_cases hm : d.blockOf z ∈ (d.rules j).moving
  · have hzp : z ∈ coords d (d.rules j).patch := mem_coords.mpr ((h.locality j).1 hm)
    have hb := state_lipschitz hn (f := fun s => (joinState (T s) z : Amb n))
      (hs.maps j mark z T hT) (coords d (d.rules j).patch)
      (fun a b hab => congrArg Subtype.val (maps_local h.locality j mark T hT hab z hzp)) hC
      (fun a w _ v hv => by
        rw [fderiv_eq_jet (fun s => (joinState (T s) z : Amb n))]
        have hmb := hs.mapBound 1 (fun _ => w) (fun _ => v) a le_rfl (by omega)
          (fun _ => hv) j mark z
        rcases hT with rfl | rfl
        · exact hmb.1
        · exact hmb.2)
      (r := r) (r' := r') (δ := δ)
      (fun w hw => hr w (mem_coords.mpr (hK (mem_coords.mp hw))))
    refine hb.trans (mul_le_mul_of_nonneg_right (le_trans ?_ hgr) hδ)
    exact mul_le_mul_of_nonneg_left (card_patch_coords h j hN) (by positivity)
  · have hfix : ∀ s, joinState (T s) z = joinState s z := by
      intro s
      rcases hT with rfl | rfl
      · cases z with
        | inl x => exact (h.locality j).2.1 s mark x hm
        | inr y => exact (h.locality j).2.2.1 s mark y hm
      · exact symm_off h.locality j mark s z hm
    rw [hfix, hfix]
    refine (hr z hz).trans (le_mul_of_one_le_left hδ (one_le_growth hC hN0))

include hn h hs in
/-- One attempt and its inverse are Lipschitz in the labels of `K`. -/
theorem near_attemptMap (a : Attempt d.rules) (hK : (d.rules a.1).patch ⊆ K)
    (hN : ((d.rules a.1).patch.card : ℝ) ≤ N) (hδ : 0 ≤ δ) (hr : Near d K δ r r') :
    Near d K (growth C N * δ) (attemptMap a r) (attemptMap a r') ∧
      Near d K (growth C N * δ) ((attemptMap a).symm r) ((attemptMap a).symm r') := by
  obtain ⟨j, _ | mark⟩ := a
  · have h1 : Near d K (growth C N * δ) r r' := fun z hz =>
      (hr z hz).trans (le_mul_of_one_le_left hδ (one_le_growth
        (zero_le_one.trans h.positive.1) (le_trans (Nat.cast_nonneg _) hN)))
    exact ⟨h1, h1⟩
  · exact ⟨near_mark hn h hs j mark _ (Or.inl rfl) hK hN hδ hr,
      near_mark hn h hs j mark _ (Or.inr rfl) hK hN hδ hr⟩

omit [Fintype J] [LinearOrder J] [NeZero R] h in
include hs in
/-- One attempt and its inverse are continuous. -/
theorem continuous_attemptMap (a : Attempt d.rules) :
    Continuous (attemptMap a) ∧ Continuous (attemptMap a).symm := by
  obtain ⟨j, _ | mark⟩ := a
  · exact ⟨continuous_id, continuous_id⟩
  have hc : ∀ T : State X Y n → State X Y n,
      (T = (d.rules j).map mark ∨ T = ((d.rules j).map mark).symm) → Continuous T := by
    intro T hT
    have h1 : ∀ z, Continuous (fun s => joinState (T s) z) := fun z =>
      (continuous_of_smooth (f := fun s => (joinState (T s) z : Amb n))
        (hs.maps j mark z T hT)).subtype_mk fun s => (joinState (T s) z).property
    exact (continuous_pi fun x => h1 (.inl x)).prodMk (continuous_pi fun y => h1 (.inr y))
  exact ⟨hc _ (Or.inl rfl), hc _ (Or.inr rfl)⟩

/-- The Lipschitz constant of the densities of one attempt. -/
@[expose] def rate (C b N : ℝ) (P : ℕ) : ℝ := 4 * (C * b ^ P) * (C * N)

include hn h hs in
/-- The density of one attempt is Lipschitz in the labels of `K`. -/
theorem density_sub_le (a : Attempt d.rules) (hK : (d.rules a.1).patch ⊆ K)
    (hN : ((d.rules a.1).patch.card : ℝ) ≤ N) (hδ : 0 ≤ δ) (hr : Near d K δ r r') :
    |HistoryJointLaw.density d a r - HistoryJointLaw.density d a r'| ≤
      rate C d.b N P * δ := by
  have hC : 0 ≤ C := zero_le_one.trans h.positive.1
  have hb : 0 ≤ C * d.b ^ P := mul_nonneg hC (pow_nonneg (zero_le_one.trans h.positive.2.1) _)
  have hN0 : 0 ≤ N := le_trans (Nat.cast_nonneg _) hN
  have hmain : ∀ f : State X Y n → ℝ,
      ContDiffOn ℝ ∞ (normalizedExtension (f ∘ splitState)) (ambientChart Set.univ) →
      (∀ s s', (∀ w ∈ coords d (d.rules a.1).patch, joinState s w = joinState s' w) →
        f s = f s') →
      (∀ (s : State X Y n) (w : X ⊕ Y) (v : Amb n), ‖v‖ ≤ 1 →
        |jointJet f s (fun _ : Fin 1 => w) (fun _ => v)| ≤ C * d.b ^ P) →
      |f r - f r'| ≤ rate C d.b N P * δ := by
    intro f hf hloc hjet
    have h1 := state_lipschitz hn (f := f) hf (coords d (d.rules a.1).patch) hloc hb
      (fun s w _ v hv => by
        rw [fderiv_eq_jet f]
        exact hjet s w v hv)
      (r := r) (r' := r') (δ := δ)
      (fun w hw => hr w (mem_coords.mpr (hK (mem_coords.mp hw))))
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hδ)
    exact mul_le_mul_of_nonneg_left (card_patch_coords h a.1 hN) (by positivity)
  have hloc : ∀ s s' : State X Y n,
      (∀ w ∈ coords d (d.rules a.1).patch, joinState s w = joinState s' w) →
      (d.rules a.1).pass s = (d.rules a.1).pass s' ∧
        ∀ mark, (d.rules a.1).fail (s, mark) = (d.rules a.1).fail (s', mark) := by
    intro s s' hss
    have hp := (h.locality a.1).2.2.2 s s'
      (fun x hx => Subtype.ext (congrArg Subtype.val (hss (.inl x) (mem_coords.mpr hx))))
      (fun y hy => Subtype.ext (congrArg Subtype.val (hss (.inr y) (mem_coords.mpr hy))))
    exact ⟨hp.1, hp.2.1⟩
  obtain ⟨j, _ | mark⟩ := a
  · refine hmain (d.rules j).pass ?_ (fun s s' hss => (hloc s s' hss).1) fun s w v hv => ?_
    · exact (hs.factors j (Classical.choice (by
        have := (h.normalized j).1
        exact nonempty_of_isProbabilityMeasure (d.rules j).reference))).1
    · exact (((hs.quantitative 1 (fun _ => w) (fun _ => v) s le_rfl (by omega)
        (fun _ => hv)).2 j (Classical.choice (by
          have := (h.normalized j).1
          exact nonempty_of_isProbabilityMeasure (d.rules j).reference))).1)
  · refine hmain (fun s => (d.rules j).fail (s, mark)) (hs.factors j mark).2.1
      (fun s s' hss => (hloc s s' hss).2 mark) fun s w v hv => ?_
    exact ((hs.quantitative 1 (fun _ => w) (fun _ => v) s le_rfl (by omega)
      (fun _ => hv)).2 j mark).2.1

include hn h hs in
/-- The inverse area Jacobian of one attempt is Lipschitz in the labels of `K`. -/
theorem jacFactor_sub_le (a : Attempt d.rules) (hK : (d.rules a.1).patch ⊆ K)
    (hN : ((d.rules a.1).patch.card : ℝ) ≤ N) (hδ : 0 ≤ δ) (hr : Near d K δ r r') :
    |HistoryJointLaw.jacFactor d a r - HistoryJointLaw.jacFactor d a r'| ≤
      rate C d.b N P * δ := by
  have hC : 0 ≤ C := zero_le_one.trans h.positive.1
  have hN0 : 0 ≤ N := le_trans (Nat.cast_nonneg _) hN
  have hbP : 1 ≤ d.b ^ P := one_le_pow₀ h.positive.2.1
  have hrate : 4 * C * (C * N) ≤ rate C d.b N P := by
    unfold rate
    have h1 : C ≤ C * d.b ^ P := le_mul_of_one_le_right hC hbP
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨j, _ | mark⟩ := a
  · change |(1 : ℝ) - 1| ≤ _
    rw [sub_self, abs_zero]
    exact mul_nonneg (le_trans (by positivity) hrate) hδ
  have h1 := state_lipschitz hn (f := d.invJac j mark)
    (show ContDiffOn ℝ ∞ (normalizedExtension (d.invJac j mark ∘ splitState))
      (ambientChart Set.univ) from (hs.factors j mark).2.2)
    (coords d (d.rules j).patch)
    (fun s s' hss => h.jacLocal j mark s s' fun z hz => hss z (mem_coords.mpr hz)) hC
    (fun s w _ v hv => by
      rw [fderiv_eq_jet (d.invJac j mark)]
      exact ((hs.quantitative 1 (fun _ => w) (fun _ => v) s le_rfl (by omega)
        (fun _ => hv)).2 j mark).2.2)
    (r := r) (r' := r') (δ := δ)
    (fun w hw => hr w (mem_coords.mpr (hK (mem_coords.mp hw))))
  refine h1.trans (mul_le_mul_of_nonneg_right (le_trans ?_ hrate) hδ)
  exact mul_le_mul_of_nonneg_left (card_patch_coords h j hN) (by positivity)

omit [DecidableEq X] [DecidableEq Y] in
include h in
theorem density_mem (a : Attempt d.rules) (r : State X Y n) :
    0 ≤ HistoryJointLaw.density d a r ∧ HistoryJointLaw.density d a r ≤ C := by
  obtain ⟨j, _ | mark⟩ := a
  · obtain ⟨-, -, -, -, -, -, -, hpass, -⟩ := h.normalized j
    exact ⟨(hpass r).1, (hpass r).2.trans h.positive.1⟩
  · obtain ⟨-, -, -, -, -, -, -, -, hfail, -⟩ := h.normalized j
    exact ⟨hfail (r, mark), h.failBound j r mark⟩

end

/-! ### The lower bound of the Jacobian -/

/-- The bound of the forward area Jacobian of one move in dimension `n`. -/
@[expose] noncomputable def areaBound (C : ℝ) (n : ℕ) : ℝ :=
  (⌊C * C⌋₊ * n).factorial * (1 + C) ^ (⌊C * C⌋₊ * n)

theorem one_le_areaBound {C : ℝ} (hC : 0 ≤ C) (n : ℕ) : 1 ≤ areaBound C n := by
  unfold areaBound
  refine one_le_mul_of_one_le_of_one_le ?_ (one_le_pow₀ (by linarith))
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)

/-- The inverse area Jacobian of a move is bounded below. -/
theorem le_invJac (hn : 3 ≤ n) (h : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (j : J) (mark : (d.rules j).Mark) (r : State X Y n) :
    (areaBound C n)⁻¹ ≤ d.invJac j mark r := by
  have hC : 0 ≤ C := zero_le_one.trans h.positive.1
  obtain ⟨F, hFa, hFs⟩ := exists_joint (X := X) (Y := Y) ((d.rules j).map mark)
  have hsm : ∀ T : State X Y n → State X Y n,
      (T = (d.rules j).map mark ∨ T = ((d.rules j).map mark).symm) → ∀ z : X ⊕ Y,
      ContDiffOn ℝ ∞ (normalizedExtension (fun q : Config (X ⊕ Y) n =>
        (joinState (T (splitState q)) z : Amb n))) (ambientChart Set.univ) :=
    fun T hT z => hs.maps j mark z T hT
  have hrad : ∀ (G : Config (X ⊕ Y) n → Config (X ⊕ Y) n),
      (∀ z, ContDiffOn ℝ ∞ (normalizedExtension (fun q => (G q z : Amb n)))
        (ambientChart Set.univ)) → ContDiffOn ℝ 1 (radialMap G) (ambientChart Set.univ) := by
    intro G hG
    refine HistoryRuleAreas.contDiffOn_radialMap_of_normalized ?_
    have he : normalizedExtension (fun q z => (G q z : Amb n)) =
        fun v z => normalizedExtension (fun q => (G q z : Amb n)) v := by
      funext v z
      unfold normalizedExtension
      split_ifs <;> rfl
    rw [he]
    exact contDiffOn_pi.mpr fun z => (hG z).of_le (by simp)
  have hFz : ∀ z, (fun q => (F q z : Amb n)) =
      fun q => (joinState ((d.rules j).map mark (splitState q)) z : Amb n) :=
    fun z => funext fun q => by rw [hFa]
  have hFsz : ∀ z, (fun q => (F.symm q z : Amb n)) =
      fun q => (joinState (((d.rules j).map mark).symm (splitState q)) z : Amb n) :=
    fun z => funext fun q => by rw [hFs]
  have hsF : ∀ z, ContDiffOn ℝ ∞ (normalizedExtension (fun q => (F q z : Amb n)))
      (ambientChart Set.univ) := fun z => by
    rw [hFz]
    exact hsm _ (Or.inl rfl) z
  have h1 : ContDiffOn ℝ 1 (radialMap F) (ambientChart Set.univ) := hrad F hsF
  have h2 : ContDiffOn ℝ 1 (radialMap F.symm) (ambientChart Set.univ) :=
    hrad F.symm fun z => by
      rw [hFsz]
      exact hsm _ (Or.inr rfl) z
  obtain ⟨hpos, -, -, -⟩ := CompactAreaChange.proof (X ⊕ Y) n hn F
    (HistoryRuleAreas.measurable_of_continuousOn_radialMap h1.continuousOn)
    (HistoryRuleAreas.measurable_of_continuousOn_radialMap h2.continuousOn) h1 h2
  set Mv := coords d (d.rules j).moving with hMv
  have hfix : ∀ q i, i ∉ Mv → F q i = q i := by
    intro q i hi
    have hi' : d.blockOf i ∉ (d.rules j).moving := fun hm => hi (mem_coords.mpr hm)
    rw [hFa]
    cases i with
    | inl x => exact (h.locality j).2.1 (splitState q) mark x hi'
    | inr y => exact (h.locality j).2.2.1 (splitState q) mark y hi'
  have hmv : Mv.card ≤ ⌊C * C⌋₊ := by
    refine Nat.le_floor ((card_coords_le h _).trans ?_)
    exact mul_le_mul_of_nonneg_left (h.moving j).2 hC
  have hfwd : ∀ q, areaJac F q ≤ areaBound C n := by
    intro q
    have hb := areaJac_le_of_moving F Mv hfix q (fun i =>
        ((hsF i).contDiffAt
          (isOpen_chart.mem_nhds (ambient_mem_chart q))).differentiableAt (by simp))
      (B := C) (fun i _ w _ v hv => by
        have hmb := (hs.mapBound 1 (fun _ => w) (fun _ => v) (splitState q) le_rfl (by omega)
          (fun _ => hv) j mark i).1
        have he := fderiv_eq_jet (fun s => (joinState ((d.rules j).map mark s) i : Amb n))
          (splitState q) w v
        rw [join_split] at he
        rw [hFz]
        refine le_of_eq_of_le (congrArg norm ?_) hmb
        unfold vectorJet
        rw [join_split]
        exact he)
    refine hb.trans ?_
    unfold areaBound
    have hle : Mv.card * n ≤ ⌊C * C⌋₊ * n := Nat.mul_le_mul_right n hmv
    refine mul_le_mul ?_ (pow_le_pow_right₀ (by linarith) hle) (pow_nonneg (by linarith) _)
      (Nat.cast_nonneg _)
    exact_mod_cast Nat.factorial_le hle
  have h3 := (hpos (F.symm (joinState r))).2
  rw [F.apply_symm_apply] at h3
  have hJ : d.invJac j mark r = areaJac F.symm (joinState r) := by
    have he : (F.symm : Config (X ⊕ Y) n → Config (X ⊕ Y) n) =
        stateMap ((d.rules j).map mark).symm := funext fun q => by
      rw [hFs]
      rfl
    rw [he]
    rfl
  rw [hJ]
  have hA : 0 < areaBound C n := zero_lt_one.trans_le (one_le_areaBound hC n)
  have hp := (hpos (F.symm (joinState r))).1
  have h4 : 0 < areaJac F.symm (joinState r) := by
    have : 0 < areaJac F.symm (joinState r) * areaJac F (F.symm (joinState r)) := by
      rw [h3]
      exact zero_lt_one
    exact pos_of_mul_pos_left this hp.le
  rw [inv_le_iff_one_le_mul₀ hA, ← h3]
  exact mul_le_mul_of_nonneg_left (hfwd _) h4.le

end SigmaModel.CalRestrictedLipschitz
