module

public import SigmaModel.Proofs.Cal.RestrictedLipschitz.Moves
public import SigmaModel.Proofs.Hist.JointLaw.Change

/-!
# Estimates along a word of attempts

The states, the densities and the Jacobians along a word whose patches lie in `K` are Lipschitz in
the labels of the blocks of `K`; the length of a supported word is bounded by the number of its
labels. Used for `CalRestrictedLipschitz` (P2:L4803–4807).
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist SigmaModel.HistoryJointLaw

namespace SigmaModel.CalRestrictedLipschitz

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n P : ℕ} [NeZero R] {C c₀ cPath : ℝ}
  {d : StepData X Y (Site R R) J n}

/-- The product of the attempt densities of a list, read from the output state. -/
@[expose] def densList (d : StepData X Y (Site R R) J n) :
    List (Attempt d.rules) → State X Y n → ℝ
  | [], _ => 1
  | a :: L, r => density d a (undoList d (a :: L) r) * densList d L r

omit [Fintype X] [Fintype Y] [Fintype J] [LinearOrder J] [NeZero R] [DecidableEq X]
  [DecidableEq Y] in
private theorem densList_ofFn {m : ℕ} (f : Fin m → Attempt d.rules) (r : State X Y n) :
    densList d (List.ofFn f) r =
      ∏ i : Fin m, density d (f i) (undoList d ((List.ofFn f).drop i.val) r) := by
  induction m with
  | zero => simp [densList]
  | succ m ih =>
    rw [Fin.prod_univ_succ, List.ofFn_succ]
    change density d (f 0) (undoList d (f 0 :: List.ofFn fun i => f i.succ) r) *
      densList d (List.ofFn fun i => f i.succ) r = _
    rw [ih fun i => f i.succ]
    rfl

omit [Fintype X] [Fintype Y] [Fintype J] [NeZero R] [DecidableEq X] [DecidableEq Y] in
/-- The forward density of a word, read at its output. -/
theorem forwardDensity_eq_densList (g : d.Word) (w : State X Y n) :
    d.forwardDensity ∅ w g = densList d g.attempts (runState w g.attempts) := by
  rw [forwardDensity_eq_prod]
  refine Eq.trans (Finset.prod_congr rfl fun i _ => ?_)
    (densList_ofFn g.attempt (runState w g.attempts)).symm
  rw [attemptDensity_eq, preTest_eq]
  rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
/-- A run is a triangular map of the fine and observation configurations. -/
theorem exists_triangular (L : List (Attempt d.rules)) :
    ∃ (F : Config X n ≃ Config X n) (G : Config X n → Config Y n ≃ Config Y n),
      ∀ q V, runState (q, V) L = (F q, G q V) := by
  induction L with
  | nil => exact ⟨Equiv.refl _, fun _ => Equiv.refl _, fun _ _ => rfl⟩
  | cons a L ih =>
    obtain ⟨F, G, h⟩ := ih
    obtain ⟨f, g, ha⟩ : ∃ (f : Config X n ≃ Config X n)
        (g : Config X n → Config Y n ≃ Config Y n), ∀ q V, attemptMap a (q, V) = (f q, g q V) := by
      obtain ⟨j, _ | mark⟩ := a
      · exact ⟨Equiv.refl _, fun _ => Equiv.refl _, fun _ _ => rfl⟩
      · exact ⟨(d.rules j).fineMap mark, (d.rules j).fibreMap mark, fun _ _ => rfl⟩
    refine ⟨f.trans F, fun q => (g q).trans (G (f q)), fun q V => ?_⟩
    change runState (attemptMap a (q, V)) L = _
    rw [ha, h]
    rfl

omit [Fintype J] [LinearOrder J] [NeZero R] in
theorem continuous_runState (hs : RuleSmooth d C P) (L : List (Attempt d.rules)) :
    Continuous (fun r => runState r L) := by
  induction L with
  | nil => exact continuous_id
  | cons a L ih => exact ih.comp (continuous_attemptMap hs a).1

omit [Fintype J] [LinearOrder J] [NeZero R] in
theorem continuous_undoList (hs : RuleSmooth d C P) (L : List (Attempt d.rules)) :
    Continuous (undoList d L) := by
  induction L with
  | nil => exact continuous_id
  | cons a L ih => exact (continuous_attemptMap hs a).2.comp ih

section

variable (hn : 3 ≤ n) (h : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)

include h hs in
private theorem continuous_density_jacFactor (a : Attempt d.rules) :
    Continuous (density d a) ∧ Continuous (jacFactor d a) := by
  obtain ⟨j, _ | mark⟩ := a
  · refine ⟨?_, continuous_const⟩
    have := (h.normalized j).1
    exact continuous_of_smooth (f := (d.rules j).pass)
      (show ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension ((d.rules j).pass ∘ splitState))
        (ambientChart Set.univ) from (hs.factors j (Classical.choice
          (nonempty_of_isProbabilityMeasure (d.rules j).reference))).1)
  · exact ⟨continuous_of_smooth (f := fun r => (d.rules j).fail (r, mark))
      (show ContDiffOn ℝ (⊤ : ℕ∞)
        (normalizedExtension ((fun r => (d.rules j).fail (r, mark)) ∘ splitState))
        (ambientChart Set.univ) from (hs.factors j mark).2.1),
      continuous_of_smooth (f := d.invJac j mark)
        (show ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (d.invJac j mark ∘ splitState))
          (ambientChart Set.univ) from (hs.factors j mark).2.2)⟩

include h hs in
theorem continuous_densList (L : List (Attempt d.rules)) : Continuous (densList d L) := by
  induction L with
  | nil => exact continuous_const
  | cons a L ih =>
    exact ((continuous_density_jacFactor h hs a).1.comp (continuous_undoList hs (a :: L))).mul ih

include h hs in
theorem continuous_jacList (L : List (Attempt d.rules)) : Continuous (jacList d L) := by
  induction L with
  | nil => exact continuous_const
  | cons a L ih =>
    exact ((continuous_density_jacFactor h hs a).2.comp (continuous_undoList hs L)).mul ih

omit [DecidableEq X] [DecidableEq Y] in
include h in
theorem densList_mem (L : List (Attempt d.rules)) (r : State X Y n) :
    0 ≤ densList d L r ∧ densList d L r ≤ C ^ L.length := by
  have hC : 0 ≤ C := zero_le_one.trans h.positive.1
  induction L with
  | nil => exact ⟨zero_le_one, (pow_zero C).ge⟩
  | cons a L ih =>
    have h1 := density_mem h a (undoList d (a :: L) r)
    refine ⟨mul_nonneg h1.1 ih.1, ?_⟩
    rw [List.length_cons, pow_succ']
    exact mul_le_mul h1.2 ih.2 ih.1 hC

include hn h hs in
private theorem jacFactor_mem (a : Attempt d.rules) (r : State X Y n) :
    (areaBound C n)⁻¹ ≤ jacFactor d a r ∧ jacFactor d a r ≤ C := by
  have hC : 0 ≤ C := zero_le_one.trans h.positive.1
  obtain ⟨j, _ | mark⟩ := a
  · exact ⟨inv_le_one_of_one_le₀ (one_le_areaBound hC n), h.positive.1⟩
  · exact ⟨le_invJac hn h hs j mark r, ((h.jacobian j mark).2.2 r).2⟩

include hn h hs in
theorem jacList_mem (L : List (Attempt d.rules)) (r : State X Y n) :
    (areaBound C n)⁻¹ ^ L.length ≤ jacList d L r ∧ jacList d L r ≤ C ^ L.length := by
  have hC : 0 ≤ C := zero_le_one.trans h.positive.1
  have hA : (0 : ℝ) ≤ (areaBound C n)⁻¹ :=
    inv_nonneg.mpr (zero_le_one.trans (one_le_areaBound hC n))
  induction L with
  | nil => exact ⟨(pow_zero _).le, (pow_zero C).ge⟩
  | cons a L ih =>
    have h1 := jacFactor_mem hn h hs a (undoList d L r)
    rw [List.length_cons, pow_succ', pow_succ']
    exact ⟨mul_le_mul h1.1 ih.1 (pow_nonneg hA _) (hA.trans h1.1),
      mul_le_mul h1.2 ih.2 ((pow_nonneg hA _).trans ih.1) hC⟩

variable {N δ : ℝ} {K : Finset (Site R R)} {r r' : State X Y n}

/-- The patches of the attempts lie in `K` and have at most `N` blocks. -/
@[expose] def Inside (d : StepData X Y (Site R R) J n) (K : Finset (Site R R)) (N : ℝ)
    (L : List (Attempt d.rules)) : Prop :=
  ∀ a ∈ L, (d.rules a.1).patch ⊆ K ∧ ((d.rules a.1).patch.card : ℝ) ≤ N

include hn h hs in
theorem near_undoList (hN : 0 ≤ N) (hδ : 0 ≤ δ) (L : List (Attempt d.rules))
    (hL : Inside d K N L) (hr : Near d K δ r r') :
    Near d K (growth C N ^ L.length * δ) (undoList d L r) (undoList d L r') := by
  have hg : 1 ≤ growth C N := one_le_growth (zero_le_one.trans h.positive.1) hN
  induction L with
  | nil => simpa [undoList] using hr
  | cons a L ih =>
    have h1 := ih fun b hb => hL b (List.mem_cons_of_mem a hb)
    have ha := hL a List.mem_cons_self
    have h2 := (near_attemptMap hn h hs a ha.1 ha.2
      (mul_nonneg (pow_nonneg (zero_le_one.trans hg) _) hδ) h1).2
    rw [List.length_cons, pow_succ', mul_assoc]
    exact h2

include hn h hs in
theorem near_runState (hN : 0 ≤ N) (hδ : 0 ≤ δ) (L : List (Attempt d.rules))
    (hL : Inside d K N L) (hr : Near d K δ r r') :
    Near d K (growth C N ^ L.length * δ) (runState r L) (runState r' L) := by
  have hg : 1 ≤ growth C N := one_le_growth (zero_le_one.trans h.positive.1) hN
  induction L generalizing r r' δ with
  | nil => simpa [runState] using hr
  | cons a L ih =>
    have ha := hL a List.mem_cons_self
    have h1 := (near_attemptMap hn h hs a ha.1 ha.2 hδ hr).1
    have h2 := ih (mul_nonneg (zero_le_one.trans hg) hδ)
      (fun b hb => hL b (List.mem_cons_of_mem a hb)) h1
    rw [List.length_cons, pow_succ, mul_assoc]
    exact h2

private theorem product_step {x x' y y' Cx Cy e f : ℝ} (hx : |x - x'| ≤ e) (hy : |y - y'| ≤ f)
    (hy0 : 0 ≤ y) (hyC : y ≤ Cy) (hx0 : 0 ≤ x') (hxC : x' ≤ Cx) :
    |x * y - x' * y'| ≤ e * Cy + Cx * f := by
  have h1 : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  rw [h1]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hy0]
    exact mul_le_mul hx hyC hy0 ((abs_nonneg _).trans hx)
  · rw [abs_mul, abs_of_nonneg hx0]
    exact mul_le_mul hxC hy (abs_nonneg _) (hx0.trans hxC)

private theorem step_bound {C G e : ℝ} (hC : 1 ≤ C) (hG : 1 ≤ G) (he : 0 ≤ e) (m : ℕ) :
    e * G ^ (m + 1) * C ^ m + C * (m * C ^ m * (e * G ^ m)) ≤
      (m + 1 : ℕ) * C ^ (m + 1) * (e * G ^ (m + 1)) := by
  have h1 : e * G ^ m ≤ e * G ^ (m + 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG (Nat.le_succ m)) he
  have h2 : C ^ m ≤ C ^ (m + 1) := pow_le_pow_right₀ hC (Nat.le_succ m)
  have hCm : 0 ≤ C ^ (m + 1) := pow_nonneg (zero_le_one.trans hC) _
  have heG : 0 ≤ e * G ^ (m + 1) := mul_nonneg he (pow_nonneg (zero_le_one.trans hG) _)
  have h3 : e * G ^ (m + 1) * C ^ m ≤ C ^ (m + 1) * (e * G ^ (m + 1)) := by
    rw [mul_comm (C ^ (m + 1))]
    exact mul_le_mul_of_nonneg_left h2 heG
  have h4 : C * (m * C ^ m * (e * G ^ m)) ≤ m * (C ^ (m + 1) * (e * G ^ (m + 1))) := by
    have e1 : C * (m * C ^ m * (e * G ^ m)) = m * (C ^ (m + 1) * (e * G ^ m)) := by
      rw [pow_succ']
      ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hCm) (Nat.cast_nonneg _)
  push_cast
  linarith

include hn h hs in
/-- The product of the densities is Lipschitz. -/
theorem densList_sub_le (hN : 0 ≤ N) (hδ : 0 ≤ δ) (L : List (Attempt d.rules))
    (hL : Inside d K N L) (hr : Near d K δ r r') :
    |densList d L r - densList d L r'| ≤
      L.length * C ^ L.length * (rate C d.b N P * δ * growth C N ^ L.length) := by
  have hC : 0 ≤ C := zero_le_one.trans h.positive.1
  have hg : 1 ≤ growth C N := one_le_growth hC hN
  have hrate : 0 ≤ rate C d.b N P * δ := by
    refine mul_nonneg ?_ hδ
    have : 0 ≤ d.b := zero_le_one.trans h.positive.2.1
    unfold rate
    positivity
  induction L with
  | nil => simp [densList]
  | cons a L ih =>
    have hL' : Inside d K N L := fun b hb => hL b (List.mem_cons_of_mem a hb)
    have ha := hL a List.mem_cons_self
    have h1 := near_undoList hn h hs hN hδ (a :: L) hL hr
    have h2 : |density d a (undoList d (a :: L) r) - density d a (undoList d (a :: L) r')| ≤
        rate C d.b N P * δ * growth C N ^ (L.length + 1) := by
      have hu : Near d K (growth C N ^ (L.length + 1) * δ)
          (undoList d (a :: L) r) (undoList d (a :: L) r') := h1
      refine (density_sub_le hn h hs a ha.1 ha.2
        (mul_nonneg (pow_nonneg (zero_le_one.trans hg) _) hδ) hu).trans_eq ?_
      ring
    have h3 := product_step h2 (ih hL') (densList_mem h L r).1 (densList_mem h L r).2
      (density_mem h a (undoList d (a :: L) r')).1 (density_mem h a (undoList d (a :: L) r')).2
    exact h3.trans (step_bound h.positive.1 hg hrate L.length)

include hn h hs in
/-- The product of the inverse Jacobians is Lipschitz. -/
theorem jacList_sub_le (hN : 0 ≤ N) (hδ : 0 ≤ δ) (L : List (Attempt d.rules))
    (hL : Inside d K N L) (hr : Near d K δ r r') :
    |jacList d L r - jacList d L r'| ≤
      L.length * C ^ L.length * (rate C d.b N P * δ * growth C N ^ L.length) := by
  have hC : 0 ≤ C := zero_le_one.trans h.positive.1
  have hg : 1 ≤ growth C N := one_le_growth hC hN
  have hrate : 0 ≤ rate C d.b N P * δ := by
    refine mul_nonneg ?_ hδ
    have : 0 ≤ d.b := zero_le_one.trans h.positive.2.1
    unfold rate
    positivity
  have hA : (0 : ℝ) ≤ (areaBound C n)⁻¹ :=
    inv_nonneg.mpr (zero_le_one.trans (one_le_areaBound hC n))
  induction L with
  | nil => simp [jacList]
  | cons a L ih =>
    have hL' : Inside d K N L := fun b hb => hL b (List.mem_cons_of_mem a hb)
    have ha := hL a List.mem_cons_self
    have h1 := near_undoList hn h hs hN hδ L hL' hr
    have h2 : |jacFactor d a (undoList d L r) - jacFactor d a (undoList d L r')| ≤
        rate C d.b N P * δ * growth C N ^ (L.length + 1) := by
      refine (jacFactor_sub_le hn h hs a ha.1 ha.2
        (mul_nonneg (pow_nonneg (zero_le_one.trans hg) _) hδ) h1).trans ?_
      have h4 : rate C d.b N P * (growth C N ^ L.length * δ) =
          rate C d.b N P * δ * growth C N ^ L.length := by ring
      rw [h4]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hg (Nat.le_succ _)) hrate
    have h5 := jacList_mem hn h hs L r
    have h6 := jacFactor_mem hn h hs a (undoList d L r')
    have h3 := product_step h2 (ih hL') ((pow_nonneg hA _).trans h5.1) h5.2 (hA.trans h6.1) h6.2
    exact h3.trans (step_bound h.positive.1 hg hrate L.length)

end

/-! ### The length of a supported word -/

omit [DecidableEq X] [DecidableEq Y] in
/-- A word whose densities do not vanish is supported. -/
theorem supportedWord_of_densList_pos (h : RuleProperties d C P c₀ cPath)
    (L : List (Attempt d.rules)) (w : State X Y n)
    (hpos : 0 < densList d L (runState w L)) : SupportedWord w L := by
  induction L generalizing w with
  | nil => exact fun k => k.elim0
  | cons a L ih =>
    have he : undoList d (a :: L) (runState w (a :: L)) = w := undoList_runState d (a :: L) w
    have hsplit : densList d (a :: L) (runState w (a :: L)) =
        density d a w * densList d L (runState (attemptMap a w) L) := by
      change density d a (undoList d (a :: L) (runState w (a :: L))) * _ = _
      rw [he]
      rfl
    rw [hsplit] at hpos
    have h1 := (densList_mem h L (runState (attemptMap a w) L)).1
    have h2 : 0 < densList d L (runState (attemptMap a w) L) :=
      h1.lt_of_ne fun hz => by
        rw [← hz, mul_zero] at hpos
        exact lt_irrefl _ hpos
    have h3 : 0 < density d a w := pos_of_mul_pos_left hpos h1
    have h4 := ih (attemptMap a w) h2
    intro k
    obtain ⟨k, hk⟩ := k
    cases k with
    | zero =>
      change Supported a w
      obtain ⟨j, _ | mark⟩ := a
      · trivial
      · exact subset_closure h3
    | succ k => exact h4 ⟨k, Nat.lt_of_succ_lt_succ hk⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The successful attempts of a valid word are at most the labels and the labels brought back by
the failures. -/
private theorem length_le_fails (g : d.Word) (hg : g.Valid) :
    g.attempts.length ≤ g.1.1.card +
      (g.1.1.card + 1) * (g.attempts.filter fun a => a.2.isSome).length := by
  have hsub : ∀ k, g.pending k ⊆ g.1.1 := by
    intro k
    unfold Hist.Word.pending
    refine List.foldlRecOn (motive := fun A => A ⊆ g.1.1) _ _ subset_rfl fun A hA a _ => ?_
    split
    · exact (Finset.erase_subset _ _).trans hA
    · exact Finset.union_subset hA Finset.inter_subset_right
  have hlen : g.attempts.length = g.1.2.1.val := List.length_ofFn
  have hind : ∀ k ≤ g.attempts.length, k + (g.pending k).card ≤ g.1.1.card +
      (g.1.1.card + 1) * ((g.attempts.take k).filter fun a => a.2.isSome).length := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.zero_add]
      exact le_add_right (Finset.card_le_card (hsub 0))
    | succ k ih =>
      intro hk
      have hk' : k < g.attempts.length := hk
      have hkm : k < g.1.2.1.val := hlen ▸ hk'
      have h1 := ih hk'.le
      have htake : g.attempts.take (k + 1) = g.attempts.take k ++ [g.attempt ⟨k, hkm⟩] := by
        rw [List.take_succ_eq_append_getElem hk']
        congr
        exact List.getElem_ofFn _
      have hmem : (g.attempt ⟨k, hkm⟩).1 ∈ g.pending k := (hg.2.1 ⟨k, hkm⟩).1
      have hcard := Finset.card_le_card (hsub (k + 1))
      rw [htake, List.filter_append, List.length_append]
      rcases hm : (g.attempt ⟨k, hkm⟩).2 with _ | mark
      · have hpend : g.pending (k + 1) = (g.pending k).erase (g.attempt ⟨k, hkm⟩).1 := by
          unfold Hist.Word.pending
          rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, hm]
        have h2 := Finset.card_erase_add_one hmem
        rw [← hpend] at h2
        have h3 : ([g.attempt ⟨k, hkm⟩].filter fun a => a.2.isSome).length = 0 := by
          simp [hm]
        simp only [h3, Nat.add_zero]
        omega
      · have h3 : ([g.attempt ⟨k, hkm⟩].filter fun a => a.2.isSome).length = 1 := by
          simp [hm]
        rw [h3, Nat.mul_add, Nat.mul_one]
        have h4 : 0 < (g.pending k).card := Finset.card_pos.mpr ⟨_, hmem⟩
        omega
  have h := hind g.attempts.length le_rfl
  rw [List.take_length] at h
  omega

omit [Fintype X] [Fintype Y] [Fintype J] [LinearOrder J] [NeZero R] [DecidableEq X]
  [DecidableEq Y] in
private theorem fails_le_sum (Mv : Finset (Site R R)) (L : List (Attempt d.rules))
    (hL : ∀ a ∈ L, (d.rules a.1).moving.Nonempty ∧ (d.rules a.1).moving ⊆ Mv) :
    (L.filter fun a => a.2.isSome).length ≤
      ∑ x ∈ Mv, (L.filter fun a => a.2.isSome && x ∈ (d.rules a.1).moving).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have h1 := ih fun b hb => hL b (List.mem_cons_of_mem a hb)
    obtain ⟨hne, hsub⟩ := hL a List.mem_cons_self
    by_cases ha : a.2.isSome = true
    · obtain ⟨x, hx⟩ := hne
      have h2 : (1 : ℕ) ≤ ∑ y ∈ Mv, if y ∈ (d.rules a.1).moving then 1 else 0 := by
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (hsub hx))
        rw [ite_eq_left hx]
      have h3 : ∀ y, ((a :: L).filter fun b => b.2.isSome && y ∈ (d.rules b.1).moving).length =
          (L.filter fun b => b.2.isSome && y ∈ (d.rules b.1).moving).length +
            if y ∈ (d.rules a.1).moving then 1 else 0 := by
        intro y
        by_cases hy : y ∈ (d.rules a.1).moving
        · rw [List.filter_cons_of_pos
            (p := fun b : Attempt d.rules => b.2.isSome && y ∈ (d.rules b.1).moving) (a := a)
            (by simp [ha, hy]), List.length_cons, ite_eq_left hy]
        · rw [List.filter_cons_of_neg
            (p := fun b : Attempt d.rules => b.2.isSome && y ∈ (d.rules b.1).moving) (a := a)
            (by simp [hy]), ite_eq_right hy, Nat.add_zero]
      rw [List.filter_cons_of_pos (p := fun b : Attempt d.rules => b.2.isSome) (a := a) ha,
        List.length_cons]
      simp only [h3, Finset.sum_add_distrib]
      exact add_le_add h1 h2
    · rw [List.filter_cons_of_neg (p := fun b : Attempt d.rules => b.2.isSome) (a := a) ha]
      refine h1.trans (Finset.sum_le_sum fun y _ => ?_)
      rw [List.filter_cons_of_neg
        (p := fun b : Attempt d.rules => b.2.isSome && y ∈ (d.rules b.1).moving) (a := a)
        (by simp [ha])]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem label_mem_of_valid (g : d.Word) (hg : g.Valid) :
    ∀ a ∈ g.attempts, a.1 ∈ g.1.1 := by
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  have hsub : g.pending i.val ⊆ g.1.1 := by
    unfold Hist.Word.pending
    refine List.foldlRecOn (motive := fun A => A ⊆ g.1.1) _ _ subset_rfl fun A hA a _ => ?_
    split
    · exact (Finset.erase_subset _ _).trans hA
    · exact Finset.union_subset hA Finset.inter_subset_right
  exact hsub (hg.2.1 i).1

omit [DecidableEq X] [DecidableEq Y] in
/-- A valid word supported at a state of the input support is short. -/
theorem length_le (h : RuleProperties d C P c₀ cPath) (g : d.Word) (hg : g.Valid)
    {w : State X Y n} (hw : w ∈ d.inputSupport) (hsup : SupportedWord w g.attempts) :
    (g.attempts.length : ℝ) ≤
      g.1.1.card + (g.1.1.card + 1) * (C * C * g.1.1.card) := by
  have hC : 0 ≤ C := zero_le_one.trans h.positive.1
  set Mv := g.1.1.biUnion fun j => (d.rules j).moving with hMv
  have hMvc : (Mv.card : ℝ) ≤ C * g.1.1.card := by
    have h1 : Mv.card ≤ ∑ j ∈ g.1.1, (d.rules j).moving.card := Finset.card_biUnion_le
    refine (Nat.cast_le.mpr h1).trans ?_
    rw [Nat.cast_sum, mul_comm, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun j _ => (h.moving j).2
  have hf : ((g.attempts.filter fun a => a.2.isSome).length : ℝ) ≤ C * C * g.1.1.card := by
    have h1 := fails_le_sum Mv g.attempts fun a ha =>
      ⟨(h.moving a.1).1, Finset.subset_biUnion_of_mem (fun j => (d.rules j).moving)
        (label_mem_of_valid g hg a ha)⟩
    refine (Nat.cast_le.mpr h1).trans ?_
    rw [Nat.cast_sum]
    refine (Finset.sum_le_card_nsmul _ _ C fun x _ => (h.runCount w hw _ hsup).2 x).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hMvc hC).trans_eq (by ring)
  have h2 := length_le_fails g hg
  have h3 := (Nat.cast_le (α := ℝ)).mpr h2
  push_cast at h3
  refine h3.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hf (by positivity)))

end SigmaModel.CalRestrictedLipschitz
