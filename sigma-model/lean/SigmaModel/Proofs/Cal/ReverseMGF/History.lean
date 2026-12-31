module

public import SigmaModel.Proofs.Hist.LocalAgreement.Coverage
public import SigmaModel.Proofs.Hist.LocalAgreement.Retained
public import SigmaModel.Statements.Cal.EntropySteps

/-!
# Window tests of one step, for `CalReverseMGF` (P2:L4756–4771)

The moves act block by block, so the output of the undone histories on a set of blocks reads the
input only on these blocks, and only the histories meeting them. Hence a window test is a local
history test, and the dependence of its mean on the input is that of the history law.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel.CalReverseMGF

noncomputable section

open Compact Hist HistoryLocalAgreement

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C c₀ cPath : ℝ} {P : ℕ}

/-- The output of the undone histories on a set of fine sites. -/
def read (d : StepData X Y (Site R R) J n) (r : State X Y n) (W : Finset X)
    (γ : d.Collection) : Config W n :=
  fun x => (Collection.undo γ r).1 x.val

/-- A window test of the histories meeting the blocks `A`. -/
def windowTest (d : StepData X Y (Site R R) J n) (r : State X Y n) (W : Finset X)
    (A : Finset (Site R R)) (f : Config W n → ℝ) (γ : d.Collection) : ℝ :=
  f (read d r W (localRestriction d A γ))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem localRestriction_idem (A : Finset (Site R R)) (γ : d.Collection) :
    localRestriction d A (localRestriction d A γ) = localRestriction d A γ := by
  funext j
  unfold localRestriction
  cases γ j with
  | inl u => rfl
  | inr g =>
    by_cases h : (g.sites ∩ A).Nonempty
    · simp [h]
    · simp [h]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem measurable_localRestriction (A : Finset (Site R R)) :
    Measurable (localRestriction d A) := by
  classical
  refine Measurable.of_eval fun j => ?_
  have hw : Measurable fun g : d.Word =>
      (if (g.sites ∩ A).Nonempty then Sum.inr g else Sum.inl () : Unit ⊕ d.Word) := by
    refine Measurable.ite ?_ measurable_inr measurable_const
    exact (measurable_shape d fun s =>
      (s.1.biUnion (fun k => (d.rules k).patch) ∩ A).Nonempty).setOf
  have h : Measurable (Sum.elim (fun u : Unit => (Sum.inl u : Unit ⊕ d.Word)) fun g : d.Word =>
      if (g.sites ∩ A).Nonempty then Sum.inr g else Sum.inl ()) :=
    Measurable.sumElim measurable_inl hw
  have heq : (fun γ : d.Collection => localRestriction d A γ j) =
      (Sum.elim (fun u : Unit => (Sum.inl u : Unit ⊕ d.Word)) fun g : d.Word =>
        if (g.sites ∩ A).Nonempty then Sum.inr g else Sum.inl ()) ∘ fun γ => γ j := by
    funext γ
    simp only [localRestriction, Function.comp]
    cases γ j <;> rfl
  rw [heq]
  exact h.comp (measurable_pi_apply j)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem memberList_eq (γ : d.Collection) :
    memberList γ = (Finset.univ : Finset J).sort.filterMap fun j => (γ j).getRight? := by
  classical
  have h : members γ = Finset.univ.filter fun j => (γ j).isRight := rfl
  have hs : ((Finset.univ : Finset J).filter fun j => (γ j).isRight).sort =
      (Finset.univ : Finset J).sort.filter fun j => (γ j).isRight := by
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort _ _)
      ((Finset.pairwise_sort _ _).filter _) ?_
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
      ((Finset.sort_nodup _ _).filter _)).mpr fun a => ?_
    simp
  rw [memberList, h, hs, List.filterMap_filter]
  congr 1
  funext j
  cases γ j <;> simp

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem memberList_localRestriction (A : Finset (Site R R)) (γ : d.Collection) :
    memberList (localRestriction d A γ) =
      (memberList γ).filter fun g => decide (g.sites ∩ A).Nonempty := by
  classical
  rw [memberList_eq, memberList_eq, List.filter_filterMap]
  congr 1
  funext j
  unfold localRestriction
  cases γ j with
  | inl u => simp
  | inr g =>
    by_cases h : (g.sites ∩ A).Nonempty
    · simp [h, Option.filter]
    · simp [h, Option.filter]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- Every history is the only member of some collection. -/
private theorem exists_single (g : d.Word) (hg : g.IsHistory d.cap) :
    ∃ γ : d.Collection, memberList γ = [g] := by
  classical
  obtain ⟨j, -⟩ := hg.2.1.1
  let γ : d.Collection := Function.update Hist.empty j (Sum.inr g)
  have hm : members γ = {j} := by
    ext k
    by_cases hk : k = j
    · subst hk
      simp [members, γ]
    · simp [members, γ, Hist.empty, hk]
  refine ⟨γ, ?_⟩
  rw [memberList, hm, Finset.sort_singleton]
  simp [γ]

omit [DecidableEq X] [DecidableEq Y] in
private theorem undo_word_agree (hd : RuleProperties d C P c₀ cPath) (g : d.Word)
    (hg : g.IsHistory d.cap) {B : Finset (Site R R)} {r r' : State X Y n} (h : d.Agree B r r') :
    d.Agree B (g.undo r) (g.undo r') := by
  obtain ⟨γ, hγ⟩ := exists_single g hg
  have := undo_agree hd γ h
  simpa only [Collection.undo, hγ, List.foldl_cons, List.foldl_nil] using this

omit [DecidableEq X] [DecidableEq Y] in
private theorem undo_word_fixed (hd : RuleProperties d C P c₀ cPath) (g : d.Word)
    (hg : g.IsHistory d.cap) {A : Finset (Site R R)} (hA : ¬ (g.sites ∩ A).Nonempty)
    (r : State X Y n) : d.Agree A r (g.undo r) := by
  obtain ⟨γ, hγ⟩ := exists_single g hg
  have h := undo_fixed hd (r := r) (B := g.sites) γ (fun w hw => by
    rw [hγ, List.mem_singleton] at hw
    subst hw
    exact ⟨hg.1, Finset.Subset.rfl⟩)
  intro z hz
  have hzg : d.blockOf z ∈ Finset.univ \ g.sites := Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ _, fun hc => hA ⟨_, Finset.mem_inter.mpr ⟨hc, hz⟩⟩⟩
  simpa only [Collection.undo, hγ, List.foldl_cons, List.foldl_nil] using h z hzg

omit [DecidableEq X] [DecidableEq Y] in
/-- Only the histories meeting `A` change the output on `A`. -/
theorem undo_localRestriction_agree (hd : RuleProperties d C P c₀ cPath)
    (A : Finset (Site R R)) (γ : d.Collection) (hγ : Collection.Valid d.cap γ)
    (r : State X Y n) :
    d.Agree A (Collection.undo (localRestriction d A γ) r) (Collection.undo γ r) := by
  classical
  have hw : ∀ g ∈ memberList γ, g.IsHistory d.cap := fun g hg => by
    obtain ⟨j, hj⟩ := (mem_memberList_iff d γ g).mp hg
    exact (hγ.1 j g hj).1
  unfold Collection.undo
  rw [memberList_localRestriction]
  have key : ∀ w : List d.Word, (∀ g ∈ w, g.IsHistory d.cap) → ∀ s s' : State X Y n,
      d.Agree A s s' →
      d.Agree A ((w.filter fun g => decide (g.sites ∩ A).Nonempty).foldl (fun z g => g.undo z) s)
        (w.foldl (fun z g => g.undo z) s') := by
    intro w
    induction w with
    | nil => intro _ s s' h; exact h
    | cons g w ih =>
      intro hg s s' h
      have hg0 := hg g List.mem_cons_self
      have hg' : ∀ g ∈ w, g.IsHistory d.cap := fun x hx => hg x (List.mem_cons_of_mem _ hx)
      by_cases hm : (g.sites ∩ A).Nonempty
      · rw [List.filter_cons_of_pos (by simpa using hm), List.foldl_cons, List.foldl_cons]
        exact ih hg' _ _ (undo_word_agree hd g hg0 h)
      · rw [List.filter_cons_of_neg (by simpa using hm), List.foldl_cons]
        refine ih hg' _ _ fun z hz => ?_
        exact (h z hz).trans (undo_word_fixed hd g hg0 hm s' z hz)
  exact key _ hw r r fun _ _ => rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
/-- Fields agreeing on the blocks of a window agree on the window. -/
theorem fine_eq_of_agree {W : Finset X} {A : Finset (Site R R)} {block : X ⊕ Y → Site R R}
    (hW : ∀ x ∈ W, block (Sum.inl x) ∈ A) {r r' : State X Y n}
    (h : ∀ z, block z ∈ A → joinState r z = joinState r' z) :
    (fun x : W => r.1 x.val) = fun x : W => r'.1 x.val := by
  funext x
  exact h (Sum.inl x.val) (hW _ x.2)

variable {W : Finset X} {A : Finset (Site R R)} {f : Config W n → ℝ} {r r' : State X Y n}

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurable_read (hm : Measurable (Function.uncurry (d.weights ∅).undo))
    (r : State X Y n) (W : Finset X) : Measurable (read d r W) := by
  have h : Measurable fun γ : d.Collection => (Collection.undo γ r).1 :=
    hm.comp (measurable_prodMk_left (x := r))
  exact Measurable.of_eval fun x : W => (measurable_pi_apply x.val).comp h

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurable_windowTest (hm : Measurable (Function.uncurry (d.weights ∅).undo))
    (hf : Measurable f) : Measurable (windowTest d r W A f) :=
  hf.comp ((measurable_read hm r W).comp (measurable_localRestriction A))

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem localTest_windowTest (hm : Measurable (Function.uncurry (d.weights ∅).undo))
    (hf : Measurable f) : localTest d A (fun γ => (windowTest d r W A f γ : ℂ)) := by
  refine ⟨Complex.measurable_ofReal.comp (measurable_windowTest hm hf), fun γ => ?_⟩
  simp only [windowTest, localRestriction_idem]

omit [DecidableEq X] [DecidableEq Y] in
theorem windowTest_ae (hd : RuleProperties d C P c₀ cPath)
    (hW : ∀ x ∈ W, d.block x ∈ A) (hv : ∀ᵐ γ ∂d.π ∅ r, Collection.Valid d.cap γ) :
    ∀ᵐ γ ∂d.π ∅ r, windowTest d r W A f γ = f (read d r W γ) := by
  filter_upwards [hv] with γ hγ
  unfold windowTest
  congr 1
  refine fine_eq_of_agree (block := d.blockOf) hW
    (undo_localRestriction_agree hd A γ hγ r)

omit [DecidableEq X] [DecidableEq Y] in
theorem windowTest_congr (hd : RuleProperties d C P c₀ cPath) (hW : ∀ x ∈ W, d.block x ∈ A)
    (h : d.Agree A r r') : windowTest d r W A f = windowTest d r' W A f := by
  funext γ
  unfold windowTest
  congr 1
  exact fine_eq_of_agree (block := d.blockOf) hW (undo_agree hd _ h)

/-- The mean of a window test under the history law at the input `r`. -/
def windowMean (d : StepData X Y (Site R R) J n) (W : Finset X) (f : Config W n → ℝ)
    (r : State X Y n) : ℝ :=
  ∫ γ, f (read d r W γ) ∂d.π ∅ r

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem abs_windowMean_le [IsProbabilityMeasure (d.π ∅ r)] (hf : ∀ x, |f x| ≤ 1) :
    |windowMean d W f r| ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := d.π ∅ r)
    (f := fun γ => f (read d r W γ)) (C := 1)
    (ae_of_all _ fun γ => by rw [Real.norm_eq_abs]; exact hf _)
  simpa [windowMean] using h

omit [DecidableEq X] [DecidableEq Y] in
/-- The mean of a window test depends on the input away from the window only through the decay
of the history law. -/
theorem abs_windowMean_sub_le (hd : RuleProperties d C P c₀ cPath)
    (hW : ∀ x ∈ W, d.block x ∈ A) (l : ℕ)
    (h : d.Agree (Compact.neighbourhood A l) r r') {ε : ℝ}
    (hv : ∀ᵐ γ ∂d.π ∅ r, Collection.Valid d.cap γ)
    (hv' : ∀ᵐ γ ∂d.π ∅ r', Collection.Valid d.cap γ)
    (hloc : ∀ F : d.Collection → ℂ, localTest d A F → (∀ γ, ‖F γ‖ ≤ 1) →
      ‖(∫ γ, F γ ∂d.π ∅ r) - ∫ γ, F γ ∂d.π ∅ r'‖ ≤ ε)
    (hm : Measurable (Function.uncurry (d.weights ∅).undo)) (hf : Measurable f)
    (hf1 : ∀ x, |f x| ≤ 1) :
    |windowMean d W f r - windowMean d W f r'| ≤ ε := by
  have hA : d.Agree A r r' := fun z hz => h z (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, _, hz, by simp [siteDist]⟩)
  have h1 : windowMean d W f r = ∫ γ, windowTest d r W A f γ ∂d.π ∅ r :=
    integral_congr_ae ((windowTest_ae hd hW hv).mono fun _ h => h.symm)
  have h2 : windowMean d W f r' = ∫ γ, windowTest d r W A f γ ∂d.π ∅ r' := by
    rw [windowTest_congr hd hW hA]
    exact integral_congr_ae ((windowTest_ae hd hW hv').mono fun _ h => h.symm)
  have h3 := hloc _ (localTest_windowTest (r := r) (W := W) (A := A) hm hf) fun γ => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hf1 _
  rwa [integral_complex_ofReal, integral_complex_ofReal, ← h1, ← h2, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at h3

omit [DecidableEq X] [DecidableEq Y] in
/-- The exponential moment of a sum of window tests under the history law, from the bound for
local tests (`CalHistoryMGF`). -/
theorem integral_exp_windows_le (hd : RuleProperties d C P c₀ cPath)
    (hm : Measurable (Function.uncurry (d.weights ∅).undo))
    [IsProbabilityMeasure (d.π ∅ r)] (hv : ∀ᵐ γ ∂d.π ∅ r, Collection.Valid d.cap γ)
    {m : ℕ} {W : Fin m → Finset X} {A : Fin m → Finset (Site R R)}
    (hW : ∀ a, ∀ x ∈ W a, d.block x ∈ A a) (f : ∀ a, Config (W a) n → ℝ)
    (hf : ∀ a, Measurable (f a) ∧ ∀ x, |f a x| ≤ 1) {B t : ℝ}
    (hmgf : ∀ F : Fin m → d.Collection → ℝ,
      (∀ a, localTest d (A a) (fun γ => (F a γ : ℂ)) ∧ ∀ γ, |F a γ| ≤ 1) →
      Real.log (∫ γ, Real.exp (t*((∑ a, F a γ) - ∫ η, ∑ a, F a η ∂d.π ∅ r)) ∂d.π ∅ r) ≤
        B*m*t^2) :
    ∫ γ, Real.exp (t*((∑ a, f a (read d r (W a) γ)) - ∑ a, windowMean d (W a) (f a) r))
      ∂d.π ∅ r ≤ Real.exp (B*m*t^2) := by
  let F : Fin m → d.Collection → ℝ := fun a => windowTest d r (W a) (A a) (f a)
  have hFm : ∀ a, Measurable (F a) := fun a => measurable_windowTest hm (hf a).1
  have hF1 : ∀ a γ, |F a γ| ≤ 1 := fun a γ => (hf a).2 _
  have hlog := hmgf F fun a => ⟨localTest_windowTest hm (hf a).1, hF1 a⟩
  have hae : ∀ᵐ γ ∂d.π ∅ r, (∑ a, F a γ) = ∑ a, f a (read d r (W a) γ) := by
    have h : ∀ᵐ γ ∂d.π ∅ r, ∀ a, F a γ = f a (read d r (W a) γ) :=
      ae_all_iff.mpr fun a => windowTest_ae hd (hW a) hv
    filter_upwards [h] with γ hγ
    exact Finset.sum_congr rfl fun a _ => hγ a
  have hint : ∀ a, Integrable (F a) (d.π ∅ r) := fun a =>
    Integrable.of_bound (hFm a).aestronglyMeasurable 1
      (ae_of_all _ fun γ => by rw [Real.norm_eq_abs]; exact hF1 a γ)
  have hmean : ∫ η, ∑ a, F a η ∂d.π ∅ r = ∑ a, windowMean d (W a) (f a) r := by
    rw [integral_finsetSum _ fun a _ => hint a]
    exact Finset.sum_congr rfl fun a _ => integral_congr_ae (windowTest_ae hd (hW a) hv)
  have heq : ∫ γ, Real.exp (t*((∑ a, F a γ) - ∫ η, ∑ a, F a η ∂d.π ∅ r)) ∂d.π ∅ r =
      ∫ γ, Real.exp (t*((∑ a, f a (read d r (W a) γ)) - ∑ a, windowMean d (W a) (f a) r))
        ∂d.π ∅ r := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with γ hγ
    rw [hγ, hmean]
  have hsm : Measurable fun γ : d.Collection => ∑ a, F a γ :=
    Finset.measurable_sum _ fun a _ => hFm a
  have hsb : ∀ γ : d.Collection, |∑ a, F a γ| ≤ m := fun γ => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_sum fun a _ => hF1 a γ).trans (by simp)
  have hei : Integrable (fun γ => Real.exp (t*((∑ a, F a γ) - ∫ η, ∑ a, F a η ∂d.π ∅ r)))
      (d.π ∅ r) := by
    refine Integrable.of_bound (Real.measurable_exp.comp
      ((hsm.sub_const _).const_mul t)).aestronglyMeasurable
      (Real.exp (abs t * (m + abs (∫ η, ∑ a, F a η ∂d.π ∅ r)))) (ae_of_all _ fun γ => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp]
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hsb γ) le_rfl))
      (abs_nonneg _)
  rw [← heq]
  exact (Real.log_le_iff_le_exp (integral_exp_pos hei)).mp hlog

end

end SigmaModel.CalReverseMGF
