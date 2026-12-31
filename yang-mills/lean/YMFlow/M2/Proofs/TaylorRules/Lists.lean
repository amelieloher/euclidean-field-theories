module

public import YMFlow.M2.Proofs.TaylorRules.Slice

/-!
# x.taylorrules: derivatives along lists of directions

`dD F B l` is `dirDeriv` along a list `l` of pairs (link, direction). For slices of class `C^{|l|}`:
the first direction is a derivative in one variable (`hasDerivAt_dD_cons`), `dD F B (a ++ b) = dD (dD F · b) B a`
(`dD_append`), `dD` is invariant under permutations of `l` (`dD_perm`), and the Leibniz rule holds over the
splittings of `l` (`dD_mul`).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.TaylorRules

open YMFlow Filter Topology

variable {N : ℕ}

/-- The fields of a list of directions. -/
@[expose] def fieldsL (l : List (Link ℤ × Lie N)) : Fin l.length → Field ℤ (Lie N) :=
  fun i => atLink (l.get i).1 (l.get i).2

/-- The derivative of `F` at `B` along a list of directions. -/
@[expose] def dD (F : Field ℤ (Lie N) → ℝ) (B : Field ℤ (Lie N)) (l : List (Link ℤ × Lie N)) : ℝ :=
  dirDeriv F B (fun i => (l.get i).1) (fun i => (l.get i).2)

/-- The slice of `F` at `B` along `l` is of class `C^n` at `0`. -/
@[expose] def SmL (n : ℕ) (F : Field ℤ (Lie N) → ℝ) (B : Field ℤ (Lie N))
    (l : List (Link ℤ × Lie N)) : Prop :=
  ContDiffAt ℝ n (sliceX F B (fieldsL l)) 0

theorem dD_eq (F : Field ℤ (Lie N) → ℝ) (B : Field ℤ (Lie N)) (l : List (Link ℤ × Lie N)) :
    dD F B l = iteratedFDeriv ℝ l.length (sliceX F B (fieldsL l)) 0 (ev _) :=
  rfl

theorem dD_nil (F : Field ℤ (Lie N) → ℝ) (B : Field ℤ (Lie N)) : dD F B [] = F B := by
  simp [dD, dirDeriv]

theorem SmL.of_le {n m : ℕ} {F : Field ℤ (Lie N) → ℝ} {B : Field ℤ (Lie N)}
    {l : List (Link ℤ × Lie N)} (h : SmL n F B l) (hm : m ≤ n) : SmL m F B l :=
  ContDiffAt.of_le h (by exact_mod_cast hm)

theorem sliceX_zero_base (B : Field ℤ (Lie N)) {K : ℕ}
    (X : Fin K → Field ℤ (Lie N)) : B + ∑ i, (0 : Fin K → ℝ) i • X i = B := by
  simp

theorem SmL_sub {n : ℕ} {F : Field ℤ (Lie N) → ℝ} {B : Field ℤ (Lie N)}
    {l p : List (Link ℤ × Lie N)} (h : SmL n F B l) (hp : ∀ x ∈ p, x ∈ l) : SmL n F B p := by
  have : ∀ j : Fin p.length, ∃ i, l.get i = p.get j := fun j =>
    List.mem_iff_get.1 (hp _ (List.get_mem p j))
  choose ι hι using this
  have hX : fieldsL p = fieldsL l ∘ ι := by
    funext j
    show atLink (p.get j).1 (p.get j).2 = atLink (l.get (ι j)).1 (l.get (ι j)).2
    rw [hι]
  have := contDiffAt_sliceX_sub F B (fieldsL l) ι 0 h
  rw [sliceX_zero_base] at this
  unfold SmL
  rw [hX]
  exact this

theorem SmL_perm {n : ℕ} {F : Field ℤ (Lie N) → ℝ} {B : Field ℤ (Lie N)}
    {l l' : List (Link ℤ × Lie N)} (hp : l.Perm l') (h : SmL n F B l) : SmL n F B l' :=
  SmL_sub h fun _ hx => hp.mem_iff.2 hx

theorem SmL_mul {n : ℕ} {F G : Field ℤ (Lie N) → ℝ} {B : Field ℤ (Lie N)}
    {l : List (Link ℤ × Lie N)} (hF : SmL n F B l) (hG : SmL n G B l) :
    SmL n (fun B => F B * G B) B l :=
  ContDiffAt.mul hF hG

theorem fieldsL_cons_succ (a : Link ℤ × Lie N) (l : List (Link ℤ × Lie N)) :
    fieldsL (a :: l) ∘ Fin.succ = fieldsL l :=
  rfl

theorem SmL_shift {n : ℕ} {F : Field ℤ (Lie N) → ℝ} {B : Field ℤ (Lie N)}
    {a : Link ℤ × Lie N} {l : List (Link ℤ × Lie N)} (h : SmL n F B (a :: l)) :
    ∀ᶠ s in 𝓝 (0 : ℝ), SmL n F (B + s • atLink a.1 a.2) l := by
  have hev : ∀ᶠ y in 𝓝 (0 : Fin (l.length + 1) → ℝ), ContDiffAt ℝ n (sliceX F B (fieldsL (a :: l))) y :=
    ContDiffAt.eventually h (by simp)
  have hc : Tendsto (fun s : ℝ => (Pi.single 0 s : Fin (l.length + 1) → ℝ)) (𝓝 0) (𝓝 0) := by
    have : Continuous fun s : ℝ => (Pi.single 0 s : Fin (l.length + 1) → ℝ) := by
      refine continuous_pi fun j => ?_
      by_cases hj : j = 0
      · subst hj; simpa using continuous_id'
      · simpa [hj] using continuous_const
    simpa using this.tendsto 0
  filter_upwards [hc.eventually hev] with s hs
  have := contDiffAt_sliceX_sub F B (fieldsL (a :: l)) Fin.succ (Pi.single 0 s) hs
  rw [sum_single_smul, fieldsL_cons_succ] at this
  exact this

theorem hasDerivAt_dD_cons (F : Field ℤ (Lie N) → ℝ) (B : Field ℤ (Lie N)) (a : Link ℤ × Lie N)
    (l : List (Link ℤ × Lie N)) (h : SmL (l.length + 1) F B (a :: l)) :
    HasDerivAt (fun s : ℝ => dD F (B + s • atLink a.1 a.2) l) (dD F B (a :: l)) 0 := by
  have := hasDerivAt_cons F B (fieldsL (a :: l)) (by exact_mod_cast h)
  exact this

/-- The derivative along a sub-list given by an index map, at the base point. -/
theorem iteratedFDeriv_sliceX_comp (F : Field ℤ (Lie N) → ℝ) (B : Field ℤ (Lie N)) {m K : ℕ}
    (X : Fin K → Field ℤ (Lie N)) (ι : Fin m → Fin K) (h : ContDiffAt ℝ m (sliceX F B X) 0) :
    iteratedFDeriv ℝ m (sliceX F B (X ∘ ι)) 0 (ev m) =
      iteratedFDeriv ℝ m (sliceX F B X) 0 (fun l => Pi.single (ι l) 1) := by
  have := iteratedFDeriv_sliceX_sub_ev F B X ι 0 h
  rwa [sliceX_zero_base] at this

theorem dD_swap (F : Field ℤ (Lie N) → ℝ) (B : Field ℤ (Lie N)) (x y : Link ℤ × Lie N)
    (l : List (Link ℤ × Lie N)) (h : SmL (l.length + 2) F B (y :: x :: l)) :
    dD F B (y :: x :: l) = dD F B (x :: y :: l) := by
  have hX : fieldsL (x :: y :: l) = fieldsL (y :: x :: l) ∘ Equiv.swap 0 1 := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j' => ?_) j) i
    · rfl
    · rfl
    · simp only [Function.comp_apply]
      rw [Equiv.swap_apply_of_ne_of_ne] <;> first | rfl | simp [Fin.ext_iff]
  rw [dD_eq, dD_eq]
  have e := iteratedFDeriv_sliceX_comp F B (fieldsL (y :: x :: l)) (Equiv.swap 0 1)
    (by exact_mod_cast h)
  simp only [List.length_cons] at e ⊢
  rw [hX, e]
  have hs := iteratedFDeriv_swap01 (φ := sliceX F B (fieldsL (y :: x :: l))) (x := 0)
    (by exact_mod_cast h) (ev (l.length + 2))
  rw [← hs]
  rfl

/-- **Permutation invariance.** -/
theorem dD_perm (F : Field ℤ (Lie N) → ℝ) {l l' : List (Link ℤ × Lie N)} (hp : l.Perm l') :
    ∀ B, SmL l.length F B l → dD F B l = dD F B l' := by
  induction hp with
  | nil => intro B _; rfl
  | @cons x l₁ l₂ hp ih =>
    intro B h
    have h1 := hasDerivAt_dD_cons F B x l₁ h
    have h2 := hasDerivAt_dD_cons F B x l₂
      (by have := SmL_perm (hp.cons x) h; simpa [hp.length_eq] using this)
    have hev : (fun s : ℝ => dD F (B + s • atLink x.1 x.2) l₁) =ᶠ[𝓝 0]
        fun s => dD F (B + s • atLink x.1 x.2) l₂ := by
      filter_upwards [SmL_shift h] with s hs
      exact ih _ (hs.of_le (by simp))
    exact h1.unique (h2.congr_of_eventuallyEq hev)
  | swap x y l =>
    intro B h
    exact dD_swap F B x y l h
  | @trans l₁ l₂ l₃ h₁ _ ih₁ ih₂ =>
    intro B h
    rw [ih₁ B h, ih₂ B (by have := SmL_perm h₁ h; rwa [h₁.length_eq] at this)]

/-- The derivatives along `b` of a function whose slices along `c ++ b` are smooth are smooth along `c`. -/
theorem SmL_dD (F : Field ℤ (Lie N) → ℝ) (B : Field ℤ (Lie N)) (c b : List (Link ℤ × Lie N))
    {n j : ℕ} (h : SmL n F B (c ++ b)) (hj : j + b.length ≤ n) :
    SmL j (fun B' => dD F B' b) B c := by
  set X := fieldsL (c ++ b)
  set φ := sliceX F B X
  let ιc : Fin c.length → Fin (c ++ b).length := fun i => ⟨i, by simp; omega⟩
  let ιb : Fin b.length → Fin (c ++ b).length := fun i => ⟨c.length + i, by simp⟩
  have hXc : X ∘ ιc = fieldsL c := by
    funext i
    simp [X, ιc, fieldsL, List.getElem_append_left]
  have hXb : X ∘ ιb = fieldsL b := by
    funext i
    simp [X, ιb, fieldsL]
  have hφ : ContDiffAt ℝ n φ 0 := h
  have hev : ∀ᶠ t in 𝓝 (0 : Fin c.length → ℝ), ContDiffAt ℝ b.length φ (embL ιc t) := by
    have h1 : ∀ᶠ y in 𝓝 (0 : Fin (c ++ b).length → ℝ), ContDiffAt ℝ b.length φ y :=
      (hφ.of_le (by exact_mod_cast (le_trans (Nat.le_add_left _ _) hj))).eventually (by simp)
    have hc : Tendsto (embL ιc) (𝓝 0) (𝓝 0) := by
      simpa using (embL ιc).continuous.tendsto 0
    exact hc.eventually h1
  have hg : ContDiffAt ℝ j (fun t => iteratedFDeriv ℝ b.length φ (embL ιc t)
      (fun l => Pi.single (ιb l) 1)) 0 := by
    have h1 : ContDiffAt ℝ j (iteratedFDeriv ℝ b.length φ) (embL ιc 0) := by
      rw [map_zero]
      exact hφ.iteratedFDeriv_right (by exact_mod_cast hj)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin b.length => Fin (c ++ b).length → ℝ) ℝ
      _).contDiff.contDiffAt.comp _ (h1.comp _ (embL ιc).contDiff.contDiffAt)
  unfold SmL
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [hev] with t ht
  have e := iteratedFDeriv_sliceX_sub_ev F B X ιb (embL ιc t) ht
  rw [sum_embL, hXb] at e
  simp only [sliceX, dD_eq]
  rw [← e]
  congr 2
  funext u
  simp only [sliceX]
  congr 2
  rw [← hXc]
  rfl

/-- **Derivatives of derivatives.** -/
theorem dD_append (F : Field ℤ (Lie N) → ℝ) :
    ∀ (a : List (Link ℤ × Lie N)) (B : Field ℤ (Lie N)) (b : List (Link ℤ × Lie N)),
      SmL (a.length + b.length) F B (a ++ b) → dD F B (a ++ b) = dD (fun B' => dD F B' b) B a
  | [], B, b, _ => by simp [dD_nil]
  | x :: a, B, b, h => by
    have h1 := hasDerivAt_dD_cons F B x (a ++ b)
      (h.of_le (by simp only [List.length_cons, List.length_append]; omega))
    have h2 := hasDerivAt_dD_cons (fun B' => dD F B' b) B x a
      (SmL_dD F B (x :: a) b h (by simp))
    have hev : (fun s : ℝ => dD F (B + s • atLink x.1 x.2) (a ++ b)) =ᶠ[𝓝 0]
        fun s => dD (fun B' => dD F B' b) (B + s • atLink x.1 x.2) a := by
      filter_upwards [SmL_shift h] with s hs
      exact dD_append F a _ b (hs.of_le (by simp))
    exact h1.unique (h2.congr_of_eventuallyEq hev)

/-! ## The Leibniz rule -/

/-- The splittings of a list into two complementary sub-lists. -/
@[expose] def split {α : Type} : List α → List (List α × List α)
  | [] => [([], [])]
  | a :: l => (split l).map (fun pq => (a :: pq.1, pq.2)) ++ (split l).map (fun pq => (pq.1, a :: pq.2))

theorem perm_of_mem_split {α : Type} : ∀ (l : List α) {pq : List α × List α}, pq ∈ split l →
    (pq.1 ++ pq.2).Perm l
  | [], pq, h => by simp [split] at h; subst h; simp
  | a :: l, pq, h => by
    simp only [split, List.mem_append, List.mem_map] at h
    rcases h with ⟨pq', hm, rfl⟩ | ⟨pq', hm, rfl⟩
    · exact (perm_of_mem_split l hm).cons a
    · exact List.perm_middle.trans ((perm_of_mem_split l hm).cons a)

theorem hasDerivAt_list_sum {ι : Type} (L : List ι) (f : ι → ℝ → ℝ) (f' : ι → ℝ) {x : ℝ}
    (h : ∀ i ∈ L, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun s => (L.map fun i => f i s).sum) (L.map f').sum x := by
  induction L with
  | nil => simpa using hasDerivAt_const x (0 : ℝ)
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

/-- **The Leibniz rule.** -/
theorem dD_mul (F G : Field ℤ (Lie N) → ℝ) :
    ∀ (l : List (Link ℤ × Lie N)) (B : Field ℤ (Lie N)), SmL l.length F B l → SmL l.length G B l →
      dD (fun B => F B * G B) B l = ((split l).map fun pq => dD F B pq.1 * dD G B pq.2).sum
  | [], B, _, _ => by simp [split, dD_nil]
  | a :: l, B, hF, hG => by
    have h1 := hasDerivAt_dD_cons (fun B => F B * G B) B a l (SmL_mul hF hG)
    have h2 : HasDerivAt (fun s : ℝ => ((split l).map fun pq =>
        dD F (B + s • atLink a.1 a.2) pq.1 * dD G (B + s • atLink a.1 a.2) pq.2).sum)
        (((split l).map fun pq => dD F B (a :: pq.1) * dD G B pq.2 +
          dD F B pq.1 * dD G B (a :: pq.2)).sum) 0 := by
      refine hasDerivAt_list_sum _
        (fun (pq : List (Link ℤ × Lie N) × List (Link ℤ × Lie N)) (s : ℝ) => dD F (B + s • atLink a.1 a.2) pq.1 *
        dD G (B + s • atLink a.1 a.2) pq.2) _ fun pq hpq => ?_
      have hp := perm_of_mem_split l hpq
      have hlen : pq.1.length + pq.2.length = l.length := by
        simpa using hp.length_eq
      have hmem : ∀ x ∈ pq.1 ++ pq.2, x ∈ l := fun x hx => hp.mem_iff.1 hx
      have hF1 : SmL (pq.1.length + 1) F B (a :: pq.1) :=
        SmL_sub (hF.of_le (by simp; omega)) fun x hx => by
          simp only [List.mem_cons] at hx ⊢
          rcases hx with hx | hx
          · exact Or.inl hx
          · exact Or.inr (hmem x (List.mem_append_left _ hx))
      have hG2 : SmL (pq.2.length + 1) G B (a :: pq.2) :=
        SmL_sub (hG.of_le (by simp; omega)) fun x hx => by
          simp only [List.mem_cons] at hx ⊢
          rcases hx with hx | hx
          · exact Or.inl hx
          · exact Or.inr (hmem x (List.mem_append_right _ hx))
      have := (hasDerivAt_dD_cons F B a pq.1 hF1).mul (hasDerivAt_dD_cons G B a pq.2 hG2)
      simp only [zero_smul, add_zero] at this
      exact this
    have hev : (fun s : ℝ => dD (fun B => F B * G B) (B + s • atLink a.1 a.2) l) =ᶠ[𝓝 0]
        fun s => ((split l).map fun pq =>
          dD F (B + s • atLink a.1 a.2) pq.1 * dD G (B + s • atLink a.1 a.2) pq.2).sum := by
      filter_upwards [SmL_shift hF, SmL_shift hG] with s hsF hsG
      exact dD_mul F G l _ (hsF.of_le (by simp)) (hsG.of_le (by simp))
    rw [h1.unique (h2.congr_of_eventuallyEq hev)]
    simp [split, List.map_append, List.sum_append, List.sum_map_add, Function.comp_def]

/-! ## Bridges to `dirDeriv` -/

theorem iteratedFDeriv_sliceX_cast (F : Field ℤ (Lie N) → ℝ) (B : Field ℤ (Lie N)) {k k' : ℕ}
    (h : k' = k) (X : Fin k → Field ℤ (Lie N)) :
    iteratedFDeriv ℝ k' (sliceX F B (X ∘ Fin.cast h)) 0 (ev k') =
      iteratedFDeriv ℝ k (sliceX F B X) 0 (ev k) := by
  subst h
  rfl

theorem contDiffAt_sliceX_cast (F : Field ℤ (Lie N) → ℝ) (B : Field ℤ (Lie N)) {k k' : ℕ}
    (h : k' = k) (X : Fin k → Field ℤ (Lie N)) (n : ℕ) :
    ContDiffAt ℝ n (sliceX F B (X ∘ Fin.cast h)) 0 ↔ ContDiffAt ℝ n (sliceX F B X) 0 := by
  subst h
  rfl

theorem fieldsL_ofFn {k : ℕ} (fs : Fin k → Link ℤ) (Ys : Fin k → Lie N) :
    fieldsL (List.ofFn fun i => (fs i, Ys i)) =
      (fun i => atLink (fs i) (Ys i)) ∘ Fin.cast (List.length_ofFn) := by
  funext i
  simp [fieldsL]
  rfl

theorem dD_ofFn (F : Field ℤ (Lie N) → ℝ) (B : Field ℤ (Lie N)) {k : ℕ} (fs : Fin k → Link ℤ)
    (Ys : Fin k → Lie N) : dD F B (List.ofFn fun i => (fs i, Ys i)) = dirDeriv F B fs Ys := by
  rw [dD_eq, fieldsL_ofFn, iteratedFDeriv_sliceX_cast]
  rfl

theorem SmL_ofFn {n : ℕ} (F : Field ℤ (Lie N) → ℝ) (B : Field ℤ (Lie N)) {k : ℕ}
    (fs : Fin k → Link ℤ) (Ys : Fin k → Lie N) :
    SmL n F B (List.ofFn fun i => (fs i, Ys i)) ↔
      ContDiffAt ℝ n (sliceX F B fun i => atLink (fs i) (Ys i)) 0 := by
  unfold SmL
  rw [fieldsL_ofFn, contDiffAt_sliceX_cast]

end YMFlow.M2.Proofs.TaylorRules
