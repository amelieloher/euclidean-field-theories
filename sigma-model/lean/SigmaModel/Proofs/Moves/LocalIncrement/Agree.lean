module

public import SigmaModel.Proofs.Moves.LocalIncrement.Approx

/-!
# The computed increments of `CompactLocalIncrement` and their exactness (P2:L1726–1729, L1769)

`incRef` averages the retracted increments over the eight orientations about the centre of the
reference. `incFine` uses it when both axes of the changed set are free, and otherwise averages on
its own grid over the orientations of the free axes. A match permutes the orientations.
-/

@[expose] public section

open SigmaModel.Compact

namespace SigmaModel.CompactLocalIncrement

/-! ### The increments -/

section

variable {R T n s l : ℕ} [NeZero R] [NeZero T]

/-- The average over the orientations about the centre of a torus of size `T`. -/
noncomputable def freeVal (W : Config (Site T T) n → ℝ) (s : ℕ) (lo : Site R R) (P : Pat l)
    (q q' : Config (Site R R) n) : ℝ :=
  (∑ k : Bool × Bool × Bool, term W (P.A.image (emb lo)) (freeMap s P lo k.1 k.2)
    (rdWin (s + 1) P.L (ctr T) k.1) q q') / 8

/-- The centre of the retraction: the centre of the torus in a free axis. -/
def mixPos (lo : Site R R) (f : Bool × Bool) : Site R R :=
  (if f.1 then (ctr R).1 else lo.1, if f.2 then (ctr R).2 else lo.2)

def mixMap (s : ℕ) (P : Pat l) (lo : Site R R) (f e : Bool × Bool) (t : Site R R) : Site R R :=
  emb lo (rd (s + 1) P.L (mixPos lo f) false (e.1 && f.1, e.2 && f.2) t)

/-- The average over the orientations of the free axes, on the grid of the set. -/
noncomputable def mixVal (U : Config (Site R R) n → ℝ) (s : ℕ) (lo : Site R R) (P : Pat l)
    (f : Bool × Bool) (q q' : Config (Site R R) n) : ℝ :=
  (∑ e : Bool × Bool, term U (P.A.image (emb lo)) (mixMap s P lo f e)
    (rdWin (s + 1) P.L (mixPos lo f) false) q q') / 4

/-- The increment computed on the reference. -/
noncomputable def incRef (W : Config (Site T T) n → ℝ) (s l : ℕ) (A : Finset (Site T T))
    (q q' : Config (Site T T) n) : ℝ := by
  classical
  exact if h : Good l A then freeVal W s h.choose h.choose_spec.choose q q' else 0

/-- The increment computed on a grid, using the reference when both axes are free. -/
noncomputable def incFine (U : Config (Site R R) n → ℝ) (W : Config (Site T T) n → ℝ)
    (s l : ℕ) (A : Finset (Site R R)) (q q' : Config (Site R R) n) : ℝ := by
  classical
  exact if h : Good l A then
    if Free₁ s l A ∧ Free₂ s l A then freeVal W s h.choose h.choose_spec.choose q q'
    else mixVal U s h.choose h.choose_spec.choose
      (decide (Free₁ s l A), decide (Free₂ s l A)) q q'
  else 0

omit [NeZero T] in
theorem incRef_eq (hT : Big s l T) (W : Config (Site T T) n → ℝ) (lo : Site T T) (P : Pat l) :
    incRef W s l (P.A.image (emb lo)) = freeVal W s lo P := by
  classical
  have h : Good l (P.A.image (emb lo)) := ⟨lo, P, rfl⟩
  have e := pat_unique hT h.choose_spec.choose_spec
  have same : ∀ (lo₂ : Site T T) (P₂ : Pat l), lo = lo₂ ∧ P = P₂ →
      freeVal (n := n) W s lo₂ P₂ = freeVal W s lo P := fun _ _ ⟨a, b⟩ => a ▸ b ▸ rfl
  funext q q'
  unfold incRef
  rw [dite_eq_left h]
  exact congrFun (congrFun (same _ _ e) q) q'

omit [NeZero R] [NeZero T] in
theorem incFine_free (hR : Big s l R) (U : Config (Site R R) n → ℝ)
    (W : Config (Site T T) n → ℝ) (lo : Site R R) (P : Pat l)
    (f : Free₁ s l (P.A.image (emb lo)) ∧ Free₂ s l (P.A.image (emb lo))) :
    incFine U W s l (P.A.image (emb lo)) = freeVal W s lo P := by
  classical
  have h : Good l (P.A.image (emb lo)) := ⟨lo, P, rfl⟩
  have e := pat_unique hR h.choose_spec.choose_spec
  have same : ∀ (lo₂ : Site R R) (P₂ : Pat l), lo = lo₂ ∧ P = P₂ →
      freeVal (n := n) W s lo₂ P₂ = freeVal W s lo P := fun _ _ ⟨a, b⟩ => a ▸ b ▸ rfl
  funext q q'
  unfold incFine
  rw [dite_eq_left h, ite_eq_left f]
  exact congrFun (congrFun (same _ _ e) q) q'

omit [NeZero R] [NeZero T] in
theorem incFine_mix (hR : Big s l R) (U : Config (Site R R) n → ℝ)
    (W : Config (Site T T) n → ℝ) (lo : Site R R) (P : Pat l) (f : Bool × Bool)
    (f₁ : Free₁ s l (P.A.image (emb lo)) ↔ f.1 = true)
    (f₂ : Free₂ s l (P.A.image (emb lo)) ↔ f.2 = true) (hf : ¬(f.1 = true ∧ f.2 = true)) :
    incFine U W s l (P.A.image (emb lo)) = mixVal U s lo P f := by
  classical
  have h : Good l (P.A.image (emb lo)) := ⟨lo, P, rfl⟩
  have e := pat_unique hR h.choose_spec.choose_spec
  funext q q'
  unfold incFine
  have d : (decide (Free₁ s l (P.A.image (emb lo))),
      decide (Free₂ s l (P.A.image (emb lo)))) = f :=
    Prod.ext (by simp [f₁]) (by simp [f₂])
  have same : ∀ (lo₂ : Site R R) (P₂ : Pat l), lo = lo₂ ∧ P = P₂ →
      mixVal (n := n) U s lo₂ P₂ f = mixVal U s lo P f := fun _ _ ⟨a, b⟩ => a ▸ b ▸ rfl
  rw [dite_eq_left h, ite_eq_right (by rwa [f₁, f₂]), d]
  exact congrFun (congrFun (same _ _ e) q) q'

omit [NeZero T] in
theorem incRef_of_not (W : Config (Site T T) n → ℝ) {A : Finset (Site T T)}
    (h : ¬Good l A) (q q' : Config (Site T T) n) : incRef W s l A q q' = 0 := by
  classical
  unfold incRef
  exact dite_eq_right h

omit [NeZero R] [NeZero T] in
theorem incFine_of_not (U : Config (Site R R) n → ℝ) (W : Config (Site T T) n → ℝ)
    {A : Finset (Site R R)} (h : ¬Good l A) (q q' : Config (Site R R) n) :
    incFine U W s l A q q' = 0 := by
  classical
  unfold incFine
  exact dite_eq_right h

omit [NeZero R] in
theorem not_good_empty : ¬Good l (∅ : Finset (Site R R)) := fun h =>
  Finset.not_nonempty_empty h.nonempty

end

/-! ### The action of a match on patterns -/

section

variable {R R' s l S : ℕ} [NeZero R] [NeZero R'] {P : Pat l} {lo : Site R R}
  {A' : Finset (Site R' R')}

theorem emb_mem_near (hR : Big s l R) (hS : 4 * (s + l + 1) ≤ S) {u : ℤ × ℤ}
    (hu : inWin (s + 1) P.L u) : emb lo u ∈ neighbourhood (P.A.image (emb lo)) S := by
  have h := emb_mem_neighbourhood hR P lo hu
  simp only [neighbourhood, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  obtain ⟨y, hy, d⟩ := h
  exact ⟨y, hy, d.trans hS⟩

theorem match_coord (m : Match (P.A.image (emb lo)) A' S)
    (x : neighbourhood (P.A.image (emb lo)) S) :
    (m.equiv x).val.1 = ((m.sign 0 * x.val.1.val + m.shift 0 : ℤ) : ZMod R') ∧
      (m.equiv x).val.2 = ((m.sign 1 * x.val.2.val + m.shift 1 : ℤ) : ZMod R') := by
  have key : ∀ j : Fin 2,
      ((![((m.equiv x).val.1.val : ℤ), ((m.equiv x).val.2.val : ℤ)] j : ℤ) : ZMod R') =
        ((m.sign j * ![(x.val.1.val : ℤ), (x.val.2.val : ℤ)] j + m.shift j : ℤ) : ZMod R') := by
    intro j
    have h := m.coordinate x
    dsimp only at h
    have h := h j
    split_ifs at h
    · rw [h]
    · exact h
  constructor
  · have := key 0
    simpa using this
  · have := key 1
    simpa using this

/-- What a match does in one axis, for a coordinate `π` of the sites. -/
theorem match_axis (m : Match (P.A.image (emb lo)) A' S)
    (hS : 4 * (s + l + 1) ≤ S) (j : Fin 2) (π : ∀ {N : ℕ}, Site N N → ZMod N) (L : ℤ)
    (off : ℤ × ℤ → ℤ) (hπ : ∀ u : ℤ × ℤ, π (emb lo u) = π lo + (off u : ZMod R))
    (hval : ∀ (x : Site R R) (k : Fin 2), k = j →
      (![x.1.val, x.2.val] k) = (π x).val)
    (hval' : ∀ (x : Site R' R') (k : Fin 2), k = j →
      (![x.1.val, x.2.val] k) = (π x).val)
    (hco : ∀ x : neighbourhood (P.A.image (emb lo)) S,
      π (m.equiv x).val = ((m.sign j * (π x.val).val + m.shift j : ℤ) : ZMod R'))
    (hfree : (∀ x ∈ P.A.image (emb lo), Clear (2 * l + s) (π x)) →
      ∀ u : ℤ × ℤ, inWin (s + 1) P.L u → ((π (emb lo u)).val : ℤ) = (π lo).val + off u) :
    ∃ c : ZMod R', ∃ e : Bool,
      (∀ u, inWin (s + 1) P.L u → ∀ h : emb lo u ∈ neighbourhood (P.A.image (emb lo)) S,
        π (m.equiv ⟨emb lo u, h⟩).val = c + (orient e L (off u) : ZMod R')) ∧
      ((e = false ∧ c = ((π lo).val : ZMod R') ∧ m.sameGrid = true ∧
          ∀ x : neighbourhood (P.A.image (emb lo)) S, (m.sameGrid = true →
            (π (m.equiv x).val).val = (π x.val).val)) ∨
        ((∀ x ∈ P.A.image (emb lo), Clear (2 * l + s) (π x)) ∧
          (m.sameGrid = true → ∀ x ∈ A', Clear (2 * l + s) (π x)))) := by
  by_cases hU : m.sameGrid = true ∧ m.sign j = 1 ∧ m.shift j = 0
  · obtain ⟨g, σ, τ⟩ := hU
    have hRR := m.same_side g
    have same : ∀ x : neighbourhood (P.A.image (emb lo)) S,
        (π (m.equiv x).val).val = (π x.val).val := by
      intro x
      have h := m.coordinate x
      dsimp only at h
      have h := h j
      rw [ite_eq_left g, σ, τ, one_mul, add_zero] at h
      have a := hval x.val j rfl
      have b := hval' (m.equiv x).val j rfl
      have key : ∀ (k : Fin 2) (y : Site R' R') (z : Site R R),
          ![(y.1.val : ℤ), (y.2.val : ℤ)] k = ![(z.1.val : ℤ), (z.2.val : ℤ)] k →
            ![y.1.val, y.2.val] k = ![z.1.val, z.2.val] k := by
        intro k y z e
        fin_cases k <;> exact Int.ofNat_inj.1 e
      have := key j _ _ h
      rwa [a, b] at this
    refine ⟨((π lo).val : ZMod R'), false, fun u hu h => ?_, Or.inl ⟨rfl, rfl, g, fun x _ =>
      same x⟩⟩
    have c := hco ⟨emb lo u, h⟩
    rw [σ, τ, one_mul, add_zero] at c
    rw [c]
    subst hRR
    simp [orient, hπ]
  · have cond : m.sameGrid = false ∨ m.sign j ≠ 1 ∨ m.shift j ≠ 0 := by
      cases g : m.sameGrid
      · exact Or.inl rfl
      · exact Or.inr (not_and_or.1 fun h => hU ⟨g, h⟩)
    have free : ∀ x ∈ P.A.image (emb lo), Clear (2 * l + s) (π x) := by
      intro x hx
      have h := m.margin x hx j cond
      dsimp only at h
      rw [hval x j rfl] at h
      unfold Clear
      omega
    have free' : m.sameGrid = true → ∀ x ∈ A', Clear (2 * l + s) (π x) := by
      intro g x hx
      have h := m.target_margin x hx j g (cond.resolve_left (by simp [g]))
      dsimp only at h
      rw [hval' x j rfl] at h
      have := m.same_side g
      unfold Clear
      omega
    let e : Bool := decide (m.sign j = -1)
    refine ⟨((m.sign j * (π lo).val + m.shift j : ℤ) : ZMod R') -
      ((if e then L else 0 : ℤ) : ZMod R'), e, fun u hu h => ?_, Or.inr ⟨free, free'⟩⟩
    rw [hco ⟨emb lo u, h⟩]
    change ((m.sign j * ((π (emb lo u)).val : ℤ) + m.shift j : ℤ) : ZMod R') = _
    rw [hfree free u hu]
    rcases m.sign_ok j with σ | σ
    · have : e = false := by simp [e, σ]
      simp only [this, σ, orient, Bool.false_eq_true, ↓reduceIte]
      push_cast
      ring
    · have : e = true := by simp [e, σ]
      simp only [this, σ, orient, ↓reduceIte]
      push_cast
      ring

/-- A match of a set with pattern `P` is a reflection and translation of the pattern. -/
theorem match_pattern (m : Match (P.A.image (emb lo)) A' S) (hR : Big s l R)
    (hS : 4 * (s + l + 1) ≤ S) :
    ∃ lo' : Site R' R', ∃ e : Bool × Bool, A' = (P.flip e).A.image (emb lo') ∧
      (∀ u, inWin (s + 1) P.L u → ∀ h : emb lo u ∈ neighbourhood (P.A.image (emb lo)) S,
        (m.equiv ⟨emb lo u, h⟩).val = emb lo' (orient2 e P.L u)) ∧
      (m.sameGrid = true → R = R' →
        (Free₁ s l (P.A.image (emb lo)) ↔ Free₁ s l A') ∧
        (Free₂ s l (P.A.image (emb lo)) ↔ Free₂ s l A') ∧
        (¬Free₁ s l (P.A.image (emb lo)) → e.1 = false ∧ lo'.1 = (lo.1.val : ZMod R')) ∧
        (¬Free₂ s l (P.A.image (emb lo)) → e.2 = false ∧ lo'.2 = (lo.2.val : ZMod R'))) ∧
      (m.sameGrid = false →
        Free₁ s l (P.A.image (emb lo)) ∧ Free₂ s l (P.A.image (emb lo))) := by
  obtain ⟨c₁, e₁, a₁, d₁⟩ := match_axis m hS 0 (fun x => x.1) P.L.1 (fun u => u.1)
    (fun _ => rfl) (fun x k h => by subst h; rfl) (fun x k h => by subst h; rfl)
    (fun x => (match_coord m x).1) (fun f u hu => val_emb₁ f hu)
  obtain ⟨c₂, e₂, a₂, d₂⟩ := match_axis m hS 1 (fun x => x.2) P.L.2 (fun u => u.2)
    (fun _ => rfl) (fun x k h => by subst h; rfl) (fun x k h => by subst h; rfl)
    (fun x => (match_coord m x).2) (fun f u hu => val_emb₂ f hu)
  have act : ∀ u, inWin (s + 1) P.L u → ∀ h : emb lo u ∈ neighbourhood (P.A.image (emb lo)) S,
      (m.equiv ⟨emb lo u, h⟩).val = emb (c₁, c₂) (orient2 (e₁, e₂) P.L u) := fun u hu h =>
    Prod.ext (a₁ u hu h) (a₂ u hu h)
  have win : ∀ a ∈ P.A, inWin (s + 1) P.L a := fun a ha =>
    near_inWin (subset_near P s ha) (by omega)
  have img : A' = (P.flip (e₁, e₂)).A.image (emb (c₁, c₂)) := by
    ext x'
    change x' ∈ A' ↔ x' ∈ (P.A.image (orient2 (e₁, e₂) P.L)).image (emb (c₁, c₂))
    rw [Finset.image_image, Finset.mem_image]
    constructor
    · intro hx
      have hn : x' ∈ neighbourhood A' S := by
        simp only [neighbourhood, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨x', hx, by simp [siteDist]⟩
      let x := m.equiv.symm ⟨x', hn⟩
      have ex : (m.equiv x).val = x' := by simp [x]
      have hA : x.val ∈ P.A.image (emb lo) := (m.changed x).2 (ex.symm ▸ hx)
      obtain ⟨a, ha, e⟩ := Finset.mem_image.1 hA
      have h := emb_mem_near (lo := lo) hR hS (win a ha)
      have xe : x = ⟨emb lo a, h⟩ := Subtype.ext e.symm
      refine ⟨a, ha, ?_⟩
      rw [← ex, xe, act a (win a ha) h]
      rfl
    · rintro ⟨a, ha, rfl⟩
      have h := emb_mem_near (lo := lo) hR hS (win a ha)
      have := (m.changed ⟨_, h⟩).1 (Finset.mem_image_of_mem _ ha)
      rwa [act a (win a ha) h] at this
  refine ⟨(c₁, c₂), (e₁, e₂), img, act, fun g hRR => ?_, fun g => ?_⟩
  · subst hRR
    have axis : ∀ (π : Site R R → ZMod R),
        (∀ x : neighbourhood (P.A.image (emb lo)) S, (π (m.equiv x).val).val = (π x.val).val) →
        ((∀ x ∈ P.A.image (emb lo), Clear (2 * l + s) (π x)) ↔
          ∀ x ∈ A', Clear (2 * l + s) (π x)) := by
      intro π same
      have sub : ∀ x ∈ P.A.image (emb lo), ∃ h : x ∈ neighbourhood (P.A.image (emb lo)) S,
          (m.equiv ⟨x, h⟩).val ∈ A' := by
        intro x hx
        have h : x ∈ neighbourhood (P.A.image (emb lo)) S := by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
          exact emb_mem_near hR hS (win a ha)
        exact ⟨h, (m.changed ⟨x, h⟩).1 hx⟩
      have onto : ∀ x' ∈ A', ∃ x : neighbourhood (P.A.image (emb lo)) S,
          x.val ∈ P.A.image (emb lo) ∧ (m.equiv x).val = x' := by
        intro x' hx
        have hn : x' ∈ neighbourhood A' S := by
          simp only [neighbourhood, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨x', hx, by simp [siteDist]⟩
        have ex : (m.equiv (m.equiv.symm ⟨x', hn⟩)).val = x' := by simp
        exact ⟨_, (m.changed _).2 (ex.symm ▸ hx), ex⟩
      constructor
      · intro f x' hx
        obtain ⟨x, hxA, rfl⟩ := onto x' hx
        have := f _ hxA
        unfold Clear at this ⊢
        rwa [same x]
      · intro f x hx
        obtain ⟨h, hx'⟩ := sub x hx
        have := f _ hx'
        unfold Clear at this ⊢
        rwa [same ⟨x, h⟩] at this
    have ax : ∀ (π : Site R R → ZMod R) (e : Bool) (c : ZMod R),
        ((e = false ∧ c = ((π lo).val : ZMod R) ∧ m.sameGrid = true ∧
            ∀ x : neighbourhood (P.A.image (emb lo)) S, (m.sameGrid = true →
              (π (m.equiv x).val).val = (π x.val).val)) ∨
          ((∀ x ∈ P.A.image (emb lo), Clear (2 * l + s) (π x)) ∧
            (m.sameGrid = true → ∀ x ∈ A', Clear (2 * l + s) (π x)))) →
        ((∀ x ∈ P.A.image (emb lo), Clear (2 * l + s) (π x)) ↔
            ∀ x ∈ A', Clear (2 * l + s) (π x)) ∧
          (¬(∀ x ∈ P.A.image (emb lo), Clear (2 * l + s) (π x)) →
            e = false ∧ c = ((π lo).val : ZMod R)) := by
      intro π e c d
      rcases d with ⟨he, hc, _, same⟩ | ⟨f, f'⟩
      · exact ⟨axis π fun x => same x g, fun _ => ⟨he, hc⟩⟩
      · exact ⟨⟨fun _ => f' g, fun _ => f⟩, fun h => absurd f h⟩
    have b₁ := ax (fun x => x.1) e₁ c₁ d₁
    have b₂ := ax (fun x => x.2) e₂ c₂ d₂
    exact ⟨b₁.1, b₂.1, b₁.2, b₂.2⟩
  · have no : ∀ {p : Prop} {e : Bool} {c : ZMod R'} {q : Prop},
        (e = false ∧ c = c ∧ m.sameGrid = true ∧ q) → p := by
      intro p e c q h
      rw [g] at h
      exact absurd h.2.2.1 Bool.false_ne_true
    constructor
    · rcases d₁ with ⟨_, _, h, _⟩ | ⟨f, _⟩
      · rw [g] at h
        exact absurd h Bool.false_ne_true
      · exact f
    · rcases d₂ with ⟨_, _, h, _⟩ | ⟨f, _⟩
      · rw [g] at h
        exact absurd h Bool.false_ne_true
      · exact f

end

/-! ### Exactness on matches -/

section

variable {R R' T n s l S : ℕ} [NeZero R] [NeZero R'] [NeZero T] {P : Pat l} {lo : Site R R}
  {lo' : Site R' R'} {e : Bool × Bool} {A' : Finset (Site R' R')}

omit [NeZero T] in
theorem rd_in_window (p t : Site T T) (σ : Bool) (ε : Bool × Bool) :
    inWin (s + 1) P.L (rd (s + 1) P.L p σ ε t) := by
  have h₁ := P.L₁_nonneg
  have h₂ := P.L₂_nonneg
  have hW : (0 : ℤ) ≤ (s : ℤ) + 1 := by omega
  have a := ret_mem (u := (sw σ (rep2 p t)).1) hW h₁
  have b := ret_mem (u := (sw σ (rep2 p t)).2) hW h₂
  exact inWin_orient2 ε ⟨a.1, a.2, b.1, b.2⟩

omit [NeZero T] in
theorem freeVal_match (W : Config (Site T T) n → ℝ) (hR : Big s l R)
    (hS : 4 * (s + l + 1) ≤ S) (m : Match (P.A.image (emb lo)) A' S)
    (img : A' = (P.flip e).A.image (emb lo'))
    (act : ∀ u, inWin (s + 1) P.L u → ∀ h : emb lo u ∈ neighbourhood (P.A.image (emb lo)) S,
      (m.equiv ⟨emb lo u, h⟩).val = emb lo' (orient2 e P.L u))
    {q q' : Config (Site R R) n} {v v' : Config (Site R' R') n} (a : m.agree q v)
    (a' : m.agree q' v') : freeVal W s lo P q q' = freeVal W s lo' (P.flip e) v v' := by
  classical
  subst img
  unfold freeVal
  congr 1
  symm
  let E : Bool × Bool × Bool ≃ Bool × Bool × Bool :=
    Function.Involutive.toPerm (fun k => (k.1, xor e.1 k.2.1, xor e.2 k.2.2)) fun k => by simp
  refine Fintype.sum_equiv E _ _ fun k => ?_
  have hk : ∀ t : Site T T, ∃ h : freeMap s P lo k.1 (E k).2 t ∈
      neighbourhood (P.A.image (emb lo)) S,
      (m.equiv ⟨_, h⟩).val = freeMap s (P.flip e) lo' k.1 k.2 t := by
    intro t
    have w : inWin (s + 1) P.L (rd (s + 1) P.L (ctr T) k.1 (E k).2 t) := rd_in_window _ _ _ _
    refine ⟨emb_mem_near hR hS w, ?_⟩
    refine (act _ w _).trans (congrArg (emb lo') ?_)
    change orient2 e P.L (orient2 (xor e.1 k.2.1, xor e.2 k.2.2) P.L _) = orient2 k.2 P.L _
    rw [orient2_orient2]
    simp
    rfl
  refine term_congr W (fun t => ?_) (fun t => ?_) (fun _ => Iff.rfl) (fun t => ?_)
  · obtain ⟨h, he⟩ := hk t
    exact he ▸ (a ⟨_, h⟩).symm
  · obtain ⟨h, he⟩ := hk t
    exact he ▸ (a' ⟨_, h⟩).symm
  · obtain ⟨h, he⟩ := hk t
    exact he ▸ (m.changed ⟨_, h⟩).symm

theorem mixVal_match {lo₂ : Site R R} {A₂ : Finset (Site R R)} (U : Config (Site R R) n → ℝ)
    (hR : Big s l R) (hS : 4 * (s + l + 1) ≤ S) (m : Match (P.A.image (emb lo)) A₂ S)
    (img : A₂ = (P.flip e).A.image (emb lo₂))
    (act : ∀ u, inWin (s + 1) P.L u → ∀ h : emb lo u ∈ neighbourhood (P.A.image (emb lo)) S,
      (m.equiv ⟨emb lo u, h⟩).val = emb lo₂ (orient2 e P.L u))
    (f : Bool × Bool) (k₁ : f.1 = false → e.1 = false ∧ lo₂.1 = lo.1)
    (k₂ : f.2 = false → e.2 = false ∧ lo₂.2 = lo.2)
    {q q' v v' : Config (Site R R) n} (a : m.agree q v) (a' : m.agree q' v') :
    mixVal U s lo P f q q' = mixVal U s lo₂ (P.flip e) f v v' := by
  classical
  subst img
  unfold mixVal
  congr 1
  symm
  let E : Bool × Bool ≃ Bool × Bool :=
    Function.Involutive.toPerm (fun k => (xor e.1 k.1, xor e.2 k.2)) fun k => by simp
  refine Fintype.sum_equiv E _ _ fun k => ?_
  have pos : mixPos lo₂ f = mixPos lo f := by
    refine Prod.ext ?_ ?_
    · unfold mixPos
      cases h : f.1
      · simpa using (k₁ h).2
      · simp
    · unfold mixPos
      cases h : f.2
      · simpa using (k₂ h).2
      · simp
  have bit : ∀ x y z : Bool, (z = false → x = false) →
      xor x (y && z) = (xor x y && z) := by decide
  have hk : ∀ t : Site R R, ∃ h : mixMap s P lo f (E k) t ∈
      neighbourhood (P.A.image (emb lo)) S,
      (m.equiv ⟨_, h⟩).val = mixMap s (P.flip e) lo₂ f k t := by
    intro t
    have w : inWin (s + 1) P.L (rd (s + 1) P.L (mixPos lo f) false
        ((E k).1 && f.1, (E k).2 && f.2) t) := rd_in_window _ _ _ _
    refine ⟨emb_mem_near hR hS w, ?_⟩
    refine (act _ w _).trans (congrArg (emb lo₂) ?_)
    change orient2 e P.L (orient2 (xor e.1 k.1 && f.1, xor e.2 k.2 && f.2) P.L _) =
      orient2 (k.1 && f.1, k.2 && f.2) P.L
        (ret2 (s + 1) P.L (sw false (rep2 (mixPos lo₂ f) t)))
    rw [orient2_orient2, pos, ← bit _ _ _ fun h => (k₁ h).1,
      ← bit _ _ _ fun h => (k₂ h).1]
    simp
  have win : ∀ t, rdWin (s + 1) P.L (mixPos lo₂ f) false t ↔
      rdWin (s + 1) P.L (mixPos lo f) false t := fun t => by rw [pos]
  refine term_congr U (fun t => ?_) (fun t => ?_) win (fun t => ?_)
  · obtain ⟨h, he⟩ := hk t
    exact he ▸ (a ⟨_, h⟩).symm
  · obtain ⟨h, he⟩ := hk t
    exact he ▸ (a' ⟨_, h⟩).symm
  · obtain ⟨h, he⟩ := hk t
    exact he ▸ (m.changed ⟨_, h⟩).symm

end

end SigmaModel.CompactLocalIncrement
