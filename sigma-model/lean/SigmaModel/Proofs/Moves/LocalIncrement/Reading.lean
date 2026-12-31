module

public import SigmaModel.Proofs.Moves.LocalIncrement.Pattern

/-!
# Retracted readings of a field, for `CompactLocalIncrement` (P2:L1726–1729)

A reading maps a torus into the box of a pattern, widened by `W`, moving neighbours to equal or
neighbouring offsets. The computed increment compares the energy of the retracted field with the
energy of the field in which only the offsets of the changed set have been changed.
-/

@[expose] public section

open SigmaModel.Compact

namespace SigmaModel.CompactLocalIncrement

/-! ### Representatives and the one-dimensional retraction -/

/-- The representative of `t - p` in `[-⌊T/2⌋, ⌈T/2⌉)`. -/
def rep {T : ℕ} (p t : ZMod T) : ℤ :=
  ((t - p + ((T / 2 : ℕ) : ZMod T)).val : ℤ) - (T / 2 : ℕ)

theorem cast_rep {T : ℕ} [NeZero T] (p t : ZMod T) : (rep p t : ZMod T) = t - p := by
  simp only [rep, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
  ring

theorem rep_range {T : ℕ} [NeZero T] (p t : ZMod T) :
    -((T / 2 : ℕ) : ℤ) ≤ rep p t ∧ rep p t < (T : ℤ) - (T / 2 : ℕ) := by
  have := ZMod.val_lt (t - p + ((T / 2 : ℕ) : ZMod T))
  unfold rep
  omega

theorem rep_eq {T : ℕ} [NeZero T] {p t : ZMod T} {u : ℤ} (h : (u : ZMod T) = t - p)
    (h₁ : -((T / 2 : ℕ) : ℤ) ≤ u) (h₂ : u < (T : ℤ) - (T / 2 : ℕ)) : rep p t = u := by
  have := rep_range p t
  refine intCast_inj_of_small (R := T) ?_ (by omega)
  rw [cast_rep, h]

theorem rep_succ {T : ℕ} [NeZero T] {p t : ZMod T} (h : rep p t + 1 < (T : ℤ) - (T / 2 : ℕ)) :
    rep p (t + 1) = rep p t + 1 := by
  have := rep_range p t
  refine rep_eq ?_ (by omega) h
  rw [Int.cast_add, cast_rep, Int.cast_one]
  ring

theorem rep_pred {T : ℕ} [NeZero T] {p t : ZMod T} (h : -((T / 2 : ℕ) : ℤ) < rep p t) :
    rep p (t - 1) = rep p t - 1 := by
  have := rep_range p t
  refine rep_eq ?_ (by omega) (by omega)
  rw [Int.cast_sub, cast_rep, Int.cast_one]
  ring

/-- The retraction: the identity on `[-W, L + W]`, then back and held at `-W`. -/
def ret (W L u : ℤ) : ℤ := max (-W) (min u (2 * (L + W) - u))

theorem ret_of_mem {W L u : ℤ} (h₁ : -W ≤ u) (h₂ : u ≤ L + W) : ret W L u = u := by
  unfold ret
  omega

theorem ret_mem {W L u : ℤ} (hW : 0 ≤ W) (hL : 0 ≤ L) :
    -W ≤ ret W L u ∧ ret W L u ≤ L + W := by
  unfold ret
  omega

theorem ret_step {T : ℕ} [NeZero T] {W L : ℤ} (_hW : 0 ≤ W) (hL : 0 ≤ L)
    (hT : 4 * L + 6 * W + 4 ≤ T) (p t : ZMod T) :
    (ret W L (rep p (t + 1)) - ret W L (rep p t)).natAbs ≤ 1 := by
  by_cases h : rep p t + 1 < (T : ℤ) - (T / 2 : ℕ)
  · rw [rep_succ h]
    unfold ret
    omega
  · have hr := rep_range p t
    have e : rep p (t + 1) = -((T / 2 : ℕ) : ℤ) := by
      refine rep_eq ?_ le_rfl (by omega)
      have m : -((T / 2 : ℕ) : ℤ) = rep p t + 1 - T := by omega
      rw [m, Int.cast_sub, Int.cast_add, cast_rep, Int.cast_one, Int.cast_natCast,
        ZMod.natCast_self]
      ring
    have a : ret W L (rep p (t + 1)) = -W := by
      rw [e]
      unfold ret
      omega
    have b : ret W L (rep p t) = -W := by
      unfold ret
      omega
    omega

/-! ### The reading map -/

def ret2 (W : ℤ) (L u : ℤ × ℤ) : ℤ × ℤ := (ret W L.1 u.1, ret W L.2 u.2)

def rep2 {T : ℕ} (p t : Site T T) : ℤ × ℤ := (rep p.1 t.1, rep p.2 t.2)

/-- Transposition of the offsets, when `τ` is true. -/
def sw (τ : Bool) (u : ℤ × ℤ) : ℤ × ℤ := if τ then u.swap else u

/-- Read position `t` of a torus: representative about `p`, transposition, retraction,
reflection. -/
def rd (W : ℤ) (L : ℤ × ℤ) {T : ℕ} (p : Site T T) (τ : Bool) (ε : Bool × Bool)
    (t : Site T T) : ℤ × ℤ :=
  orient2 ε L (ret2 W L (sw τ (rep2 p t)))

/-- Positions read without retraction. -/
def rdWin (W : ℤ) (L : ℤ × ℤ) {T : ℕ} (p : Site T T) (τ : Bool) (t : Site T T) : Prop :=
  inWin W L (sw τ (rep2 p t))

/-- What the increment needs from a reading of a torus into the widened box of a pattern. -/
structure Reads {l : ℕ} (P : Pat l) (W : ℤ) {T : ℕ} (g : Site T T → ℤ × ℤ)
    (win : Site T T → Prop) : Prop where
  box : ∀ t, inWin W P.L (g t)
  step : ∀ e : Bond T, dist1 (g e.tip) (g e.1) ≤ 1
  fwd : ∀ e : Bond T, win e.1 → g e.1 ∈ P.A → win e.tip
  bwd : ∀ e : Bond T, win e.tip → g e.tip ∈ P.A → win e.1

theorem reads_rd {s l T : ℕ} [NeZero T] (hT : Big s l T) (P : Pat l) (p : Site T T)
    (τ : Bool) (ε : Bool × Bool) :
    Reads P (s + 1) (rd (s + 1) P.L p τ ε) (rdWin (s + 1) P.L p τ) := by
  have h₁ := P.L₁_nonneg
  have h₂ := P.L₂_nonneg
  have h₁' := P.le₁
  have h₂' := P.le₂
  have hT' : 400 * (s + l + 1) + 100 ≤ T := hT
  have hW : (0 : ℤ) ≤ (s : ℤ) + 1 := by omega
  have stepP : ∀ (L : ℤ), 0 ≤ L → L ≤ 2 * l → ∀ c t : ZMod T,
      (ret (s + 1) L (rep c (t + 1)) - ret (s + 1) L (rep c t)).natAbs ≤ 1 :=
    fun L a b c t => ret_step hW a (by omega) c t
  have inner : ∀ t, rdWin (s + 1) P.L p τ t → rd (s + 1) P.L p τ ε t ∈ P.A →
      0 ≤ (sw τ (rep2 p t)).1 ∧ (sw τ (rep2 p t)).1 ≤ P.L.1 ∧
        0 ≤ (sw τ (rep2 p t)).2 ∧ (sw τ (rep2 p t)).2 ≤ P.L.2 := by
    intro t hw hg
    have m := P.mem _ hg
    obtain ⟨w1, w2, w3, w4⟩ := hw
    simp only [rd, orient2, ret2, ret_of_mem w1 w2, ret_of_mem w3 w4] at m
    obtain ⟨a, b⟩ := ε
    cases a <;> cases b <;> simp [orient] at m <;> omega
  refine ⟨fun t => ?_, fun e => ?_, fun e hw hg => ?_, fun e hw hg => ?_⟩
  · have a := ret_mem (u := (sw τ (rep2 p t)).1) hW h₁
    have b := ret_mem (u := (sw τ (rep2 p t)).2) hW h₂
    exact inWin_orient2 ε ⟨a.1, a.2, b.1, b.2⟩
  · obtain ⟨t, μ⟩ := e
    unfold rd
    rw [dist1_orient2]
    have a := stepP P.L.1 h₁ h₁' p.1 t.1
    have b := stepP P.L.2 h₂ h₂' p.2 t.2
    have c := stepP P.L.1 h₁ h₁' p.2 t.2
    have d := stepP P.L.2 h₂ h₂' p.1 t.1
    fin_cases μ <;> cases τ <;>
      simp [Bond.tip, step, dist1, ret2, sw, rep2] <;> omega
  · obtain ⟨t, μ⟩ := e
    have m := inner t hw hg
    have succ : ∀ c x : ZMod T, rep c x ≤ 2 * l → rep c (x + 1) = rep c x + 1 := by
      intro c x h
      exact rep_succ (by omega)
    unfold rdWin inWin
    fin_cases μ <;> cases τ <;>
      simp only [sw, rep2, Prod.swap_prod_mk, Bool.false_eq_true, ↓reduceIte] at m <;>
      simp [Bond.tip, step, sw, rep2]
    all_goals
      first
        | (have := succ p.1 t.1 (by omega); omega)
        | (have := succ p.2 t.2 (by omega); omega)
  · obtain ⟨t, μ⟩ := e
    have m := inner _ hw hg
    have pred : ∀ c x : ZMod T, 0 ≤ rep c (x + 1) → rep c x = rep c (x + 1) - 1 := by
      intro c x h
      have := rep_pred (p := c) (t := x + 1) (by omega)
      rwa [add_sub_cancel_right] at this
    unfold rdWin inWin
    fin_cases μ <;> cases τ <;>
      simp [Bond.tip, step, sw, rep2] at m ⊢
    all_goals
      first
        | (have := pred p.1 t.1 (by omega); omega)
        | (have := pred p.2 t.2 (by omega); omega)

/-! ### Adjacent sites and short chords -/

/-- Equal or neighbouring sites. -/
def Adj {R : ℕ} (x y : Site R R) : Prop :=
  x = y ∨ (∃ ν, y = x + step R R ν) ∨ ∃ ν, x = y + step R R ν

theorem adj_emb {R : ℕ} (lo : Site R R) {u v : ℤ × ℤ} (h : dist1 v u ≤ 1) :
    Adj (emb lo u) (emb lo v) := by
  unfold dist1 at h
  have cases : (v.1 = u.1 ∧ v.2 = u.2) ∨ (v.1 = u.1 + 1 ∧ v.2 = u.2) ∨
      (u.1 = v.1 + 1 ∧ v.2 = u.2) ∨ (v.1 = u.1 ∧ v.2 = u.2 + 1) ∨
      (v.1 = u.1 ∧ u.2 = v.2 + 1) := by omega
  rcases cases with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · left
    simp [emb, a, b]
  · exact Or.inr (Or.inl ⟨0, Prod.ext (by simp [emb, step, a, add_assoc]) (by simp [emb, step, b])⟩)
  · exact Or.inr (Or.inr ⟨0, Prod.ext (by simp [emb, step, a, add_assoc]) (by simp [emb, step, b])⟩)
  · exact Or.inr (Or.inl ⟨1, Prod.ext (by simp [emb, step, a]) (by simp [emb, step, b, add_assoc])⟩)
  · exact Or.inr (Or.inr ⟨1, Prod.ext (by simp [emb, step, a]) (by simp [emb, step, b, add_assoc])⟩)

/-- Short chords on the bonds inside `N`. -/
def Short {R n : ℕ} (τ : ℝ) (N : Finset (Site R R)) (q : Config (Site R R) n) : Prop :=
  ∀ e : Bond R, e.1 ∈ N → e.tip ∈ N → chord q e < τ

theorem norm_sub_lt_of_adj {R n : ℕ} {τ : ℝ} (hτ : 0 < τ) {N : Finset (Site R R)}
    {q : Config (Site R R) n} (hq : Short τ N q) {x y : Site R R} (h : Adj x y)
    (hx : x ∈ N) (hy : y ∈ N) : ‖(q x : Amb n) - (q y : Amb n)‖ < τ := by
  rcases h with rfl | ⟨ν, rfl⟩ | ⟨ν, rfl⟩
  · simpa using hτ
  · exact hq (x, ν) hx hy
  · rw [norm_sub_rev]
    exact hq (y, ν) hy hx

theorem chart_comp_of_adj {R T n : ℕ} {τ : ℝ} (hτ : 0 < τ) {N : Finset (Site R R)}
    {q : Config (Site R R) n} (hq : Short τ N q) {φ : Site T T → Site R R}
    (hmem : ∀ t, φ t ∈ N) (hadj : ∀ e : Bond T, Adj (φ e.1) (φ e.tip)) :
    (fun t => q (φ t)) ∈ chart τ := fun e =>
  norm_sub_lt_of_adj hτ hq (hadj e) (hmem _) (hmem _)

theorem short_of_chart {R n : ℕ} {τ : ℝ} {q : Config (Site R R) n} (hq : q ∈ chart τ)
    (N : Finset (Site R R)) : Short τ N q := fun e _ _ => hq e

/-! ### The retracted increment -/

/-- The retracted field in which the positions reading the changed set take the second field. -/
noncomputable def piece {R T n : ℕ} (A : Finset (Site R R)) (φ : Site T T → Site R R)
    (win : Site T T → Prop) (q q' : Config (Site R R) n) : Config (Site T T) n := by
  classical
  exact fun t => if win t ∧ φ t ∈ A then q' (φ t) else q (φ t)

noncomputable def term {R T n : ℕ} (U : Config (Site T T) n → ℝ) (A : Finset (Site R R))
    (φ : Site T T → Site R R) (win : Site T T → Prop) (q q' : Config (Site R R) n) : ℝ :=
  U (piece A φ win q q') - U (fun t => q (φ t))

theorem piece_chart {R T n s l : ℕ} [NeZero R] (hR : Big s l R) {τ : ℝ} (hτ : 0 < τ)
    {P : Pat l} {g : Site T T → ℤ × ℤ} {win : Site T T → Prop} (hg : Reads P (s + 1) g win)
    (lo : Site R R) {N : Finset (Site R R)}
    (hN : ∀ t, emb lo (g t) ∈ N) {q q' : Config (Site R R) n}
    (hq : Short τ N q) (hq' : Short τ N q') (h : ∀ x ∉ P.A.image (emb lo), q x = q' x) :
    (fun t => q (emb lo (g t))) ∈ chart τ ∧
      piece (P.A.image (emb lo)) (fun t => emb lo (g t)) win q q' ∈ chart τ := by
  classical
  have hadj : ∀ e : Bond T, Adj (emb lo (g e.1)) (emb lo (g e.tip)) := fun e =>
    adj_emb lo (hg.step e)
  have c := chart_comp_of_adj hτ hq (φ := fun t => emb lo (g t)) hN hadj
  have c' := chart_comp_of_adj hτ hq' (φ := fun t => emb lo (g t)) hN hadj
  refine ⟨c, fun e => ?_⟩
  have val : ∀ t, win t → piece (P.A.image (emb lo)) (fun t => emb lo (g t)) win q q' t =
      q' (emb lo (g t)) := by
    intro t ht
    unfold piece
    split_ifs with a
    · rfl
    · exact h _ fun m => a ⟨ht, m⟩
  have off : ∀ t, ¬(win t ∧ emb lo (g t) ∈ P.A.image (emb lo)) →
      piece (P.A.image (emb lo)) (fun t => emb lo (g t)) win q q' t = q (emb lo (g t)) := by
    intro t ht
    unfold piece
    exact ite_eq_right ht
  have mem : ∀ t, emb lo (g t) ∈ P.A.image (emb lo) → g t ∈ P.A := fun t =>
    (emb_mem_image hR P lo (hg.box t)).1
  by_cases a : win e.1 ∧ emb lo (g e.1) ∈ P.A.image (emb lo)
  · have b := hg.fwd e a.1 (mem _ a.2)
    unfold chord
    rw [val _ a.1, val _ b]
    exact c' e
  by_cases b : win e.tip ∧ emb lo (g e.tip) ∈ P.A.image (emb lo)
  · have a' := hg.bwd e b.1 (mem _ b.2)
    unfold chord
    rw [val _ a', val _ b.1]
    exact c' e
  unfold chord
  rw [off _ a, off _ b]
  exact c e

/-- Two retracted increments agree if their readings see the same values and the same
changed positions. -/
theorem term_congr {R R₂ T n : ℕ} (U : Config (Site T T) n → ℝ) {A : Finset (Site R R)}
    {A₂ : Finset (Site R₂ R₂)} {φ : Site T T → Site R R} {φ₂ : Site T T → Site R₂ R₂}
    {win win₂ : Site T T → Prop} {q q' : Config (Site R R) n} {p p' : Config (Site R₂ R₂) n}
    (h : ∀ t, q (φ t) = p (φ₂ t)) (h' : ∀ t, q' (φ t) = p' (φ₂ t))
    (hw : ∀ t, win t ↔ win₂ t) (hA : ∀ t, φ t ∈ A ↔ φ₂ t ∈ A₂) :
    term U A φ win q q' = term U A₂ φ₂ win₂ p p' := by
  classical
  have a : piece A φ win q q' = piece A₂ φ₂ win₂ p p' := by
    funext t
    unfold piece
    simp only [h, h', hw, hA]
  unfold term
  rw [a]
  simp only [h]

theorem term_rot {R T n : ℕ} {τ : ℝ} {U : Config (Site T T) n → ℝ}
    (hU : ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, ∀ q ∈ chart τ, U (rotConfig g q) = U q)
    {A : Finset (Site R R)} {φ : Site T T → Site R R} {win : Site T T → Prop}
    {q q' : Config (Site R R) n} (c : (fun t => q (φ t)) ∈ chart τ)
    (c' : piece A φ win q q' ∈ chart τ) (a : Amb n ≃ₗᵢ[ℝ] Amb n) :
    term U A φ win (rotConfig a q) (rotConfig a q') = term U A φ win q q' := by
  classical
  have e₁ : piece A φ win (rotConfig a q) (rotConfig a q') = rotConfig a (piece A φ win q q') := by
    funext t
    by_cases h : win t ∧ φ t ∈ A
    · simp only [piece, rotConfig, ite_eq_left h]
    · simp only [piece, rotConfig, ite_eq_right h]
  have e₂ : (fun t => rotConfig a q (φ t)) = rotConfig a (fun t => q (φ t)) := rfl
  unfold term
  rw [e₁, e₂, hU a _ c', hU a _ c]

/-! ### Smoothness -/

theorem normalizedExtension_of_ne {X E : Type*} [Zero E] {n : ℕ} (U : Config X n → E)
    {v : X → Amb n} (h : ∀ x, v x ≠ 0) :
    normalizedExtension U v = U (fun x => unitSpin (v x) (h x)) := by
  classical
  unfold normalizedExtension
  exact dite_eq_left h

/-- A function of a reindexed configuration is smooth where the function is. -/
theorem contDiffOn_reindex {X Y : Type*} [Fintype X] [Fintype Y] {n : ℕ} {m : WithTop ℕ∞}
    {U : Config Y n → ℝ} {D : Set (Config Y n)} {D' : Set (Config X n)}
    (hU : ContDiffOn ℝ m (normalizedExtension U) (ambientChart D)) (i : Y → X)
    (hD : ∀ w ∈ D', (fun y => w (i y)) ∈ D) :
    ContDiffOn ℝ m (fun v : X → Amb n => normalizedExtension U (fun y => v (i y)))
      (ambientChart D') := by
  have hi : ContDiff ℝ m fun v : X → Amb n => fun y => v (i y) :=
    contDiff_pi.2 fun y => contDiff_apply ℝ (Amb n) (i y)
  refine hU.comp hi.contDiffOn ?_
  rintro v ⟨h, hv⟩
  exact ⟨fun y => h (i y), hD _ hv⟩

theorem contDiffOn_term {R T n : ℕ} [NeZero R] [NeZero T] {m : WithTop ℕ∞}
    {U : Config (Site T T) n → ℝ} {τ : ℝ}
    (hU : ContDiffOn ℝ m (normalizedExtension U) (ambientChart (chart τ)))
    (A : Finset (Site R R)) (φ : Site T T → Site R R) (win : Site T T → Prop)
    (D : Set (Config (Site R R ⊕ Site R R) n))
    (hD : ∀ w ∈ D, (fun t => (replaceOn A w).1 (φ t)) ∈ chart τ ∧
      piece A φ win (replaceOn A w).1 (replaceOn A w).2 ∈ chart τ) :
    ContDiffOn ℝ m
      (normalizedExtension fun w => term U A φ win (replaceOn A w).1 (replaceOn A w).2)
      (ambientChart D) := by
  classical
  let i : Site T T → Site R R ⊕ Site R R := fun t =>
    if win t ∧ φ t ∈ A then Sum.inr (φ t) else Sum.inl (φ t)
  let j : Site T T → Site R R ⊕ Site R R := fun t => Sum.inl (φ t)
  have hi : ∀ w : Config (Site R R ⊕ Site R R) n,
      piece A φ win (replaceOn A w).1 (replaceOn A w).2 = fun t => w (i t) := by
    intro w
    funext t
    unfold piece i replaceOn
    by_cases a : win t ∧ φ t ∈ A
    · simp only [ite_eq_left a, ite_eq_left a.2]
    · simp only [ite_eq_right a, Function.comp_apply]
  have hj : ∀ w : Config (Site R R ⊕ Site R R) n,
      (fun t => (replaceOn A w).1 (φ t)) = fun t => w (j t) := fun w => rfl
  have s₁ := contDiffOn_reindex (D' := D) hU i fun w hw => hi w ▸ (hD w hw).2
  have s₂ := contDiffOn_reindex (D' := D) hU j fun w hw => hj w ▸ (hD w hw).1
  refine (s₁.sub s₂).congr ?_
  rintro v ⟨h, _⟩
  rw [normalizedExtension_of_ne _ h, normalizedExtension_of_ne _ (fun t => h (i t)),
    normalizedExtension_of_ne _ (fun t => h (j t))]
  unfold term
  rw [hi, hj]

end SigmaModel.CompactLocalIncrement
