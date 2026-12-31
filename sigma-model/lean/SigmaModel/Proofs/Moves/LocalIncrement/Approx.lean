module

public import SigmaModel.Proofs.Moves.LocalIncrement.Reading

/-!
# Matches built from patterns, and the three approximation bounds of
`CompactLocalIncrement` (P2:L966–971, L1726–1729)

Two copies of one pattern give a match of the two changed sets. With it, the increment of each
retracted copy is within `C |A| e^{-η s}` of the increment of the field: on the reference by its
symmetries, across the grids by a translation, and on one grid by translations and reflections.
-/

@[expose] public section

open SigmaModel.Compact

namespace SigmaModel.CompactLocalIncrement

theorem card_orient {l : ℕ} (P : Pat l) (ε : Bool × Bool) : (P.flip ε).A.card = P.A.card :=
  Finset.card_image_of_injective _ <| Function.LeftInverse.injective
    (g := orient2 ε P.L) (orient2_self ε P.L)

theorem near_flip {l s : ℕ} (P : Pat l) (ε : Bool × Bool) :
    near (P.flip ε) s = (near P s).image (orient2 ε P.L) := by
  ext u
  simp only [Finset.mem_image, mem_near]
  constructor
  · rintro ⟨a, ha, hd⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    refine ⟨orient2 ε P.L u, ⟨b, hb, ?_⟩, orient2_self ε P.L u⟩
    rwa [← dist1_orient2 ε P.L, orient2_self]
  · rintro ⟨v, ⟨a, ha, hd⟩, rfl⟩
    exact ⟨orient2 ε P.L a, Finset.mem_image_of_mem _ ha, by rwa [dist1_orient2]⟩

/-- A match between a set with pattern `P` and a set with the reflected pattern. -/
theorem exists_match {R R' n s l : ℕ} [NeZero R] [NeZero R'] (hR : Big s l R)
    (hR' : Big s l R') (P : Pat l) (ε : Bool × Bool) (lo : Site R R) (lo' : Site R' R')
    (sameGrid : Bool) (sign shift : Fin 2 → ℤ) (hsign : ∀ j, sign j = 1 ∨ sign j = -1)
    (hsame : sameGrid = true → R = R')
    (hcross : sameGrid = false → R ≤ R' ∧ ∀ j, sign j = 1)
    (hcoord : ∀ u ∈ near P s,
      let x := emb lo u
      let y := emb lo' (orient2 ε P.L u)
      let a : Fin 2 → ℤ := ![(x.1.val : ℤ), (x.2.val : ℤ)]
      let b : Fin 2 → ℤ := ![(y.1.val : ℤ), (y.2.val : ℤ)]
      ∀ j, if sameGrid then b j = sign j * a j + shift j
        else (b j : ZMod R') = ((sign j * a j + shift j : ℤ) : ZMod R'))
    (hmargin : ∀ x ∈ P.A.image (emb lo), ∀ j : Fin 2,
      sameGrid = false ∨ sign j ≠ 1 ∨ shift j ≠ 0 →
        let a : Fin 2 → ℕ := ![x.1.val, x.2.val]
        s + 1 ≤ a j ∧ a j + s + 2 ≤ R)
    (htarget : ∀ y ∈ (P.flip ε).A.image (emb lo'), ∀ j : Fin 2,
      sameGrid = true → (sign j ≠ 1 ∨ shift j ≠ 0) →
        let a : Fin 2 → ℕ := ![y.1.val, y.2.val]
        s + 1 ≤ a j ∧ a j + s + 2 ≤ R') :
    ∃ m : Match (P.A.image (emb lo)) ((P.flip ε).A.image (emb lo')) s,
      m.sameGrid = sameGrid ∧
        ∀ (q : Config (Site R R) n) (q' : Config (Site R' R') n),
          (∀ u ∈ near P s, q (emb lo u) = q' (emb lo' (orient2 ε P.L u))) → m.agree q q' := by
  classical
  have hs : s ≤ 4 * (s + l + 1) := by omega
  have hN : neighbourhood (P.A.image (emb lo)) s = (near P s).image (emb lo) :=
    neighbourhood_emb hR P lo hs
  have hN' : neighbourhood ((P.flip ε).A.image (emb lo')) s =
      (near P s).image (fun u => emb lo' (orient2 ε P.L u)) := by
    rw [neighbourhood_emb hR' (P.flip ε) lo' hs, near_flip, Finset.image_image]
    rfl
  have win : ∀ u ∈ near P s, inWin (s + 1) P.L u := fun u hu => near_inWin hu (by omega)
  have small : ∀ u ∈ near P s, ∀ v ∈ near P s,
      (u.1 - v.1).natAbs ≤ 2 * (s + l) ∧ (u.2 - v.2).natAbs ≤ 2 * (s + l) := by
    intro u hu v hv
    have a := near_inWin hu (W := s) le_rfl
    have b := near_inWin hv (W := s) le_rfl
    have := P.le₁
    have := P.le₂
    unfold inWin at a b
    omega
  have hRs : 400 * (s + l + 1) + 100 ≤ R := hR
  have hRs' : 400 * (s + l + 1) + 100 ≤ R' := hR'
  let f : near P s → neighbourhood (P.A.image (emb lo)) s := fun u =>
    ⟨emb lo u, hN ▸ Finset.mem_image_of_mem _ u.2⟩
  let g : near P s → neighbourhood ((P.flip ε).A.image (emb lo')) s := fun u =>
    ⟨emb lo' (orient2 ε P.L u), hN' ▸ Finset.mem_image_of_mem
      (fun u => emb lo' (orient2 ε P.L u)) u.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro u v e
      have h := small _ u.2 _ v.2
      exact Subtype.ext (emb_inj (congrArg Subtype.val e) (by omega) (by omega))
    · rintro ⟨x, hx⟩
      rw [hN] at hx
      obtain ⟨u, hu, e⟩ := Finset.mem_image.1 hx
      exact ⟨⟨u, hu⟩, Subtype.ext e⟩
  have hg : Function.Bijective g := by
    constructor
    · intro u v e
      have h := small _ u.2 _ v.2
      have d := dist1_orient2 ε P.L u v
      unfold dist1 at d
      have := emb_inj (congrArg Subtype.val e) (by omega) (by omega)
      have := congrArg (orient2 ε P.L) this
      rw [orient2_self, orient2_self] at this
      exact Subtype.ext this
    · rintro ⟨x, hx⟩
      rw [hN'] at hx
      obtain ⟨u, hu, e⟩ := Finset.mem_image.1 hx
      exact ⟨⟨u, hu⟩, Subtype.ext e⟩
  let eq := (Equiv.ofBijective f hf).symm.trans (Equiv.ofBijective g hg)
  have heq : ∀ u, eq (f u) = g u := by
    intro u
    change g ((Equiv.ofBijective f hf).symm (Equiv.ofBijective f hf u)) = g u
    rw [Equiv.symm_apply_apply]
  have surj : ∀ x, ∃ u, f u = x := hf.2
  refine ⟨
    { equiv := eq
      changed := ?_
      adjacency := ?_
      sign := sign
      shift := shift
      sign_ok := hsign
      sameGrid := sameGrid
      same_side := hsame
      cross := hcross
      coordinate := ?_
      margin := hmargin
      target_margin := htarget }, rfl, ?_⟩
  · intro x
    obtain ⟨u, rfl⟩ := surj x
    rw [heq]
    refine (emb_mem_image hR P lo (win _ u.2)).trans ?_
    refine Iff.trans ?_ (emb_mem_image hR' (P.flip ε) lo' (inWin_orient2 ε (win _ u.2))).symm
    constructor
    · exact Finset.mem_image_of_mem _
    · intro h
      obtain ⟨a, ha, e⟩ := Finset.mem_image.1 h
      change orient2 ε P.L a = orient2 ε P.L u at e
      have := congrArg (orient2 ε P.L) e
      rw [orient2_self, orient2_self] at this
      exact this ▸ ha
  · intro x y
    obtain ⟨u, rfl⟩ := surj x
    obtain ⟨v, rfl⟩ := surj y
    rw [heq, heq]
    have h := small _ u.2 _ v.2
    have d := dist1_orient2 ε P.L u v
    have e₁ : siteDist (emb lo (u : ℤ × ℤ)) (emb lo (v : ℤ × ℤ)) = dist1 u v :=
      siteDist_emb lo _ _ (by omega) (by omega)
    have e₂ : siteDist (emb lo' (orient2 ε P.L u)) (emb lo' (orient2 ε P.L v)) =
        dist1 (orient2 ε P.L u) (orient2 ε P.L v) := by
      unfold dist1 at d
      exact siteDist_emb lo' _ _ (by omega) (by omega)
    change siteDist (emb lo' (orient2 ε P.L u)) (emb lo' (orient2 ε P.L v)) = 1 ↔
      siteDist (emb lo (u : ℤ × ℤ)) (emb lo (v : ℤ × ℤ)) = 1
    rw [e₁, e₂, d]
  · intro x
    obtain ⟨u, rfl⟩ := surj x
    rw [heq]
    exact hcoord _ u.2
  · intro q q' h x
    obtain ⟨u, rfl⟩ := surj x
    change q (f u).1 = q' (eq (f u)).1
    rw [heq]
    exact h _ u.2

theorem approx_of_match {R R' n s s₀ : ℕ} [NeZero R] [NeZero R'] {sameGrid : Bool}
    {τ C rate : ℝ} {U : Config (Site R R) n → ℝ} {U' : Config (Site R' R') n → ℝ}
    (h : IncrementMatch sameGrid τ C rate s₀ U U') (hs : s₀ ≤ s) {A : Finset (Site R R)}
    {A' : Finset (Site R' R')} (m : Match A A' s) (hm : m.sameGrid = sameGrid)
    {q₀ q₁ : Config (Site R R) n} {v₀ v₁ : Config (Site R' R') n} (c₀ : q₀ ∈ chart τ)
    (c₁ : q₁ ∈ chart τ) (d₀ : v₀ ∈ chart τ) (d₁ : v₁ ∈ chart τ)
    (e : ∀ x ∉ A, q₀ x = q₁ x) (e' : ∀ x ∉ A', v₀ x = v₁ x) (a₀ : m.agree q₀ v₀)
    (a₁ : m.agree q₁ v₁) :
    |(U' v₁ - U' v₀) - (U q₁ - U q₀)| ≤ C * A.card * Real.exp (-rate * s) := by
  rw [abs_sub_comm]
  exact h A A' s hs m hm q₀ q₁ v₀ v₁ c₀ c₁ d₀ d₁ e e' a₀ a₁

/-! ### Symmetries of the reference -/

/-- A map of the torus which keeps the chart and the energy. -/
structure Sym {T n : ℕ} (τ : ℝ) (U : Config (Site T T) n → ℝ) (h : Site T T → Site T T) :
    Prop where
  keep : ∀ v ∈ chart τ, (fun t => v (h t)) ∈ chart τ ∧ U (fun t => v (h t)) = U v

theorem Sym.comp_eq {T n : ℕ} {τ : ℝ} {U : Config (Site T T) n → ℝ}
    {g h k : Site T T → Site T T} (hg : Sym τ U g) (hh : Sym τ U h) (e : ∀ t, k t = g (h t)) :
    Sym τ U k := by
  have e' : k = fun t => g (h t) := funext e
  subst e'
  refine ⟨fun v hv => ?_⟩
  have a := hg.keep v hv
  have b := hh.keep _ a.1
  exact ⟨b.1, b.2.trans a.2⟩

theorem sym_of {T n : ℕ} [NeZero T] {τ : ℝ} (hτ : 0 < τ) {U : Config (Site T T) n → ℝ}
    {h : Site T T → Site T T} (hadj : ∀ e : Bond T, Adj (h e.1) (h e.tip))
    (hU : ∀ v ∈ chart τ, U (fun t => v (h t)) = U v) : Sym τ U h :=
  ⟨fun v hv =>
    ⟨chart_comp_of_adj hτ (short_of_chart hv Finset.univ) (fun _ => Finset.mem_univ _) hadj,
      hU v hv⟩⟩

section

variable {T n : ℕ} [NeZero T] {τ : ℝ} {U : Config (Site T T) n → ℝ}

theorem sym_translate (hτ : 0 < τ) (hU : ReferenceSymmetry τ U) (a : Site T T) :
    Sym τ U (fun t => t + a) := by
  refine sym_of hτ (fun e => Or.inr (Or.inl ⟨e.2, ?_⟩)) (hU.1 a)
  simp only [Bond.tip]
  abel

theorem sym_reflect (hτ : 0 < τ) (hU : ReferenceSymmetry τ U) :
    Sym τ U (fun t => (-t.1, t.2)) := by
  refine sym_of hτ (fun e => ?_) hU.2.1
  obtain ⟨t, μ⟩ := e
  fin_cases μ
  · exact Or.inr (Or.inr ⟨0, by simp [Bond.tip, step]⟩)
  · exact Or.inr (Or.inl ⟨1, by simp [Bond.tip, step]⟩)

theorem sym_swap (hτ : 0 < τ) (hU : ReferenceSymmetry τ U) : Sym τ U Prod.swap := by
  refine sym_of hτ (fun e => ?_) hU.2.2
  obtain ⟨t, μ⟩ := e
  fin_cases μ
  · exact Or.inr (Or.inl ⟨1, by simp [Bond.tip, step]⟩)
  · exact Or.inr (Or.inl ⟨0, by simp [Bond.tip, step]⟩)

theorem sym_reflect₁ (hτ : 0 < τ) (hU : ReferenceSymmetry τ U) (a : ZMod T) :
    Sym τ U (fun t => (a - t.1, t.2)) :=
  (sym_translate hτ hU (a, 0)).comp_eq (sym_reflect hτ hU) fun t =>
    Prod.ext (by simp [sub_eq_neg_add]) (by simp)

theorem sym_reflect₂ (hτ : 0 < τ) (hU : ReferenceSymmetry τ U) (a : ZMod T) :
    Sym τ U (fun t => (t.1, a - t.2)) :=
  (sym_swap hτ hU).comp_eq
    ((sym_reflect₁ hτ hU a).comp_eq (sym_swap hτ hU) (k := fun t => (a - t.2, t.1))
      fun _ => rfl)
    fun _ => rfl

end

/-- The centre of a torus. -/
def ctr (T : ℕ) : Site T T := (((T / 2 : ℕ) : ZMod T), ((T / 2 : ℕ) : ZMod T))

/-- The symmetry of the torus which undoes the orientation of a reading about the centre. -/
def turn {T : ℕ} (L : ℤ × ℤ) (σ : Bool) (ε : Bool × Bool) (t : Site T T) : Site T T :=
  let u : Site T T :=
    (if ε.1 then 2 * (ctr T).1 + (L.1 : ZMod T) - t.1 else t.1,
      if ε.2 then 2 * (ctr T).2 + (L.2 : ZMod T) - t.2 else t.2)
  if σ then u.swap else u

theorem sym_turn {T n : ℕ} [NeZero T] {τ : ℝ} {U : Config (Site T T) n → ℝ} (hτ : 0 < τ)
    (hU : ReferenceSymmetry τ U) (L : ℤ × ℤ) (σ : Bool) (ε : Bool × Bool) :
    Sym τ U (turn L σ ε) := by
  have hid : Sym τ U (fun t => t) := ⟨fun v hv => ⟨hv, rfl⟩⟩
  have h₁ : Sym τ U (fun t : Site T T =>
      (if ε.1 then 2 * (ctr T).1 + (L.1 : ZMod T) - t.1 else t.1, t.2)) := by
    cases ε.1
    · exact hid
    · exact sym_reflect₁ hτ hU _
  have h₂ : Sym τ U (fun t : Site T T =>
      (t.1, if ε.2 then 2 * (ctr T).2 + (L.2 : ZMod T) - t.2 else t.2)) := by
    cases ε.2
    · exact hid
    · exact sym_reflect₂ hτ hU _
  have h₁₂ : Sym τ U (fun t : Site T T =>
      (if ε.1 then 2 * (ctr T).1 + (L.1 : ZMod T) - t.1 else t.1,
        if ε.2 then 2 * (ctr T).2 + (L.2 : ZMod T) - t.2 else t.2)) :=
    h₂.comp_eq h₁ fun _ => rfl
  cases σ
  · exact h₁₂.comp_eq hid (k := turn L false ε) fun _ => rfl
  · exact (sym_swap hτ hU).comp_eq h₁₂ (k := turn L true ε) fun _ => rfl

theorem rep_reflect {T : ℕ} [NeZero T] {c x : ZMod T} {L W : ℤ} (h₁ : -W ≤ rep c x)
    (h₂ : rep c x ≤ L + W) (hW : W ≤ (T / 2 : ℕ))
    (hL : L + W < (T : ℤ) - (T / 2 : ℕ)) : rep c (2 * c + (L : ZMod T) - x) = L - rep c x := by
  refine rep_eq ?_ (by omega) (by omega)
  rw [Int.cast_sub, cast_rep]
  ring

theorem rep_reflect_iff {T : ℕ} [NeZero T] {c x : ZMod T} {L W : ℤ} (hW : W ≤ (T / 2 : ℕ))
    (hL : L + W < (T : ℤ) - (T / 2 : ℕ)) :
    (-W ≤ rep c (2 * c + (L : ZMod T) - x) ∧ rep c (2 * c + (L : ZMod T) - x) ≤ L + W) ↔
      -W ≤ rep c x ∧ rep c x ≤ L + W := by
  constructor
  · intro h
    have e := rep_reflect h.1 h.2 hW hL
    rw [sub_sub_cancel] at e
    omega
  · intro h
    rw [rep_reflect h.1 h.2 hW hL]
    omega

theorem rd_turn {T s l : ℕ} [NeZero T] (hT : Big s l T) (P : Pat l) (σ : Bool)
    (ε : Bool × Bool) (t : Site T T) :
    (rdWin (s + 1) P.L (ctr T) σ (turn P.L σ ε t) ↔ rdWin (s + 1) P.L (ctr T) false t) ∧
      (rdWin (s + 1) P.L (ctr T) false t →
        rd (s + 1) P.L (ctr T) σ ε (turn P.L σ ε t) = rep2 (ctr T) t) := by
  have hT' : 400 * (s + l + 1) + 100 ≤ T := hT
  have h₁ := P.le₁
  have h₂ := P.le₂
  let u : Site T T :=
    (if ε.1 then 2 * (ctr T).1 + (P.L.1 : ZMod T) - t.1 else t.1,
      if ε.2 then 2 * (ctr T).2 + (P.L.2 : ZMod T) - t.2 else t.2)
  have hsw : sw σ (rep2 (ctr T) (turn P.L σ ε t)) = rep2 (ctr T) u := by
    cases σ <;> rfl
  have hW : (s : ℤ) + 1 ≤ (T / 2 : ℕ) := by omega
  have hiff : inWin (s + 1) P.L (rep2 (ctr T) u) ↔ inWin (s + 1) P.L (rep2 (ctr T) t) := by
    have a := rep_reflect_iff (c := (ctr T).1) (x := t.1) (L := P.L.1) hW (by omega)
    have b := rep_reflect_iff (c := (ctr T).2) (x := t.2) (L := P.L.2) hW (by omega)
    unfold inWin rep2
    dsimp only [u]
    cases ε.1 <;> cases ε.2 <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hfalse : sw false (rep2 (ctr T) t) = rep2 (ctr T) t := rfl
  refine ⟨?_, fun h => ?_⟩
  · unfold rdWin
    rw [hsw, hfalse]
    exact hiff
  · have h' : inWin (s + 1) P.L (rep2 (ctr T) t) := h
    have hval : rep2 (ctr T) u = orient2 ε P.L (rep2 (ctr T) t) := by
      obtain ⟨a, b, c, d⟩ := h'
      refine Prod.ext ?_ ?_
      · dsimp only [u, rep2, orient2, orient]
        cases ε.1
        · rfl
        · exact rep_reflect a b hW (by omega)
      · dsimp only [u, rep2, orient2, orient]
        cases ε.2
        · rfl
        · exact rep_reflect c d hW (by omega)
    have hw := inWin_orient2 ε h'
    unfold rd
    rw [hsw, hval]
    have : ret2 (s + 1) P.L (orient2 ε P.L (rep2 (ctr T) t)) =
        orient2 ε P.L (rep2 (ctr T) t) :=
      Prod.ext (ret_of_mem hw.1 hw.2.1) (ret_of_mem hw.2.2.1 hw.2.2.2)
    rw [this, orient2_self]

theorem emb_rep2 {T : ℕ} [NeZero T] (p t : Site T T) : emb p (rep2 p t) = t := by
  refine Prod.ext ?_ ?_ <;> simp [emb, rep2, cast_rep]

theorem rep2_emb {T s l : ℕ} [NeZero T] (hT : Big s l T) (p : Site T T) (P : Pat l)
    {u : ℤ × ℤ} (hu : inWin (s + 1) P.L u) : rep2 p (emb p u) = u := by
  have hT' : 400 * (s + l + 1) + 100 ≤ T := hT
  have h₁ := P.le₁
  have h₂ := P.le₂
  unfold inWin at hu
  refine Prod.ext (rep_eq ?_ (by omega) (by omega)) (rep_eq ?_ (by omega) (by omega)) <;>
    simp [emb]

/-! ### Freeness of the changed set -/

/-- A coordinate far from the cut of the torus. -/
def Clear {R : ℕ} (M : ℕ) (x : ZMod R) : Prop := M + 1 ≤ x.val ∧ x.val + M + 2 ≤ R

def Free₁ {R : ℕ} (s l : ℕ) (A : Finset (Site R R)) : Prop := ∀ x ∈ A, Clear (2 * l + s) x.1

def Free₂ {R : ℕ} (s l : ℕ) (A : Finset (Site R R)) : Prop := ∀ x ∈ A, Clear (2 * l + s) x.2

theorem val_add_of_clear {R s l : ℕ} [NeZero R] {x : ZMod R} (h : Clear (2 * l + s) x)
    {u : ℤ} (h₁ : -((s : ℤ) + 1) ≤ u) (h₂ : u ≤ 2 * l + s + 1) :
    ((x + (u : ZMod R)).val : ℤ) = x.val + u := by
  obtain ⟨a, b⟩ := h
  have e : x + (u : ZMod R) = (((x.val : ℤ) + u : ℤ) : ZMod R) := by
    simp
  rw [e, ZMod.val_intCast]
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem val_emb₁ {R s l : ℕ} [NeZero R] {P : Pat l} {lo : Site R R}
    (h : Free₁ s l (P.A.image (emb lo))) {u : ℤ × ℤ} (hu : inWin (s + 1) P.L u) :
    (((emb lo u).1).val : ℤ) = lo.1.val + u.1 := by
  obtain ⟨a, ha, e⟩ := P.lo₁
  have c := h _ (Finset.mem_image_of_mem _ ha)
  simp only [emb, e, Int.cast_zero, add_zero] at c
  have := P.le₁
  unfold inWin at hu
  exact val_add_of_clear c (by omega) (by omega)

theorem val_emb₂ {R s l : ℕ} [NeZero R] {P : Pat l} {lo : Site R R}
    (h : Free₂ s l (P.A.image (emb lo))) {u : ℤ × ℤ} (hu : inWin (s + 1) P.L u) :
    (((emb lo u).2).val : ℤ) = lo.2.val + u.2 := by
  obtain ⟨a, ha, e⟩ := P.lo₂
  have c := h _ (Finset.mem_image_of_mem _ ha)
  simp only [emb, e, Int.cast_zero, add_zero] at c
  have := P.le₂
  unfold inWin at hu
  exact val_add_of_clear c (by omega) (by omega)

/-! ### The approximation bounds -/

section

variable {R T n s l s₀ : ℕ} [NeZero R] [NeZero T] {τ C rate : ℝ}
  {U : Config (Site R R) n → ℝ} {W : Config (Site T T) n → ℝ} {P : Pat l} {lo : Site R R}
  {q q' : Config (Site R R) n}

/-- The reading of the source with orientation `(σ, ε)` about the centre of the torus. -/
def freeMap (s : ℕ) (P : Pat l) (lo : Site R R) (σ : Bool) (ε : Bool × Bool) (t : Site T T) :
    Site R R := emb lo (rd (s + 1) P.L (ctr T) σ ε t)

/-- The two retracted fields, turned back to the orientation of the source. -/
theorem free_turned (hR : Big s l R) (hT : Big s l T) (hτ : 0 < τ)
    (hW : ReferenceSymmetry τ W) (cq : q ∈ chart τ) (cq' : q' ∈ chart τ)
    (off : ∀ x ∉ P.A.image (emb lo), q x = q' x) (σ : Bool) (ε : Bool × Bool) :
    ∃ v v' : Config (Site T T) n, v ∈ chart τ ∧ v' ∈ chart τ ∧
      (∀ t ∉ P.A.image (emb (ctr T)), v t = v' t) ∧
      (∀ u ∈ near P s, v (emb (ctr T) u) = q (emb lo u) ∧
        v' (emb (ctr T) u) = q' (emb lo u)) ∧
      term W (P.A.image (emb lo)) (freeMap s P lo σ ε) (rdWin (s + 1) P.L (ctr T) σ) q q' =
        W v' - W v := by
  classical
  have hg := reads_rd hT P (ctr T) σ ε
  have hc := piece_chart hR hτ hg lo (N := Finset.univ) (fun _ => Finset.mem_univ _)
    (short_of_chart cq _) (short_of_chart cq' _) off
  have hh := sym_turn hτ hW P.L σ ε
  have a := hh.keep _ hc.1
  have b := hh.keep _ hc.2
  have key : ∀ t, rdWin (s + 1) P.L (ctr T) false t →
      freeMap s P lo σ ε (turn P.L σ ε t) = emb lo (rep2 (ctr T) t) := by
    intro t ht
    unfold freeMap
    rw [(rd_turn hT P σ ε t).2 ht]
  refine ⟨_, _, a.1, b.1, fun t ht => ?_, fun u hu => ?_, ?_⟩
  · change _ = piece (P.A.image (emb lo)) (freeMap s P lo σ ε) _ q q' (turn P.L σ ε t)
    unfold piece
    refine (ite_eq_right ?_).symm
    rintro ⟨h₁, h₂⟩
    have w := (rd_turn hT P σ ε t).1.1 h₁
    rw [key t w, emb_mem_image hR P lo (u := rep2 (ctr T) t) w] at h₂
    exact ht (Finset.mem_image.2 ⟨_, h₂, emb_rep2 _ _⟩)
  · have hu' : inWin (s + 1) P.L u := near_inWin hu (by omega)
    have e := rep2_emb hT (ctr T) P hu'
    have w : rdWin (s + 1) P.L (ctr T) false (emb (ctr T) u) := by
      change inWin (s + 1) P.L (rep2 (ctr T) (emb (ctr T) u))
      rw [e]
      exact hu'
    have k := key _ w
    rw [e] at k
    refine ⟨congrArg q k, ?_⟩
    change piece (P.A.image (emb lo)) (freeMap s P lo σ ε) _ q q'
      (turn P.L σ ε (emb (ctr T) u)) = _
    unfold piece
    have w' := (rd_turn hT P σ ε (emb (ctr T) u)).1.2 w
    split_ifs with h
    · rw [k]
    · rw [k]
      exact off _ fun m => h ⟨w', k ▸ m⟩
  · exact congrArg₂ (· - ·) b.2.symm a.2.symm

/-- Bound on the reference, by its symmetries and the identity match. -/
theorem approx_reference (hT : Big s l T) (hτ : 0 < τ) (hW : ReferenceSymmetry τ W)
    (hWW : IncrementMatch true τ C rate s₀ W W) (hs : s₀ ≤ s) (lo : Site T T)
    {q q' : Config (Site T T) n} (cq : q ∈ chart τ) (cq' : q' ∈ chart τ)
    (off : ∀ x ∉ P.A.image (emb lo), q x = q' x) (σ : Bool) (ε : Bool × Bool) :
    |term W (P.A.image (emb lo)) (freeMap s P lo σ ε) (rdWin (s + 1) P.L (ctr T) σ) q q' -
      (W q' - W q)| ≤ C * P.A.card * Real.exp (-rate * s) := by
  classical
  obtain ⟨v, v', cv, cv', voff, vnear, eq⟩ := free_turned hT hT hτ hW cq cq' off σ ε
  have tr := sym_translate hτ hW (lo - ctr T)
  have a := tr.keep q cq
  have b := tr.keep q' cq'
  have shift : ∀ u, emb (ctr T) u + (lo - ctr T) = emb lo u := by
    intro u
    refine Prod.ext ?_ ?_ <;>
      · simp only [emb, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
        ring
  have hflip : (P.flip (false, false)).A.image (emb (ctr T)) = P.A.image (emb (ctr T)) := by
    have e : orient2 (false, false) P.L = id := by
      funext u
      simp [orient2, orient]
    change (P.A.image (orient2 (false, false) P.L)).image _ = _
    rw [e, Finset.image_id]
  obtain ⟨m, hm, hag⟩ := exists_match (n := n) (s := s) hT hT P (false, false) (ctr T) (ctr T)
    true (fun _ => 1) (fun _ => 0) (fun _ => Or.inl rfl) (fun _ => rfl) (fun h => by simp at h)
    (by
      intro u _
      have e : orient2 (false, false) P.L u = u := by simp [orient2, orient]
      simp [e])
    (fun _ _ _ h => by simp at h) (fun _ _ _ _ h => by simp at h)
  have offQ : ∀ x ∉ P.A.image (emb (ctr T)),
      q (x + (lo - ctr T)) = q' (x + (lo - ctr T)) := by
    intro x hx
    refine off _ fun h => hx ?_
    obtain ⟨p, hp, e⟩ := Finset.mem_image.1 h
    rw [← shift] at e
    exact Finset.mem_image.2 ⟨p, hp, add_right_cancel e⟩
  have eu : ∀ u : ℤ × ℤ, orient2 (false, false) P.L u = u := fun u => by simp [orient2, orient]
  have key := approx_of_match hWW hs m hm (q₀ := fun t => q (t + (lo - ctr T)))
    (q₁ := fun t => q' (t + (lo - ctr T))) (v₀ := v) (v₁ := v') a.1 b.1 cv cv' offQ
    (hflip ▸ voff)
    (hag _ _ fun u hu => by rw [eu, shift, (vnear u hu).1])
    (hag _ _ fun u hu => by rw [eu, shift, (vnear u hu).2])
  rw [eq, ← a.2, ← b.2, ← card_image_emb hT P (ctr T)]
  exact key

/-- Bound across the grids, by a translation into the reference. -/
theorem approx_cross (hR : Big s l R) (hT : Big s l T) (hτ : 0 < τ) (hRT : R ≤ T)
    (hW : ReferenceSymmetry τ W) (hUW : IncrementMatch false τ C rate s₀ U W) (hs : s₀ ≤ s)
    (f₁ : Free₁ s l (P.A.image (emb lo))) (f₂ : Free₂ s l (P.A.image (emb lo)))
    (cq : q ∈ chart τ) (cq' : q' ∈ chart τ) (off : ∀ x ∉ P.A.image (emb lo), q x = q' x)
    (σ : Bool) (ε : Bool × Bool) :
    |term W (P.A.image (emb lo)) (freeMap s P lo σ ε) (rdWin (s + 1) P.L (ctr T) σ) q q' -
      (U q' - U q)| ≤ C * P.A.card * Real.exp (-rate * s) := by
  classical
  obtain ⟨v, v', cv, cv', voff, vnear, eq⟩ := free_turned hR hT hτ hW cq cq' off σ ε
  have eu : ∀ u : ℤ × ℤ, orient2 (false, false) P.L u = u := fun u => by simp [orient2, orient]
  have hflip : (P.flip (false, false)).A.image (emb (ctr T)) = P.A.image (emb (ctr T)) := by
    have e : orient2 (false, false) P.L = id := funext eu
    change (P.A.image (orient2 (false, false) P.L)).image _ = _
    rw [e, Finset.image_id]
  obtain ⟨m, hm, hag⟩ := exists_match (n := n) (s := s) hR hT P (false, false) lo (ctr T)
    false (fun _ => 1) ![((T / 2 : ℕ) : ℤ) - lo.1.val, ((T / 2 : ℕ) : ℤ) - lo.2.val]
    (fun _ => Or.inl rfl) (fun h => by simp at h) (fun _ => ⟨hRT, fun _ => rfl⟩)
    (by
      intro u hu x y a b j
      have hu' : inWin (s + 1) P.L u := near_inWin hu (by omega)
      have e₁ : a 0 = lo.1.val + u.1 := val_emb₁ f₁ hu'
      have e₂ : a 1 = lo.2.val + u.2 := val_emb₂ f₂ hu'
      have ey : y = emb (ctr T) u := by simp only [y, eu]
      simp only [Bool.false_eq_true, ↓reduceIte]
      fin_cases j
      · change (b 0 : ZMod T) = _
        have eb : b 0 = ((emb (ctr T) u).1.val : ℤ) := by
          change ((y.1.val : ℕ) : ℤ) = _
          rw [ey]
        change _ = (((1 : ℤ) * a 0 + (((T / 2 : ℕ) : ℤ) - lo.1.val) : ℤ) : ZMod T)
        rw [eb, e₁, one_mul, show ((lo.1.val : ℤ) + u.1 + (((T / 2 : ℕ) : ℤ) - lo.1.val)) =
          ((T / 2 : ℕ) : ℤ) + u.1 by ring]
        rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
        rfl
      · change (b 1 : ZMod T) = _
        have eb : b 1 = ((emb (ctr T) u).2.val : ℤ) := by
          change ((y.2.val : ℕ) : ℤ) = _
          rw [ey]
        change _ = (((1 : ℤ) * a 1 + (((T / 2 : ℕ) : ℤ) - lo.2.val) : ℤ) : ZMod T)
        rw [eb, e₂, one_mul, show ((lo.2.val : ℤ) + u.2 + (((T / 2 : ℕ) : ℤ) - lo.2.val)) =
          ((T / 2 : ℕ) : ℤ) + u.2 by ring]
        rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
        rfl)
    (by
      intro x hx j _ a
      have c₁ := f₁ x hx
      have c₂ := f₂ x hx
      unfold Clear at c₁ c₂
      fin_cases j
      · change s + 1 ≤ x.1.val ∧ x.1.val + s + 2 ≤ R
        omega
      · change s + 1 ≤ x.2.val ∧ x.2.val + s + 2 ≤ R
        omega)
    (fun _ _ _ h => by simp at h)
  have key := approx_of_match hUW hs m hm (q₀ := q) (q₁ := q') (v₀ := v) (v₁ := v') cq cq' cv
    cv' off (hflip ▸ voff)
    (hag _ _ fun u hu => by rw [eu, (vnear u hu).1])
    (hag _ _ fun u hu => by rw [eu, (vnear u hu).2])
  rw [eq, ← card_image_emb hR P lo]
  exact key

end

end SigmaModel.CompactLocalIncrement
