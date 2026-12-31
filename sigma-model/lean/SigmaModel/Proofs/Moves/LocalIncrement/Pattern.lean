module

public import SigmaModel.Defs.Moves.Increment

/-!
# Patterns of small changed sets, for `CompactLocalIncrement` (P2:L1726–1729)

A nonempty set of sites inside a ball of radius `l` on a large torus is a base point together with
a finite set of integer offsets which touches all four sides of its bounding box. The base point
and the offsets are determined by the set.
-/

@[expose] public section

open SigmaModel.Compact

namespace SigmaModel.CompactLocalIncrement

/-- The offsets of a changed set from the lower corner of its bounding box. -/
structure Pat (l : ℕ) where
  L : ℤ × ℤ
  A : Finset (ℤ × ℤ)
  le₁ : L.1 ≤ 2 * l
  le₂ : L.2 ≤ 2 * l
  mem : ∀ a ∈ A, 0 ≤ a.1 ∧ a.1 ≤ L.1 ∧ 0 ≤ a.2 ∧ a.2 ≤ L.2
  lo₁ : ∃ a ∈ A, a.1 = 0
  hi₁ : ∃ a ∈ A, a.1 = L.1
  lo₂ : ∃ a ∈ A, a.2 = 0
  hi₂ : ∃ a ∈ A, a.2 = L.2

theorem Pat.L₁_nonneg {l : ℕ} (P : Pat l) : 0 ≤ P.L.1 := by
  obtain ⟨a, ha, h⟩ := P.hi₁
  have := P.mem a ha
  omega

theorem Pat.L₂_nonneg {l : ℕ} (P : Pat l) : 0 ≤ P.L.2 := by
  obtain ⟨a, ha, h⟩ := P.hi₂
  have := P.mem a ha
  omega

theorem Pat.nonempty {l : ℕ} (P : Pat l) : P.A.Nonempty := by
  obtain ⟨a, ha, _⟩ := P.lo₁
  exact ⟨a, ha⟩

theorem Pat.ext' {l : ℕ} {P Q : Pat l} (hL : P.L = Q.L) (hA : P.A = Q.A) : P = Q := by
  cases P
  cases Q
  cases hL
  cases hA
  rfl

/-- Reversal of the interval `[0, L]`. -/
def orient (ε : Bool) (L v : ℤ) : ℤ := if ε then L - v else v

def orient2 (ε : Bool × Bool) (L u : ℤ × ℤ) : ℤ × ℤ :=
  (orient ε.1 L.1 u.1, orient ε.2 L.2 u.2)

theorem orient_orient (ε δ : Bool) (L v : ℤ) :
    orient ε L (orient δ L v) = orient (xor ε δ) L v := by
  cases ε <;> cases δ <;> simp [orient]

theorem orient2_orient2 (ε δ : Bool × Bool) (L u : ℤ × ℤ) :
    orient2 ε L (orient2 δ L u) = orient2 (xor ε.1 δ.1, xor ε.2 δ.2) L u := by
  simp [orient2, orient_orient]

theorem orient2_self (ε : Bool × Bool) (L u : ℤ × ℤ) : orient2 ε L (orient2 ε L u) = u := by
  rw [orient2_orient2]
  simp [orient2, orient]

/-- Distance of offsets. -/
def dist1 (u v : ℤ × ℤ) : ℕ := (u.1 - v.1).natAbs + (u.2 - v.2).natAbs

theorem dist1_orient2 (ε : Bool × Bool) (L u v : ℤ × ℤ) :
    dist1 (orient2 ε L u) (orient2 ε L v) = dist1 u v := by
  obtain ⟨a, b⟩ := ε
  cases a <;> cases b <;> simp [dist1, orient2, orient] <;> omega

/-- The box of offsets, widened by `W`. -/
def inWin (W : ℤ) (L u : ℤ × ℤ) : Prop :=
  -W ≤ u.1 ∧ u.1 ≤ L.1 + W ∧ -W ≤ u.2 ∧ u.2 ≤ L.2 + W

theorem inWin_orient2 {W : ℤ} {L u : ℤ × ℤ} (ε : Bool × Bool) (h : inWin W L u) :
    inWin W L (orient2 ε L u) := by
  obtain ⟨a, b⟩ := ε
  unfold inWin at h ⊢
  cases a <;> cases b <;> simp [orient2, orient] <;> omega

/-- The reflected pattern. -/
def Pat.flip {l : ℕ} (ε : Bool × Bool) (P : Pat l) : Pat l where
  L := P.L
  A := P.A.image (orient2 ε P.L)
  le₁ := P.le₁
  le₂ := P.le₂
  mem a ha := by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    have hW : inWin 0 P.L b := by
      have := P.mem b hb
      unfold inWin
      omega
    have := inWin_orient2 ε hW
    unfold inWin at this
    omega
  lo₁ := by
    obtain ⟨e, f⟩ := ε
    cases e
    · obtain ⟨a, ha, h⟩ := P.lo₁
      exact ⟨_, Finset.mem_image_of_mem _ ha, by simpa [orient2, orient] using h⟩
    · obtain ⟨a, ha, h⟩ := P.hi₁
      exact ⟨_, Finset.mem_image_of_mem _ ha, by simp [orient2, orient, h]⟩
  hi₁ := by
    obtain ⟨e, f⟩ := ε
    cases e
    · obtain ⟨a, ha, h⟩ := P.hi₁
      exact ⟨_, Finset.mem_image_of_mem _ ha, by simpa [orient2, orient] using h⟩
    · obtain ⟨a, ha, h⟩ := P.lo₁
      exact ⟨_, Finset.mem_image_of_mem _ ha, by simp [orient2, orient, h]⟩
  lo₂ := by
    obtain ⟨e, f⟩ := ε
    cases f
    · obtain ⟨a, ha, h⟩ := P.lo₂
      exact ⟨_, Finset.mem_image_of_mem _ ha, by simpa [orient2, orient] using h⟩
    · obtain ⟨a, ha, h⟩ := P.hi₂
      exact ⟨_, Finset.mem_image_of_mem _ ha, by simp [orient2, orient, h]⟩
  hi₂ := by
    obtain ⟨e, f⟩ := ε
    cases f
    · obtain ⟨a, ha, h⟩ := P.hi₂
      exact ⟨_, Finset.mem_image_of_mem _ ha, by simpa [orient2, orient] using h⟩
    · obtain ⟨a, ha, h⟩ := P.lo₂
      exact ⟨_, Finset.mem_image_of_mem _ ha, by simp [orient2, orient, h]⟩

/-- The transposed pattern. -/
def Pat.swap {l : ℕ} (P : Pat l) : Pat l where
  L := P.L.swap
  A := P.A.image Prod.swap
  le₁ := P.le₂
  le₂ := P.le₁
  mem a ha := by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    have := P.mem b hb
    simp only [Prod.fst_swap, Prod.snd_swap]
    omega
  lo₁ := by
    obtain ⟨a, ha, h⟩ := P.lo₂
    exact ⟨_, Finset.mem_image_of_mem _ ha, h⟩
  hi₁ := by
    obtain ⟨a, ha, h⟩ := P.hi₂
    exact ⟨_, Finset.mem_image_of_mem _ ha, h⟩
  lo₂ := by
    obtain ⟨a, ha, h⟩ := P.lo₁
    exact ⟨_, Finset.mem_image_of_mem _ ha, h⟩
  hi₂ := by
    obtain ⟨a, ha, h⟩ := P.hi₁
    exact ⟨_, Finset.mem_image_of_mem _ ha, h⟩

/-- The site at offset `u` from `lo`. -/
def emb {R : ℕ} (lo : Site R R) (u : ℤ × ℤ) : Site R R :=
  (lo.1 + (u.1 : ZMod R), lo.2 + (u.2 : ZMod R))

theorem intCast_eq_zero_of_small {R : ℕ} {d : ℤ} (h : (d : ZMod R) = 0) (hd : d.natAbs < R) :
    d = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by simpa using hd)

theorem intCast_inj_of_small {R : ℕ} {a b : ℤ} (h : (a : ZMod R) = (b : ZMod R))
    (hd : (a - b).natAbs < R) : a = b := by
  have := intCast_eq_zero_of_small (R := R) (d := a - b) (by push_cast; rw [h, sub_self]) hd
  omega

theorem emb_inj {R : ℕ} {lo : Site R R} {u v : ℤ × ℤ} (h : emb lo u = emb lo v)
    (h₁ : (u.1 - v.1).natAbs < R) (h₂ : (u.2 - v.2).natAbs < R) : u = v := by
  have e₁ := congrArg Prod.fst h
  have e₂ := congrArg Prod.snd h
  simp only [emb, add_right_inj] at e₁ e₂
  exact Prod.ext (intCast_inj_of_small e₁ h₁) (intCast_inj_of_small e₂ h₂)

theorem natAbs_valMinAbs_intCast {R : ℕ} [NeZero R] (d : ℤ) (h : 2 * d.natAbs < R) :
    (d : ZMod R).valMinAbs.natAbs = d.natAbs := by
  have : (d : ZMod R).valMinAbs = d := by
    rw [ZMod.valMinAbs_spec]
    refine ⟨rfl, ?_, ?_⟩ <;> omega
  rw [this]

theorem siteDist_emb {R : ℕ} [NeZero R] (lo : Site R R) (u v : ℤ × ℤ)
    (h₁ : 2 * (u.1 - v.1).natAbs < R) (h₂ : 2 * (u.2 - v.2).natAbs < R) :
    siteDist (emb lo u) (emb lo v) = dist1 u v := by
  have e₁ : (emb lo u).1 - (emb lo v).1 = ((u.1 - v.1 : ℤ) : ZMod R) := by
    simp only [emb]; push_cast; ring
  have e₂ : (emb lo u).2 - (emb lo v).2 = ((u.2 - v.2 : ℤ) : ZMod R) := by
    simp only [emb]; push_cast; ring
  unfold siteDist dist1
  rw [e₁, e₂, natAbs_valMinAbs_intCast _ h₁, natAbs_valMinAbs_intCast _ h₂]

/-- Every site is an offset from `emb lo a`, at its graph distance. -/
theorem exists_offset {R : ℕ} [NeZero R] (lo x : Site R R) (a : ℤ × ℤ) :
    ∃ u : ℤ × ℤ, x = emb lo u ∧ dist1 u a = siteDist x (emb lo a) := by
  refine ⟨(a.1 + (x.1 - (emb lo a).1).valMinAbs, a.2 + (x.2 - (emb lo a).2).valMinAbs),
    ?_, ?_⟩
  · refine Prod.ext ?_ ?_ <;>
      · simp only [emb, Int.cast_add, ZMod.coe_valMinAbs]
        ring
  · simp [dist1, siteDist]

/-- The offsets within distance `s` of the pattern. -/
def near {l : ℕ} (P : Pat l) (s : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(s : ℤ)) (P.L.1 + s) ×ˢ Finset.Icc (-(s : ℤ)) (P.L.2 + s)).filter
    fun u => ∃ a ∈ P.A, dist1 u a ≤ s

theorem mem_near {l s : ℕ} {P : Pat l} {u : ℤ × ℤ} :
    u ∈ near P s ↔ ∃ a ∈ P.A, dist1 u a ≤ s := by
  unfold near
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨a, ha, hd⟩ := h
  have := P.mem a ha
  unfold dist1 at hd
  omega

theorem near_inWin {l s : ℕ} {P : Pat l} {u : ℤ × ℤ} (hu : u ∈ near P s) {W : ℤ}
    (hW : (s : ℤ) ≤ W) : inWin W P.L u := by
  obtain ⟨a, ha, hd⟩ := mem_near.1 hu
  have := P.mem a ha
  unfold dist1 at hd
  unfold inWin
  omega

theorem subset_near {l : ℕ} (P : Pat l) (s : ℕ) : P.A ⊆ near P s := fun a ha =>
  mem_near.2 ⟨a, ha, by simp [dist1]⟩

/-- The size condition: the torus is much larger than the scales. -/
def Big (s l R : ℕ) : Prop := 400 * (s + l + 1) + 100 ≤ R

theorem big_of {s l R : ℕ} (h : 100 * (4 * (s + l + 1) + 1) ≤ R) : Big s l R := by
  unfold Big
  omega

theorem neighbourhood_emb {R : ℕ} [NeZero R] {s l t : ℕ} (hR : Big s l R) (P : Pat l)
    (lo : Site R R) (ht : t ≤ 4 * (s + l + 1)) :
    neighbourhood (P.A.image (emb lo)) t = (near P t).image (emb lo) := by
  unfold Big at hR
  ext x
  simp only [neighbourhood, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨y, ⟨a, ha, rfl⟩, hd⟩
    obtain ⟨u, rfl, hu⟩ := exists_offset lo x a
    exact ⟨u, mem_near.2 ⟨a, ha, hu ▸ hd⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨a, ha, hd⟩ := mem_near.1 hu
    refine ⟨emb lo a, ⟨a, ha, rfl⟩, ?_⟩
    unfold dist1 at hd
    rw [siteDist_emb lo u a (by omega) (by omega)]
    exact hd

/-- Offsets in the widened box, with width `s + 1`, are within `4 (s + l + 1)` of the set. -/
theorem emb_mem_neighbourhood {R : ℕ} [NeZero R] {s l : ℕ} (hR : Big s l R) (P : Pat l)
    (lo : Site R R) {u : ℤ × ℤ} (hu : inWin (s + 1) P.L u) :
    emb lo u ∈ neighbourhood (P.A.image (emb lo)) (4 * (s + l + 1)) := by
  rw [neighbourhood_emb hR P lo le_rfl]
  refine Finset.mem_image_of_mem _ (mem_near.2 ?_)
  obtain ⟨a, ha, h⟩ := P.lo₁
  have := P.mem a ha
  have := P.le₁
  have := P.le₂
  unfold inWin at hu
  refine ⟨a, ha, ?_⟩
  unfold dist1
  omega

/-- Membership in the set is membership of the offset in the pattern. -/
theorem emb_mem_image {R : ℕ} {s l : ℕ} (hR : Big s l R) (P : Pat l) (lo : Site R R)
    {u : ℤ × ℤ} (hu : inWin (s + 1) P.L u) : emb lo u ∈ P.A.image (emb lo) ↔ u ∈ P.A := by
  refine ⟨fun h => ?_, Finset.mem_image_of_mem _⟩
  obtain ⟨a, ha, e⟩ := Finset.mem_image.1 h
  have := P.mem a ha
  have := P.le₁
  have := P.le₂
  unfold inWin at hu
  unfold Big at hR
  rwa [← emb_inj e (by omega) (by omega)]

theorem card_image_emb {R : ℕ} {s l : ℕ} (hR : Big s l R) (P : Pat l) (lo : Site R R) :
    (P.A.image (emb lo)).card = P.A.card := by
  refine Finset.card_image_of_injOn fun a ha b hb e => ?_
  have := P.mem a ha
  have := P.mem b hb
  have := P.le₁
  have := P.le₂
  unfold Big at hR
  exact emb_inj e (by omega) (by omega)

/-- The set is described by a pattern. -/
def Good {R : ℕ} (l : ℕ) (A : Finset (Site R R)) : Prop :=
  ∃ lo : Site R R, ∃ P : Pat l, A = P.A.image (emb lo)

theorem Good.nonempty {R l : ℕ} {A : Finset (Site R R)} (h : Good l A) : A.Nonempty := by
  obtain ⟨lo, P, rfl⟩ := h
  exact P.nonempty.image _

theorem pat_unique {R : ℕ} {s l : ℕ} (hR : Big s l R) {P Q : Pat l} {lo lo' : Site R R}
    (h : P.A.image (emb lo) = Q.A.image (emb lo')) : lo = lo' ∧ P = Q := by
  unfold Big at hR
  have key : ∀ (P Q : Pat l) (lo lo' : Site R R),
      P.A.image (emb lo) = Q.A.image (emb lo') → ∀ a ∈ P.A, ∃ b ∈ Q.A, emb lo a = emb lo' b := by
    intro P Q lo lo' h a ha
    have : emb lo a ∈ Q.A.image (emb lo') := h ▸ Finset.mem_image_of_mem _ ha
    obtain ⟨b, hb, e⟩ := Finset.mem_image.1 this
    exact ⟨b, hb, e.symm⟩
  have h1 : lo.1 = lo'.1 := by
    obtain ⟨a, ha, ha0⟩ := P.lo₁
    obtain ⟨b, hb, e⟩ := key P Q lo lo' h a ha
    obtain ⟨b', hb', hb0⟩ := Q.lo₁
    obtain ⟨a', ha', e'⟩ := key Q P lo' lo h.symm b' hb'
    have f := congrArg Prod.fst e
    have f' := congrArg Prod.fst e'
    simp only [emb, ha0, hb0, Int.cast_zero, add_zero] at f f'
    have := Q.mem b hb
    have := P.mem a' ha'
    have := P.le₁
    have := Q.le₁
    have z : ((a'.1 + b.1 : ℤ) : ZMod R) = 0 := by
      push_cast
      linear_combination -f - f'
    have := intCast_eq_zero_of_small z (by omega)
    have hb1 : b.1 = 0 := by omega
    rw [f, hb1, Int.cast_zero, add_zero]
  have h2 : lo.2 = lo'.2 := by
    obtain ⟨a, ha, ha0⟩ := P.lo₂
    obtain ⟨b, hb, e⟩ := key P Q lo lo' h a ha
    obtain ⟨b', hb', hb0⟩ := Q.lo₂
    obtain ⟨a', ha', e'⟩ := key Q P lo' lo h.symm b' hb'
    have f := congrArg Prod.snd e
    have f' := congrArg Prod.snd e'
    simp only [emb, ha0, hb0, Int.cast_zero, add_zero] at f f'
    have := Q.mem b hb
    have := P.mem a' ha'
    have := P.le₂
    have := Q.le₂
    have z : ((a'.2 + b.2 : ℤ) : ZMod R) = 0 := by
      push_cast
      linear_combination -f - f'
    have := intCast_eq_zero_of_small z (by omega)
    have hb1 : b.2 = 0 := by omega
    rw [f, hb1, Int.cast_zero, add_zero]
  have hlo : lo = lo' := Prod.ext h1 h2
  subst hlo
  have sub : ∀ (P Q : Pat l), P.A.image (emb lo) = Q.A.image (emb lo) → P.A ⊆ Q.A := by
    intro P Q h a ha
    obtain ⟨b, hb, e⟩ := key P Q lo lo h a ha
    have := P.mem a ha
    have := Q.mem b hb
    have := P.le₁
    have := P.le₂
    have := Q.le₁
    have := Q.le₂
    rwa [emb_inj e (by omega) (by omega)]
  have hA : P.A = Q.A := (sub P Q h).antisymm (sub Q P h.symm)
  refine ⟨rfl, Pat.ext' (Prod.ext ?_ ?_) hA⟩
  · obtain ⟨a, ha, e⟩ := P.hi₁
    obtain ⟨b, hb, e'⟩ := Q.hi₁
    have := Q.mem a (hA ▸ ha)
    have := P.mem b (hA ▸ hb)
    omega
  · obtain ⟨a, ha, e⟩ := P.hi₂
    obtain ⟨b, hb, e'⟩ := Q.hi₂
    have := Q.mem a (hA ▸ ha)
    have := P.mem b (hA ▸ hb)
    omega

theorem good_of_subset_ball {R : ℕ} [NeZero R] {l : ℕ} {A : Finset (Site R R)} {y : Site R R}
    (hA : A ⊆ ball y l) (hne : A.Nonempty) : Good l A := by
  classical
  let c : Site R R := y - ((l : ZMod R), (l : ZMod R))
  let V : Finset (ℤ × ℤ) :=
    (Finset.Icc (0 : ℤ) (2 * l) ×ˢ Finset.Icc (0 : ℤ) (2 * l)).filter fun u => emb c u ∈ A
  have hVmem : ∀ u ∈ V, (0 ≤ u.1 ∧ u.1 ≤ 2 * l) ∧ (0 ≤ u.2 ∧ u.2 ≤ 2 * l) ∧ emb c u ∈ A := by
    intro u hu
    simp only [V, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hu
    exact ⟨hu.1.1, hu.1.2, hu.2⟩
  have hV : ∀ x ∈ A, ∃ u ∈ V, emb c u = x := by
    intro x hx
    have := hA hx
    simp only [ball, square, Finset.mem_image, Finset.mem_product, Finset.mem_range,
      Prod.exists] at this
    obtain ⟨a, b, ⟨ha, hb⟩, e⟩ := this
    have e' : emb c ((a : ℤ), (b : ℤ)) = x := by
      rw [← e]
      simp [emb, c, Prod.ext_iff]
    refine ⟨((a : ℤ), (b : ℤ)), ?_, e'⟩
    simp only [V, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨by omega, e' ▸ hx⟩
  have hVne : V.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨u, hu, _⟩ := hV x hx
    exact ⟨u, hu⟩
  have h1 : (V.image Prod.fst).Nonempty := hVne.image _
  have h2 : (V.image Prod.snd).Nonempty := hVne.image _
  let m : ℤ × ℤ := ((V.image Prod.fst).min' h1, (V.image Prod.snd).min' h2)
  let M : ℤ × ℤ := ((V.image Prod.fst).max' h1, (V.image Prod.snd).max' h2)
  obtain ⟨u₁, hu₁, e₁⟩ := Finset.mem_image.1 ((V.image Prod.fst).min'_mem h1)
  obtain ⟨u₂, hu₂, e₂⟩ := Finset.mem_image.1 ((V.image Prod.fst).max'_mem h1)
  obtain ⟨u₃, hu₃, e₃⟩ := Finset.mem_image.1 ((V.image Prod.snd).min'_mem h2)
  obtain ⟨u₄, hu₄, e₄⟩ := Finset.mem_image.1 ((V.image Prod.snd).max'_mem h2)
  have hbd : ∀ u ∈ V, m.1 ≤ u.1 ∧ u.1 ≤ M.1 ∧ m.2 ≤ u.2 ∧ u.2 ≤ M.2 := fun u hu =>
    ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem _ hu),
      Finset.le_max' _ _ (Finset.mem_image_of_mem _ hu),
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ hu),
      Finset.le_max' _ _ (Finset.mem_image_of_mem _ hu)⟩
  let P : Pat l :=
    { L := M - m
      A := V.image fun u => u - m
      le₁ := by
        have a := (hVmem _ hu₂).1.2
        have b := (hVmem _ hu₁).1.1
        simp only [Prod.fst_sub, M, m]
        omega
      le₂ := by
        have a := (hVmem _ hu₄).2.1.2
        have b := (hVmem _ hu₃).2.1.1
        simp only [Prod.snd_sub, M, m]
        omega
      mem := by
        intro a ha
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ha
        have := hbd u hu
        simp only [Prod.fst_sub, Prod.snd_sub]
        omega
      lo₁ := ⟨_, Finset.mem_image_of_mem _ hu₁, by simp only [Prod.fst_sub, m]; omega⟩
      hi₁ := ⟨_, Finset.mem_image_of_mem _ hu₂, by simp only [Prod.fst_sub, m, M]; omega⟩
      lo₂ := ⟨_, Finset.mem_image_of_mem _ hu₃, by simp only [Prod.snd_sub, m]; omega⟩
      hi₂ := ⟨_, Finset.mem_image_of_mem _ hu₄, by simp only [Prod.snd_sub, m, M]; omega⟩ }
  have hshift : ∀ u : ℤ × ℤ, emb (emb c m) (u - m) = emb c u := by
    intro u
    refine Prod.ext ?_ ?_ <;>
      · simp only [emb, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
        ring
  refine ⟨emb c m, P, ?_⟩
  ext x
  simp only [P, Finset.mem_image]
  constructor
  · intro hx
    obtain ⟨u, hu, e⟩ := hV x hx
    exact ⟨u - m, ⟨u, hu, rfl⟩, by rw [hshift, e]⟩
  · rintro ⟨a, ⟨u, hu, rfl⟩, e⟩
    rw [hshift] at e
    exact e ▸ (hVmem u hu).2.2

end SigmaModel.CompactLocalIncrement
