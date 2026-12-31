module

public import SigmaModel.Proofs.Gap.CutFamily.Rectangle
import SigmaModel.Proofs.Gap.RatioUpgrade.RectangleGeometry

/-! # Cyclic trial collars and expanded strip rectangles (P2:L6072–6076). -/

public section

namespace SigmaModel.GapOverlapStrip

open Gap GapCutFamily

variable {w : ℕ}

/-- A box with normal interval starting at `l` and transverse interval starting at `a`. -/
noncomputable def box (D : Rectangle w) (axis : Bool) (l a b n : ℕ) : Rectangle w :=
  (D.slice axis l b).slice (!axis) a n

theorem mem_box (D : Rectangle w) (axis : Bool) (l a b n : ℕ) (x : Site w w) :
    x ∈ (box D axis l a b n).sites ↔
      ∃ s t : ℕ, l ≤ s ∧ s < l+b ∧ a ≤ t ∧ t < a+n ∧
        x = D.origin + axisPoint axis s t := by
  rw [box, mem_sites_axis _ axis]
  have h₁ : ((D.slice axis l b).slice (!axis) a n).axisLength axis = b := by
    cases axis <;> simp [Rectangle.slice, Rectangle.axisLength]
  rw [h₁, slice_axisLength, slice_origin, slice_origin, axisPoint_not]
  simp only [add_assoc, axisPoint_add, add_zero, zero_add]
  constructor
  · rintro ⟨s, hs, t, ht, rfl⟩
    exact ⟨l+s, a+t, by omega, by omega, by omega, by omega, rfl⟩
  · rintro ⟨s, t, hs, hs', ht, ht', rfl⟩
    exact ⟨s-l, by omega, t-a, by omega, by congr 2 <;> omega⟩

theorem box_axisLength (D : Rectangle w) (axis : Bool) (l a b n : ℕ) :
    (box D axis l a b n).axisLength axis = b := by
  cases axis <;> simp [box, Rectangle.slice, Rectangle.axisLength]

theorem box_axisLength_not (D : Rectangle w) (axis : Bool) (l a b n : ℕ) :
    (box D axis l a b n).axisLength (!axis) = n := slice_axisLength _ _ _ _

theorem box_expand (D : Rectangle w) (axis : Bool) {l a b n r : ℕ}
    (hl : r ≤ l) (ha : r ≤ a) :
    (box D axis l a b n).expand r = box D axis (l-r) (a-r) (b+2*r) (n+2*r) := by
  cases D
  cases axis <;>
    simp [box, Rectangle.slice, Rectangle.expand, Nat.cast_sub hl, Nat.cast_sub ha] <;>
    ext <;> simp <;> abel

/-- Trial data with a lift anchored at the first collar in the cyclic case. -/
structure Trial (w : ℕ) where
  rect : Rectangle w
  axis : Bool
  k : ℕ
  k' : ℕ
  B : ℕ
  legal : rect.trialLegal axis k k' (2*B+1)

namespace Trial

variable (G : Trial w)

abbrev N : ℕ := G.rect.axisLength G.axis
abbrev h : ℕ := G.rect.axisLength (!G.axis)

def anchor : ℕ := if G.N = w then G.k else 0

@[expose] def start (second : Bool) : ℕ := if second then G.k' else G.k

@[expose] def active (second : Bool) : Prop := second = false ∨ G.N = w

def collar (second : Bool) : Finset (Site w w) :=
  (G.rect.slice G.axis (G.start second) (2*G.B+1)).sites

@[expose] def prescribed [NeZero w] (orientation : Bool) : Finset (Site w w) :=
  let ends := G.rect.trialEnds G.axis G.k G.k' (2*G.B+1)
  (Finset.univ \ G.rect.sites) ∪ if orientation then ends.1 else ends.2

theorem lengths :
    1 ≤ G.h ∧ G.h ≤ G.N ∧ G.N = G.rect.longest ∧ G.N ≤ w := by
  have hv := G.legal.1.1
  have hn := G.legal.2.1
  have hh : 1 ≤ G.h ∧ G.h ≤ G.rect.longest := by
    cases ha : G.axis <;> simp [h, ha, Rectangle.axisLength, Rectangle.longest]
    · exact hv.1
    · exact hv.2.1
  exact ⟨hh.1, hh.2.trans_eq hn.symm, hn, hn.trans_le hv.2.2⟩

theorem active_bounds {second : Bool} (hs : G.active second) :
    G.anchor ≤ G.start second ∧ G.start second + (2*G.B+1) ≤ G.anchor+w := by
  have h := G.legal.2.2.2
  change (if G.N = w then _ else _) at h
  by_cases hw : G.N = w
  · rw [ite_eq_left hw] at h
    change G.rect.axisLength G.axis = w at hw
    cases second <;> simp [anchor, start, hw] <;> omega
  · rw [ite_eq_right hw] at h
    have : second = false := hs.resolve_right hw
    simp [this, anchor, start, hw]
    have hn := G.lengths.2.2.2
    change G.rect.axisLength G.axis ≤ w at hn
    omega

theorem mem_collar {second : Bool} {x : Site w w} :
    x ∈ G.collar second ↔ ∃ s t : ℕ, G.start second ≤ s ∧
      s < G.start second + (2*G.B+1) ∧ t < G.h ∧
      x = G.rect.origin + axisPoint G.axis s t := by
  rw [collar, mem_slice_sites]
  constructor
  · rintro ⟨s, hs, t, ht, rfl⟩
    exact ⟨_, t, by omega, by omega, ht, rfl⟩
  · rintro ⟨s, t, hlo, hup, ht, rfl⟩
    exact ⟨s-G.start second, by omega, t, ht, by congr 2; omega⟩

private theorem axis_cast_eq {axis : Bool} {s t s' t' : ℕ}
    (he : (axisPoint axis s t : Site w w) = axisPoint axis s' t') :
    (s : ZMod w) = s' ∧ (t : ZMod w) = t' := by
  cases axis
  · exact ⟨congrArg Prod.snd he, congrArg Prod.fst he⟩
  · exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩

private theorem nat_eq_of_cast_eq_in_range {a s t : ℕ}
    (hs : a ≤ s) (hs' : s < a+w) (ht : a ≤ t) (ht' : t < a+w)
    (he : (s : ZMod w) = t) : s = t := by
  have hcast : ((s-a : ℕ) : ZMod w) = (t-a : ℕ) := by
    rw [Nat.cast_sub hs, Nat.cast_sub ht, he]
  have hv := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  omega

theorem normal_eq {s t s' t' : ℕ} (hs : G.anchor ≤ s) (hs' : s < G.anchor+w)
    (ht : G.anchor ≤ s') (ht' : s' < G.anchor+w)
    (he : G.rect.origin + axisPoint G.axis s t =
      G.rect.origin + axisPoint G.axis s' t') : s = s' :=
  nat_eq_of_cast_eq_in_range hs hs' ht ht' (axis_cast_eq (add_left_cancel he)).1

theorem transverse_eq {s t s' t' : ℕ} (ht : t < G.h) (ht' : t' < G.h)
    (he : G.rect.origin + axisPoint G.axis s t =
      G.rect.origin + axisPoint G.axis s' t') : t = t' := by
  have hh := G.lengths.2.1.trans G.lengths.2.2.2
  exact nat_eq_of_cast_eq_in_range (a := 0) (by omega) (by omega) (by omega) (by omega)
    (axis_cast_eq (add_left_cancel he)).2

theorem box_subset_collar {second : Bool} {l a b n : ℕ}
    (hl : G.start second ≤ l) (hb : l+b ≤ G.start second+(2*G.B+1))
    (hn : a+n ≤ G.h) : (box G.rect G.axis l a b n).sites ⊆ G.collar second := by
  intro x hx
  obtain ⟨s,t,hs,hs',ht,ht',he⟩ := (mem_box ..).mp hx
  exact G.mem_collar.mpr ⟨s,t,by omega,by omega,by omega,he⟩

variable [NeZero w]

theorem collar_subset {second : Bool} (hs : G.active second) : G.collar second ⊆ G.rect.sites := by
  intro x hx
  obtain ⟨s,t,hlo,hup,ht,rfl⟩ := G.mem_collar.mp hx
  apply (mem_sites_axis _ G.axis _).mpr
  by_cases hw : G.N = w
  · refine ⟨s % w, (Nat.mod_lt s (NeZero.pos w)).trans_eq hw.symm, t, ht, ?_⟩
    cases ha : G.axis <;> simp [axisPoint, ZMod.natCast_mod]
  · have h := G.legal.2.2.2
    change (if G.N = w then _ else _) at h
    rw [ite_eq_right hw] at h
    have hfirst : second = false := hs.resolve_right hw
    simp only [start, hfirst, Bool.false_eq_true, ↓reduceIte] at hup
    exact ⟨s, by omega, t, ht, rfl⟩

omit [NeZero w] in
theorem collars_disjoint (hw : G.N = w) : Disjoint (G.collar false) (G.collar true) := by
  have h := G.legal.2.2.2
  change (if G.N = w then _ else _) at h
  rw [ite_eq_left hw] at h
  have hb := G.active_bounds (second := false) (Or.inl rfl)
  have hb' := G.active_bounds (second := true) (Or.inr hw)
  refine Finset.disjoint_left.mpr fun x hx hx' => ?_
  obtain ⟨s,t,hs,hs',_,he⟩ := G.mem_collar.mp hx
  obtain ⟨s',t',ht,ht',_,he'⟩ := G.mem_collar.mp hx'
  have hsEq := G.normal_eq (hb.1.trans hs) (hs'.trans_le hb.2) (hb'.1.trans ht)
    (ht'.trans_le hb'.2) (he.symm.trans he')
  simp [start] at hs' ht
  omega

theorem collar_disjoint_prescribed {second : Bool} (hs : G.active second) (orientation : Bool) :
    Disjoint (G.collar second) (G.prescribed orientation) := by
  refine Finset.disjoint_left.mpr fun x hx hx' => ?_
  obtain hx' | hx' := Finset.mem_union.mp hx'
  · exact (Finset.mem_sdiff.mp hx').2 (G.collar_subset hs hx)
  obtain ⟨s,t,hlo,hup,_,he⟩ := G.mem_collar.mp hx
  have hb := G.active_bounds hs
  have h := G.legal.2.2.2
  change (if G.N = w then _ else _) at h
  have hN := G.lengths.2.2.2
  change G.rect.axisLength G.axis ≤ w at hN
  by_cases hw : G.N = w
  · rw [ite_eq_left hw] at h
    have hw' : G.rect.axisLength G.axis = w := hw
    simp only [Rectangle.trialEnds, hw', ite_true] at hx'
    cases orientation <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx'
    all_goals
      obtain ⟨s',hs',t',_,he'⟩ := (mem_slice_sites _ _ _ _ x).mp hx'
      have heq := G.normal_eq (hb.1.trans hlo) (hup.trans_le hb.2)
        (by simp [anchor, hw]; omega) (by simp [anchor, hw]; omega) (he.symm.trans he')
      cases second <;> simp [start] at hlo hup <;> omega
  · rw [ite_eq_right hw] at h
    have hfirst : second = false := hs.resolve_right hw
    have hw' : G.rect.axisLength G.axis ≠ w := hw
    simp only [Rectangle.trialEnds, Rectangle.ends, ite_eq_right hw'] at hx'
    cases orientation <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx'
    all_goals
      obtain ⟨s',hs',t',_,he'⟩ := (mem_slice_sites _ _ _ _ x).mp hx'
      have heq := G.normal_eq (hb.1.trans hlo) (hup.trans_le hb.2)
        (by simp [anchor, hw]) (by simp [anchor, hw]; omega) (he.symm.trans he')
      simp [start, hfirst] at hlo hup
      omega

end Trial

end SigmaModel.GapOverlapStrip
