module

public import YMFlow.M2.Statements.Heat

/-!
# x.normequiv, `PartLocal`: the variables of M1 and the mixed slots of the torus

A variable of a local polynomial (`LocalVar`: a free fine link or a coarse link, with a colour) is a mixed
slot (`slotOf`); a free slot is a variable (`varOf`, tree links sent anywhere). Values and distances agree.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.NormEquiv

open YMFlow YMFlow.M2

variable {N b : ℕ} {Lc Lf : ℕ+}

/-- The mixed slots of the torus. -/
abbrev Slot (Lc Lf : ℕ+) (N : ℕ) : Type := (Link (Torus Lf) ⊕ Link (Torus Lc)) × LieIdx N

/-- The slot of a variable. -/
def slotOf : LocalVar b Lc Lf N → Slot Lc Lf N
  | .inl p => (Sum.inl p.1.1, p.2)
  | .inr p => (Sum.inr p.1, p.2)

/-- The variable of a slot; a tree link goes to an arbitrary coarse variable of the same colour. -/
def varOf (b : ℕ) (x : Slot Lc Lf N) : LocalVar b Lc Lf N :=
  match x with
  | (Sum.inl e, a) => if he : inTreeT b e then Sum.inr ((0, 0), a) else Sum.inl (⟨e, he⟩, a)
  | (Sum.inr c, a) => Sum.inr (c, a)

/-- A slot is free if it is not a fine link of the tree. -/
@[expose] def SlotFree (b : ℕ) (x : Slot Lc Lf N) : Prop := ∀ e, x.1 = Sum.inl e → ¬ inTreeT b e

theorem slotOf_varOf {x : Slot Lc Lf N} (hx : SlotFree b x) : slotOf (varOf b x) = x := by
  obtain ⟨e | c, a⟩ := x
  · have he := hx e rfl
    simp only [varOf, dif_neg he, slotOf]
  · rfl

/-- The value of a variable is the coordinate of the field at its slot. -/
theorem val_slotOf (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) (v : LocalVar b Lc Lf N) :
    LocalVar.val A B v = inner ℝ (lieBasis N (slotOf v).2) (Sum.elim A B (slotOf v).1) := by
  rcases v with p | p <;> rfl

theorem val_varOf (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) {x : Slot Lc Lf N}
    (hx : SlotFree b x) :
    LocalVar.val A B (varOf b x) = inner ℝ (lieBasis N x.2) (Sum.elim A B x.1) := by
  rw [val_slotOf, slotOf_varOf hx]

private theorem untopD_min_eq (h : (Lf : ℕ) = b * Lc) (𝒴 : Finset (Pt (Torus Lc))) (x : Pt (Torus Lf)) :
    ((𝒴.image fun y => pdist x (coarsePt h y)).min).untopD 0 =
      posDistTo (𝒴.image (coarsePosT b Lf)) x := by
  rcases 𝒴.eq_empty_or_nonempty with h0 | hne
  · subst h0
    simp [posDistTo]
  · have hne' : (𝒴.image fun y => pdist x (coarsePt h y)).Nonempty := hne.image _
    rw [← Finset.coe_min' hne', WithTop.untopD_coe, posDistTo, dif_pos (hne.image _),
      Finset.min'_eq_inf', Finset.inf'_image, Finset.inf'_image]
    rfl

/-- The distance of a variable from `b𝒴` is that of the position of its slot. -/
theorem dist_slotOf (h : (Lf : ℕ) = b * Lc) (𝒴 : Finset (Pt (Torus Lc))) (v : LocalVar b Lc Lf N) :
    LocalVar.dist h 𝒴 v = posDistTo (𝒴.image (coarsePosT b Lf)) (posAllT b Lc Lf (slotOf v).1) := by
  rcases v with p | p
  · exact untopD_min_eq h 𝒴 _
  · exact untopD_min_eq h 𝒴 _

theorem dist_varOf (h : (Lf : ℕ) = b * Lc) (𝒴 : Finset (Pt (Torus Lc))) {x : Slot Lc Lf N}
    (hx : SlotFree b x) :
    LocalVar.dist h 𝒴 (varOf b x) = posDistTo (𝒴.image (coarsePosT b Lf)) (posAllT b Lc Lf x.1) := by
  rw [dist_slotOf, slotOf_varOf hx]

/-- The sup over a finite family equals the sup over a finset with the same elements. -/
theorem univ_sup_eq {α ι : Type} [Fintype ι] (S : Finset α) (v : ι → α) (g : α → ℕ)
    (h1 : ∀ i, v i ∈ S) (h2 : ∀ x ∈ S, ∃ i, v i = x) :
    (Finset.univ.sup fun i => g (v i)) = S.sup g := by
  refine le_antisymm (Finset.sup_le fun i _ => Finset.le_sup (f := g) (h1 i)) (Finset.sup_le fun x hx => ?_)
  obtain ⟨i, rfl⟩ := h2 x hx
  exact Finset.le_sup (f := fun i => g (v i)) (Finset.mem_univ i)

end YMFlow.M2.Proofs.NormEquiv
