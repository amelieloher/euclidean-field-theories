module

public import YMFlow.M3.Proofs.Generator.Ring
public import YMFlow.Lib.Misc.PI1
public import YMFlow.Lib.Ward.Ward09
public import YMFlow.Lib.Ward.Ward12
public import YMFlow.Paper.Defs.AppBLat
public import Mathlib.Data.Finite.Sigma
public import YMFlow.Lib.Ward.XQ1

/-!
# l.generator, helper: the five spaces of labels in one ring

The labels of the joint links, the fine and the coarse links, the fine and the coarse points are put into one type
`LabT N` with one weight; a kernel between two of the spaces is a block of a matrix on `LabT N`. So the products of
the kernels are products in the ring `Om`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.Lib.Ward

variable {N b : ℕ}

/-- The labels of the five spaces. -/
abbrev LabT (N : ℕ) : Type := Σ κ : JSpace, κ.Ty × LieIdx N

instance : DecidableEq (LabT N) := Classical.decEq _

/-- The weight of a label. -/
def wL (N b : ℕ) (p : LabT N) : ℝ := wS (p.1.sites b) p.2

instance : Finite JSpace := Finite.of_surjective
  (fun i : Fin 5 => (![.joint, .fineL, .coarseL, .fineP, .coarseP] i : JSpace)) fun κ => by
    cases κ
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]

instance wt_lab [hb : Fact (1 ≤ b)] : Fact (IsWt (wL N b)) := ⟨⟨fun p => (YMFlow.Lib.Ward.isWt_sites hb.1 p.1).one_le p.2, by
  refine (summable_sigma_of_nonneg fun p => ?_).2 ⟨fun κ => (YMFlow.Lib.Ward.isWt_sites hb.1 κ).summ, Summable.of_finite⟩
  have := (YMFlow.Lib.Ward.isWt_sites (N := N) hb.1 p.1).one_le p.2
  have h0 : 0 < wL N b p := lt_of_lt_of_le one_pos this
  positivity⟩⟩

/-! ## Blocks -/

/-- The matrix with one block. -/
def bl (κ κ' : JSpace) (A : κ.Ty × LieIdx N → κ'.Ty × LieIdx N → T3) : LabT N → LabT N → T3 :=
  fun p q => if h : p.1 = κ ∧ q.1 = κ' then A (h.1 ▸ p.2) (h.2 ▸ q.2) else 0

theorem bl_same (κ κ' : JSpace) (A : κ.Ty × LieIdx N → κ'.Ty × LieIdx N → T3) (p q) :
    bl κ κ' A ⟨κ, p⟩ ⟨κ', q⟩ = A p q := by simp [bl]

theorem bl_l {κ κ' : JSpace} {A : κ.Ty × LieIdx N → κ'.Ty × LieIdx N → T3} {p q} (h : p.1 ≠ κ) :
    bl κ κ' A p q = 0 := dif_neg fun h' => h h'.1

theorem bl_r {κ κ' : JSpace} {A : κ.Ty × LieIdx N → κ'.Ty × LieIdx N → T3} {p q} (h : q.1 ≠ κ') :
    bl κ κ' A p q = 0 := dif_neg fun h' => h h'.2

theorem bl_inj {κ κ' : JSpace} {A B : κ.Ty × LieIdx N → κ'.Ty × LieIdx N → T3} (h : bl κ κ' A = bl κ κ' B) :
    A = B := by
  funext p q
  rw [← bl_same κ κ' A, h, bl_same]

/-- Two matrices on the labels agree if they agree on the blocks. -/
theorem bl_eq {κ κ' : JSpace} {A : κ.Ty × LieIdx N → κ'.Ty × LieIdx N → T3} {M : LabT N → LabT N → T3}
    (h1 : ∀ p q, M ⟨κ, p⟩ ⟨κ', q⟩ = A p q) (h2 : ∀ p q, p.1 ≠ κ → M p q = 0) (h3 : ∀ p q, q.1 ≠ κ' → M p q = 0) :
    M = bl κ κ' A := by
  funext p q
  by_cases hp : p.1 = κ
  · by_cases hq : q.1 = κ'
    · obtain ⟨k, p⟩ := p; obtain ⟨k', q⟩ := q
      obtain rfl : k = κ := hp
      obtain rfl : k' = κ' := hq
      rw [h1, bl_same]
    · rw [h3 _ _ hq, bl_r hq]
  · rw [h2 _ _ hp, bl_l hp]

theorem mm_bl (κ κ' κ'' : JSpace) (A : κ.Ty × LieIdx N → κ'.Ty × LieIdx N → T3)
    (B : κ'.Ty × LieIdx N → κ''.Ty × LieIdx N → T3) : mm (bl κ κ' A) (bl κ' κ'' B) = bl κ κ'' (mm A B) := by
  refine bl_eq (fun p q => ?_) (fun p q h => ?_) (fun p q h => ?_)
  · show (∑' r, bl κ κ' A ⟨κ, p⟩ r * bl κ' κ'' B r ⟨κ'', q⟩) = ∑' r, A p r * B r q
    rw [← (sigma_mk_injective (i := κ')).tsum_eq]
    · exact tsum_congr fun r => by rw [bl_same, bl_same]
    · rintro ⟨k, r⟩ hr
      by_cases hk : k = κ'
      · subst hk; exact ⟨r, rfl⟩
      · exact absurd (show bl κ κ' A ⟨κ, p⟩ ⟨k, r⟩ * _ = 0 by rw [bl_r hk, zero_mul]) hr
  · exact (tsum_congr fun r => by rw [bl_l h, zero_mul]).trans tsum_zero
  · exact (tsum_congr fun r => by rw [bl_r h, mul_zero]).trans tsum_zero

theorem bl_gd {κ κ' : JSpace} {A : κ.Ty × LieIdx N → κ'.Ty × LieIdx N → T3} [hb : Fact (1 ≤ b)]
    (h : GD (wS (κ.sites b)) (wS (κ'.sites b)) A) : GD (wL N b) (wL N b) (bl κ κ' A) := fun K => by
  obtain ⟨m, C, hC, h1⟩ := h K
  refine ⟨m, C, hC, fun p q => ?_⟩
  have h0 := ((wt_lab (N := N) (b := b)).1.pow_pos p m).le
  by_cases hp : p.1 = κ
  · by_cases hq : q.1 = κ'
    · obtain ⟨k, p⟩ := p; obtain ⟨k', q⟩ := q
      obtain rfl : k = κ := hp
      obtain rfl : k' = κ' := hq
      rw [bl_same]; exact h1 p q
    · rw [bl_r hq, n3_zero, zero_mul]; positivity
  · rw [bl_l hp, n3_zero, zero_mul]; positivity

theorem bl_tp {κ κ' : JSpace} (A : κ.Ty × LieIdx N → κ'.Ty × LieIdx N → T3) :
    (fun q p => bl κ κ' A p q) = bl κ' κ (fun q p => A p q) :=
  bl_eq (fun _ _ => bl_same _ _ _ _ _) (fun _ _ h => bl_r h) fun _ _ h => bl_l h

theorem bl_ll {κ κ' : JSpace} {A : κ.Ty × LieIdx N → κ'.Ty × LieIdx N → T3} [hb : Fact (1 ≤ b)]
    (h : LL (wS (κ.sites b)) (wS (κ'.sites b)) A) : LL (wL N b) (wL N b) (bl κ κ' A) :=
  ⟨bl_gd h.1, by rw [bl_tp]; exact bl_gd h.2⟩

theorem bl_gg {κ κ' : JSpace} {A : κ.Ty × LieIdx N → κ'.Ty × LieIdx N → T3} [hb : Fact (1 ≤ b)]
    (h : GG (wS (κ.sites b)) (wS (κ'.sites b)) A) : GG (wL N b) (wL N b) (bl κ κ' A) := by
  obtain ⟨m, C, hC, h1⟩ := h
  refine ⟨m, C, hC, fun p q => ?_⟩
  have h0 := ((wt_lab (N := N) (b := b)).1.pow_pos p m).le
  have h2 := ((wt_lab (N := N) (b := b)).1.pow_pos q m).le
  by_cases hp : p.1 = κ
  · by_cases hq : q.1 = κ'
    · obtain ⟨k, p⟩ := p; obtain ⟨k', q⟩ := q
      obtain rfl : k = κ := hp
      obtain rfl : k' = κ' := hq
      rw [bl_same]; exact h1 p q
    · rw [bl_r hq, n3_zero]; positivity
  · rw [bl_l hp, n3_zero]; positivity

end YMFlow.M3.Proofs.Generator
