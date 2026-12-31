module

public import YMFlow.M3.Proofs.Retained.LRing

/-!
# x.retained, stage C3: blocks

`em i j A`: the matrix `A` placed at the labels `i(α) × j(β)` of a larger set of labels, zero elsewhere. Products, transposes, traces and bounds
of blocks.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow.Lib.Ward

variable {Ω α β γ : Type} {w : Ω → ℝ} {i : α → Ω} {j : β → Ω} {k : γ → Ω}

/-- A matrix as a block. -/
def em (i : α → Ω) (j : β → Ω) (A : α → β → T3) : Ω → Ω → T3 :=
  fun a b => Function.extend (Prod.map i j) (fun p : α × β => A p.1 p.2) 0 (a, b)

theorem em_at (hi : Function.Injective i) (hj : Function.Injective j) (A : α → β → T3) (a : α) (b : β) : em i j A (i a) (j b) = A a b :=
  (hi.prodMap hj).extend_apply (fun p : α × β => A p.1 p.2) 0 (a, b)

theorem em_off (A : α → β → T3) {a b : Ω} (h : (∀ x, i x ≠ a) ∨ ∀ y, j y ≠ b) : em i j A a b = 0 := by
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨⟨x, y⟩, e⟩
  exact h.elim (fun q => q x (Prod.mk.inj e).1) fun q => q y (Prod.mk.inj e).2

/-- A property of all entries of a block. -/
theorem em_ind (hi : Function.Injective i) (hj : Function.Injective j) {P : Ω → Ω → Prop} (h1 : ∀ a b, P (i a) (j b))
    (h0 : ∀ a b, ((∀ x, i x ≠ a) ∨ ∀ y, j y ≠ b) → P a b) (a b : Ω) : P a b := by
  have := hi; have := hj
  by_cases ha : ∃ x, i x = a
  · by_cases hb : ∃ y, j y = b
    · obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := hb
      exact h1 x y
    · exact h0 a b (.inr fun y e => hb ⟨y, e⟩)
  · exact h0 a b (.inl fun x e => ha ⟨x, e⟩)

variable (hi : Function.Injective i) (hj : Function.Injective j) (hk : Function.Injective k)

include hi hj in
theorem em_tp (A : α → β → T3) : tp (em i j A) = em j i (tp A) := by
  funext b a
  refine em_ind hi hj (P := fun a b => em i j A a b = em j i (tp A) b a) (fun a b => ?_) (fun a b h => ?_) a b
  · rw [em_at hi hj, em_at hj hi]; rfl
  · rw [em_off A h, em_off (tp A) h.symm]

include hi hj in
theorem em_add (A B : α → β → T3) (a b : Ω) : em i j A a b + em i j B a b = em i j (fun a b => A a b + B a b) a b := by
  refine em_ind hi hj (P := fun a b => em i j A a b + em i j B a b = em i j (fun a b => A a b + B a b) a b) (fun a b => ?_) (fun a b h => ?_) a b
  · simp only [em_at hi hj]
  · simp only [em_off _ h, add_zero]

include hi hj in
theorem em_neg (A : α → β → T3) (a b : Ω) : -em i j A a b = em i j (fun a b => -A a b) a b := by
  refine em_ind hi hj (P := fun a b => -em i j A a b = em i j (fun a b => -A a b) a b) (fun a b => ?_) (fun a b h => ?_) a b
  · simp only [em_at hi hj]
  · simp only [em_off _ h, neg_zero]

include hi hj hk in
/-- **The product of two blocks.** -/
theorem em_mm (A : α → β → T3) (B : β → γ → T3) : mm (em i j A) (em j k B) = em i k (mm A B) := by
  funext a c
  refine em_ind hi hk (P := fun a c => mm (em i j A) (em j k B) a c = em i k (mm A B) a c) (fun a c => ?_) (fun a c h => ?_) a c
  · rw [em_at hi hk]
    have e := hj.tsum_eq (f := fun b => em i j A (i a) b * em j k B b (k c)) fun b hb => by
      by_contra hn
      exact hb ((congrArg (· * _) (em_off A (.inr fun y e => hn ⟨y, e⟩))).trans (zero_mul _))
    refine e.symm.trans (tsum_congr fun b => ?_)
    simp only [em_at hi hj, em_at hj hk]
  · rw [em_off _ h]
    refine (tsum_congr fun b => ?_).trans tsum_zero
    rcases h with h | h
    · rw [em_off A (.inl h), zero_mul]
    · rw [em_off B (.inr h), mul_zero]

include hi in
theorem em_tr (A : α → α → T3) : tr (em i i A) = tr A := by
  unfold tr
  have e := hi.tsum_eq (f := fun b => em i i A b b) fun b hb => by
    by_contra hn
    exact hb (em_off A (.inr fun y e => hn ⟨y, e⟩))
  exact e.symm.trans (tsum_congr fun b => em_at hi hi A b b)

include hi hj in
theorem em_gd (hw : IsWt w) {A : α → β → T3} (h : GD (fun a => w (i a)) (fun b => w (j b)) A) : GD w w (em i j A) := fun K => by
  obtain ⟨m, C, hC, h1⟩ := h K
  refine ⟨m, C, hC, em_ind hi hj (fun a b => ?_) fun a b h => ?_⟩
  · rw [em_at hi hj]; exact h1 a b
  · rw [em_off A h, n3_zero, zero_mul]; exact mul_nonneg hC (hw.pow_pos a m).le

include hi hj in
theorem em_ll (hw : IsWt w) {A : α → β → T3} (h : LL (fun a => w (i a)) (fun b => w (j b)) A) : LL w w (em i j A) :=
  ⟨em_gd hi hj hw h.1, by
    have e := em_gd hj hi hw (A := tp A) h.2
    rwa [← em_tp hi hj] at e⟩

include hi hj in
theorem em_dd {A : α → β → T3} (h : DD (fun a => w (i a)) (fun b => w (j b)) A) : DD w w (em i j A) := fun K => by
  obtain ⟨C, hC, h1⟩ := h K
  refine ⟨C, hC, em_ind hi hj (fun a b => ?_) fun a b h => ?_⟩
  · rw [em_at hi hj]; exact h1 a b
  · rw [em_off A h, n3_zero, zero_mul]; exact hC

/-- Weights on a disjoint union. -/
theorem wt_sum {w : α → ℝ} {v : β → ℝ} (hw : IsWt w) (hv : IsWt v) : IsWt (Sum.elim w v) := by
  refine ⟨?_, ?_⟩
  · rintro (a | b)
    · exact hw.one_le a
    · exact hv.one_le b
  · exact (HasSum.sum (f := fun p : α ⊕ β => (Sum.elim w v p ^ 6)⁻¹) hw.summ.hasSum hv.summ.hasSum).summable

/-! ## Blocks in the ring -/

variable [hw : LK.Wt w]

/-- A block as an element of the ring. -/
def bl (hi : Function.Injective i) (hj : Function.Injective j) (A : α → β → T3) (hA : LL (fun a => w (i a)) (fun b => w (j b)) A) : LK w :=
  ⟨em i j A, em_ll hi hj hw.ok hA⟩

variable {A B : α → β → T3} {hA : LL (fun a => w (i a)) (fun b => w (j b)) A} {hB : LL (fun a => w (i a)) (fun b => w (j b)) B}

theorem bl_congr (e : A = B) : bl hi hj A hA = bl hi hj B hB := by subst e; rfl

theorem bl_add {D : α → β → T3} {hD : LL (fun a => w (i a)) (fun b => w (j b)) D} (e : ∀ a b, A a b + B a b = D a b) :
    bl hi hj A hA + bl hi hj B hB = bl hi hj D hD := LK.ext fun a b => by
  rw [LK.add_val]
  refine (em_add hi hj A B a b).trans ?_
  rw [show (fun a b => A a b + B a b) = D from funext fun a => funext fun b => e a b]; rfl

theorem bl_neg {D : α → β → T3} {hD : LL (fun a => w (i a)) (fun b => w (j b)) D} (e : ∀ a b, -A a b = D a b) :
    -bl hi hj A hA = bl hi hj D hD := LK.ext fun a b => by
  rw [LK.neg_val]
  refine (em_neg hi hj A a b).trans ?_
  rw [show (fun a b => -A a b) = D from funext fun a => funext fun b => e a b]; rfl

theorem bl_mul {C : β → γ → T3} {hC : LL (fun a => w (j a)) (fun b => w (k b)) C} {D : α → γ → T3}
    {hD : LL (fun a => w (i a)) (fun b => w (k b)) D} (e : mm A C = D) : bl hi hj A hA * bl hj hk C hC = bl hi hk D hD := by
  subst e; exact Subtype.ext (em_mm hi hj hk A C)

theorem bl_st {D : β → α → T3} {hD : LL (fun a => w (j a)) (fun b => w (i b)) D} (e : tp A = D) :
    (LK.trR w).st (bl hi hj A hA) = bl hj hi D hD := by
  subst e; exact Subtype.ext (em_tp hi hj A)

theorem bl_mem (h : DD (fun a => w (i a)) (fun b => w (j b)) A) : bl hi hj A hA ∈ (LK.trR w).I := em_dd hi hj h

theorem bl_tr {D : α → α → T3} {hD : LL (fun a => w (i a)) (fun b => w (i b)) D} : (LK.trR w).tr (bl hi hi D hD) = tr D := em_tr hi D

end YMFlow.M3.Proofs.Retained
