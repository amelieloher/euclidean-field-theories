module

public import YMFlow.Lib.Ward.Ward02
public import YMFlow.Lib.Graphs.RAG1
public import YMFlow.M3.Proofs.Graphs.Enum2
public import YMFlow.Lib.Graphs.XQ1
public import YMFlow.Lib.Ward.RV3

/-!
# x.graphs, stage 6c: contractions as products of power series modulo `t³`

`coefProdN_T3`: the coefficients of the products in `T3`. `gs`: the term of a contraction at the labels of the slots. If the vertices and
the lines change by an orthogonal matrix at each label (`rot_sum`), the sum over the colours does not change; `gs_map` is the relabelling
of the graph and `cell_change` the change of the slot which runs over the cell.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow YMFlow.Lib.Ward
open scoped Classical

/-! ## Coefficients of products -/

/-- The variable `t`. -/
def tv : T3 := T3.mk ![0, 1, 0]

theorem tv_pow (s : ℕ) (n : Fin 3) : (tv ^ s) n = if s = n then 1 else 0 := by
  have h2 : tv ^ 2 = T3.mk ![0, 0, 1] := by
    rw [sq]; exact T3.ext3 (by simp [tv]) (by simp [tv]) (by simp [tv])
  have h3 : tv ^ 3 = 0 := by
    rw [pow_succ, h2]; exact T3.ext3 (by simp [tv]) (by simp [tv]) (by simp [tv])
  rcases s with _ | _ | _ | s
  · rw [pow_zero]
    fin_cases n
    · exact T3.one_apply0.trans (by simp)
    · exact T3.one_apply1.trans (by simp)
    · exact T3.one_apply2.trans (by simp)
  · rw [zero_add, pow_one]; fin_cases n <;> simp [tv]
  · rw [show 0 + 1 + 1 = 2 from rfl, h2]; fin_cases n <;> simp
  · rw [show s + 1 + 1 + 1 = 3 + s by ring, pow_add, h3, zero_mul, if_neg (by omega)]; rfl

theorem fsum_apply {ι : Type} (s : Finset ι) (f : ι → T3) (n : Fin 3) : (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n :=
  Finset.sum_apply n s f

theorem one_smul_mul (r r' : ℝ) : (r • (1 : T3)) * (r' • (1 : T3)) = (r * r') • (1 : T3) :=
  T3.ext3 (by simp) (by simp) (by simp)

theorem prod_smul_one {ι : Type} (s : Finset ι) (r : ι → ℝ) : ∏ i ∈ s, (r i • (1 : T3)) = (∏ i ∈ s, r i) • (1 : T3) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.prod_insert hj, ih, one_smul_mul]

/-- The coefficients of a product up to `n` depend on those of the factors up to `n`. -/
theorem prod_low {ι : Type} (s : Finset ι) (f g : ι → T3) (n : Fin 3) (h : ∀ i, ∀ k ≤ n, f i k = g i k) :
    ∀ k ≤ n, (∏ i ∈ s, f i) k = (∏ i ∈ s, g i) k := by
  induction s using Finset.induction_on with
  | empty => exact fun _ _ => rfl
  | insert j s hj ih =>
    intro k hk
    rw [Finset.prod_insert hj, Finset.prod_insert hj, T3.mul_apply, T3.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with hl
    · rw [h j l (hl.trans hk), ih ⟨k - l, by omega⟩ (by
        show (k : ℕ) - l ≤ n
        have : (k : ℕ) ≤ n := hk
        omega)]
    · rfl

/-- **`coefProdN` is the coefficient of the product in `T3`.** -/
theorem coefProdN_T3 {ι : Type} [Fintype ι] (f : ι → ℕ → ℝ) (n : Fin 3) :
    coefProdN f n = (∏ i, T3.mk fun k => f i k) n := by
  set a : ι → T3 := fun i => ∑ k : Fin ((n : ℕ) + 1), (f i k • (1 : T3)) * tv ^ (k : ℕ) with ha
  have h1 : ∀ i, ∀ k ≤ n, (T3.mk fun k => f i k) k = a i k := fun i k hk => by
    have hk' : (k : ℕ) < (n : ℕ) + 1 := Nat.lt_succ_of_le hk
    refine Eq.symm ?_
    show (∑ k : Fin ((n : ℕ) + 1), (f i k • (1 : T3)) * tv ^ (k : ℕ)) k = f i k
    rw [fsum_apply, Finset.sum_eq_single ⟨k, hk'⟩]
    · rw [smul_one_mul_T3, T3.smul_apply, tv_pow, if_pos rfl, mul_one]
    · intro l _ hl
      rw [smul_one_mul_T3, T3.smul_apply, tv_pow, if_neg fun h => hl (Fin.ext h), mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [prod_low Finset.univ _ _ n h1 n le_rfl, ha, Finset.prod_univ_sum, Fintype.piFinset_univ, fsum_apply]
  unfold coefProdN
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.prod_mul_distrib, prod_smul_one, Finset.prod_pow_eq_pow_sum, smul_one_mul_T3, T3.smul_apply, tv_pow]
  split_ifs <;> simp

/-! ## Rotations of the colours -/

section Rot

variable {E I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- Products over blocks of slots. -/
theorem block_rot {J M : Type} [Fintype J] [Fintype M] [DecidableEq J] [DecidableEq M] {A : J → Type} [∀ j, Fintype (A j)]
    [∀ j, DecidableEq (A j)] (Φ : (Σ j, A j) ≃ M) (R : M → I → I → T3)
    (f f' : (j : J) → (A j → I) → T3)
    (h : ∀ j α, f' j α = ∑ β : A j → I, (∏ a, R (Φ ⟨j, a⟩) (β a) (α a)) * f j β) (α : M → I) :
    ∏ j, f' j (fun a => α (Φ ⟨j, a⟩)) = ∑ β : M → I, (∏ s, R s (β s) (α s)) * ∏ j, f j fun a => β (Φ ⟨j, a⟩) := by
  let e : (M → I) ≃ ((j : J) → A j → I) := (Equiv.arrowCongr Φ.symm (Equiv.refl I)).trans (Equiv.piCurry fun _ _ => I)
  have he : ∀ β j a, e β j a = β (Φ ⟨j, a⟩) := fun _ _ _ => rfl
  simp only [h]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, ← e.sum_comp]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.prod_mul_distrib]
  refine congrArg₂ (· * ·) ?_ rfl
  rw [← Φ.prod_comp, Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun a _ => by rw [he]

/-- The sum over the colours of the slots. -/
theorem sum_rot {M : Type} [Fintype M] [DecidableEq M] (R : M → I → I → T3) (hR : ∀ s a b, ∑ c, R s a c * R s b c = if a = b then 1 else 0)
    (V L : (M → I) → T3) :
    ∑ α : M → I, (∑ β : M → I, (∏ s, R s (β s) (α s)) * V β) * (∑ β : M → I, (∏ s, R s (β s) (α s)) * L β) = ∑ β, V β * L β := by
  have h1 : ∀ β γ : M → I, ∑ α : M → I, (∏ s, R s (β s) (α s)) * ∏ s, R s (γ s) (α s) = if β = γ then 1 else 0 := fun β γ => by
    have e1 : ∑ α : M → I, (∏ s, R s (β s) (α s)) * ∏ s, R s (γ s) (α s) = ∏ s, ∑ c, R s (β s) c * R s (γ s) c := by
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      exact Finset.sum_congr rfl fun α _ => Finset.prod_mul_distrib.symm
    rw [e1, Finset.prod_congr rfl fun s _ => hR s (β s) (γ s)]
    by_cases q : β = γ
    · rw [if_pos q, q]; exact Finset.prod_eq_one fun s _ => if_pos rfl
    · rw [if_neg q]
      obtain ⟨s, hs⟩ := Function.ne_iff.1 q
      exact Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)
  calc _ = ∑ α : M → I, ∑ β : M → I, ∑ γ : M → I, (V β * L γ) * ((∏ s, R s (β s) (α s)) * ∏ s, R s (γ s) (α s)) := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => by ring
    _ = ∑ β : M → I, ∑ γ : M → I, (V β * L γ) * if β = γ then 1 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [← Finset.mul_sum, h1]
    _ = _ := Finset.sum_congr rfl fun β _ => by simp

end Rot

/-! ## The terms of a contraction -/

section Gs

variable {n m : ℕ} {Λ : Type}

/-- The vertices of all orders. -/
abbrev VFam (Λ : Type) : Type := VKind → (d : ℕ) → (Fin d → Λ) → T3

/-- The term of the contraction of `Γ` at the labels `ℓ`. -/
def gs (V : VFam Λ) (L : Λ → Λ → T3) (Γ : VacGraph n m) (ℓ : Fin m → Λ) : T3 :=
  (∏ v, V (Γ.kind v) (Γ.deg v) fun r => ℓ (Γ.slots v r)) * ∏ s, if s < Γ.pair s then L (ℓ s) (ℓ (Γ.pair s)) else 1

theorem slotE_apply (Γ : VacGraph n m) (v : Fin n) (r : Fin (Γ.deg v)) : YMFlow.Lib.Graphs.slotE Γ ⟨v, r⟩ = Γ.slots v r := rfl

/-- The slots, line by line. -/
def lineE (p : Fin m → Fin m) (h1 : ∀ s, p (p s) = s) (h2 : ∀ s, p s ≠ s) : (Σ _ : {s // s < p s}, Bool) ≃ Fin m :=
  Equiv.ofBijective (fun q => if q.2 then p q.1.1 else q.1.1) (by
    constructor
    · rintro ⟨⟨s, hs⟩, x⟩ ⟨⟨s', hs'⟩, x'⟩ h
      cases x <;> cases x' <;> simp only [Bool.false_eq_true, if_true, if_false] at h
      · subst h; rfl
      · exfalso; rw [h, h1] at hs; exact absurd hs (not_lt.2 hs'.le)
      · exfalso; rw [← h, h1] at hs'; exact absurd hs' (not_lt.2 hs.le)
      · have := congrArg p h
        rw [h1, h1] at this; subst this; rfl
    · intro s
      rcases lt_or_gt_of_ne (h2 s) with h | h
      · exact ⟨⟨⟨p s, by rwa [h1]⟩, true⟩, by simp [h1]⟩
      · exact ⟨⟨⟨s, h⟩, false⟩, by simp⟩)

theorem prod_lines (p : Fin m → Fin m) (g : Fin m → T3) : (∏ s, if s < p s then g s else 1) = ∏ s : {s // s < p s}, g s.1 := by
  rw [← Finset.prod_filter]
  exact Finset.prod_subtype _ (fun s => by simp) g

variable {E I : Type} [Fintype I] [DecidableEq I]

/-- **The sum over the colours does not change under rotations at the sites.** -/
theorem rot_gs (R : E → I → I → T3) (hR : ∀ e a b, ∑ c, R e a c * R e b c = if a = b then 1 else 0) {V V' : VFam (E × I)}
    {L L' : E × I → E × I → T3} {Γ : VacGraph n m} (hΓ : (∀ s, Γ.pair (Γ.pair s) = s) ∧ ∀ s, Γ.pair s ≠ s)
    (hV : ∀ v (is : Fin (Γ.deg v) → E × I), V' (Γ.kind v) (Γ.deg v) is = ∑ β : Fin (Γ.deg v) → I, (∏ r, R (is r).1 (β r) (is r).2) *
      V (Γ.kind v) (Γ.deg v) fun r => ((is r).1, β r))
    (hL : ∀ i j, L' i j = ∑ a, ∑ b, R i.1 a i.2 * R j.1 b j.2 * L (i.1, a) (j.1, b)) (e : Fin m → E) :
    ∑ α : Fin m → I, gs V' L' Γ (fun s => (e s, α s)) = ∑ β : Fin m → I, gs V L Γ fun s => (e s, β s) := by
  have h1 : ∀ α : Fin m → I, (∏ v, V' (Γ.kind v) (Γ.deg v) fun r => (e (Γ.slots v r), α (Γ.slots v r))) =
      ∑ β : Fin m → I, (∏ s, R (e s) (β s) (α s)) * ∏ v, V (Γ.kind v) (Γ.deg v) fun r => (e (Γ.slots v r), β (Γ.slots v r)) :=
    fun α => by
      have h := block_rot (A := fun v => Fin (Γ.deg v)) (YMFlow.Lib.Graphs.slotE Γ) (fun s => R (e s))
        (fun v β => V (Γ.kind v) (Γ.deg v) fun r => (e (Γ.slots v r), β r))
        (fun v β => V' (Γ.kind v) (Γ.deg v) fun r => (e (Γ.slots v r), β r))
        (fun v α => hV v fun r => (e (Γ.slots v r), α r)) α
      simpa only [slotE_apply] using h
  have h2 : ∀ α : Fin m → I, (∏ s, if s < Γ.pair s then L' (e s, α s) (e (Γ.pair s), α (Γ.pair s)) else 1) =
      ∑ β : Fin m → I, (∏ s, R (e s) (β s) (α s)) *
        ∏ s, if s < Γ.pair s then L (e s, β s) (e (Γ.pair s), β (Γ.pair s)) else 1 := fun α => by
    have h3 := block_rot (A := fun _ : {s // s < Γ.pair s} => Bool) (lineE Γ.pair hΓ.1 hΓ.2) (fun s => R (e s))
      (fun s β => L (e s.1, β false) (e (Γ.pair s.1), β true)) (fun s β => L' (e s.1, β false) (e (Γ.pair s.1), β true))
      (fun s α => ?_) α
    · simp only [prod_lines Γ.pair fun s => L' (e s, α s) (e (Γ.pair s), α (Γ.pair s))]
      refine h3.trans (Finset.sum_congr rfl fun β _ => ?_)
      rw [prod_lines Γ.pair fun s => L (e s, β s) (e (Γ.pair s), β (Γ.pair s))]
      rfl
    · rw [hL, ← Equiv.sum_comp (Equiv.boolArrowEquivProd I).symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Fintype.prod_bool, mul_comm (R _ _ _)]
      rfl
  unfold gs
  simp only [h1, h2]
  exact sum_rot (fun s => R (e s)) (fun s => hR (e s))
    (fun β => ∏ v, V (Γ.kind v) (Γ.deg v) fun r => (e (Γ.slots v r), β (Γ.slots v r)))
    (fun β => ∏ s, if s < Γ.pair s then L (e s, β s) (e (Γ.pair s), β (Γ.pair s)) else 1)

/-! ## Relabelling -/

/-- The product over the lines does not depend on the order of the slots. -/
theorem lines_rank (p ρ : Fin m → Fin m) (h1 : ∀ s, p (p s) = s) (h2 : ∀ s, p s ≠ s) (hρ : Function.Injective ρ) (g : Fin m → T3)
    (hg : ∀ s, g (p s) = g s) : (∏ s, if ρ s < ρ (p s) then g s else 1) = ∏ s, if s < p s then g s else 1 := by
  rw [← Finset.prod_filter, ← Finset.prod_filter]
  refine Finset.prod_nbij' (fun s => if s < p s then s else p s) (fun s => if ρ s < ρ (p s) then s else p s) ?_ ?_ ?_ ?_ ?_
  · intro s _
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    split_ifs with h
    · exact h
    · rw [h1]; exact lt_of_le_of_ne (not_lt.1 h) (h2 s)
  · intro s _
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    split_ifs with h
    · exact h
    · rw [h1]; exact lt_of_le_of_ne (not_lt.1 h) fun q => h2 s (hρ q)
  · intro s hs
    have hs := (Finset.mem_filter.1 hs).2
    by_cases h : s < p s
    · simp only [if_pos h, if_pos hs]
    · simp only [if_neg h, h1, if_neg (not_lt.2 hs.le)]
  · intro s hs
    have hs := (Finset.mem_filter.1 hs).2
    by_cases h : ρ s < ρ (p s)
    · simp only [if_pos h, if_pos hs]
    · simp only [if_neg h, h1, if_neg (not_lt.2 hs.le)]
  · intro s _
    split_ifs
    · rfl
    · exact (hg s).symm

/-- A symmetric vertex at two enumerations of the same labels. -/
theorem vert_enum {V : VFam Λ} {κ : VKind} (hV : ∀ d (σ : Equiv.Perm (Fin d)) (is : Fin d → Λ), V κ d (fun r => is (σ r)) = V κ d is)
    {d d' : ℕ} (q : Fin d ≃ Fin d') (is : Fin d → Λ) (is' : Fin d' → Λ) (h : ∀ r, is' (q r) = is r) : V κ d' is' = V κ d is := by
  have hd : d = d' := by simpa using Fintype.card_congr q
  subst hd
  rw [← hV d q is']
  exact congrArg _ (funext h)

/-- **The terms of a relabelled graph.** -/
theorem gs_map {V : VFam Λ} {L : Λ → Λ → T3}
    (hV : ∀ κ d (σ : Equiv.Perm (Fin d)) (is : Fin d → Λ), V κ d (fun r => is (σ r)) = V κ d is)
    (hL : ∀ i j, L i j = L j i) {Γ : VacGraph n m} (hΓ : (∀ s, Γ.pair (Γ.pair s) = s) ∧ ∀ s, Γ.pair s ≠ s)
    (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin m)) (ℓ : Fin m → Λ) : gs V L (gMap p Γ) ℓ = gs V L Γ fun s => ℓ (p.2 s) := by
  have hv : ∀ s, (gMap p Γ).vert (p.2 s) = p.1 (Γ.vert s) := fun s => by
    show p.1 (Γ.vert (p.2⁻¹ (p.2 s))) = _; rw [prm_inv_self]
  have hp : ∀ s, (gMap p Γ).pair (p.2 s) = p.2 (Γ.pair s) := fun s => by
    show p.2 (Γ.pair (p.2⁻¹ (p.2 s))) = _; rw [prm_inv_self]
  have hk : ∀ v, (gMap p Γ).kind (p.1 v) = Γ.kind v := fun v => by
    show Γ.kind (p.1⁻¹ (p.1 v)) = _; rw [prm_inv_self]
  unfold gs
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [← Equiv.prod_comp p.1]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [hk]
    have hs : ∀ r : Fin (Γ.deg v), ∃ r' : Fin ((gMap p Γ).deg (p.1 v)), (gMap p Γ).slots (p.1 v) r' = p.2 (Γ.slots v r) := fun r => by
      have h : p.2 (Γ.slots v r) ∈ Set.range (Finset.orderEmbOfFin (Finset.univ.filter fun s => (gMap p Γ).vert s = p.1 v) rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hv, Lib.Graphs.vert_slots]⟩
      exact h
    choose q hq using hs
    have qb : Function.Bijective q := by
      constructor
      · intro r r' h
        have := (hq r).symm.trans ((congrArg _ h).trans (hq r'))
        exact (Finset.orderEmbOfFin (Finset.univ.filter fun s => Γ.vert s = v) rfl).injective (p.2.injective this)
      · intro r'
        set s := p.2⁻¹ ((gMap p Γ).slots (p.1 v) r') with hs
        have h1 : p.2 s = (gMap p Γ).slots (p.1 v) r' := prm_self_inv _ _
        have h2 : Γ.vert s = v := p.1.injective (by rw [← hv, h1, Lib.Graphs.vert_slots])
        have h3 : s ∈ Set.range (Finset.orderEmbOfFin (Finset.univ.filter fun s => Γ.vert s = v) rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩
        obtain ⟨r, hr⟩ := h3
        refine ⟨r, (Finset.orderEmbOfFin (Finset.univ.filter fun s => (gMap p Γ).vert s = p.1 v) rfl).injective ?_⟩
        refine (hq r).trans ?_
        rw [show Γ.slots v r = s from hr, h1]
        rfl
    exact vert_enum (hV _) (Equiv.ofBijective q qb) (fun r => ℓ (p.2 (Γ.slots v r))) (fun r => ℓ ((gMap p Γ).slots (p.1 v) r))
      fun r => congrArg ℓ (hq r)
  · rw [← Equiv.prod_comp p.2]
    simp only [hp]
    exact lines_rank Γ.pair p.2 hΓ.1 hΓ.2 p.2.injective (fun s => L (ℓ (p.2 s)) (ℓ (p.2 (Γ.pair s)))) fun s => by
      rw [hΓ.1]; exact hL _ _

end Gs

/-! ## The slot which runs over the cell -/

section CellCh

variable {E U : Type} [AddCommGroup U] {m : ℕ}

/-- **The choice of the slot in the cell does not matter**: `cell e` is the index of the cell of `e`. -/
theorem cell_change (sh : U → E → E) (cell : E → U) (h0 : ∀ e, sh 0 e = e) (ha : ∀ u v e, sh (u + v) e = sh u (sh v e))
    (hc : ∀ u e, cell (sh u e) = cell e + u) {W : (Fin m → E) → T3} (hW : ∀ u e, W (fun s => sh u (e s)) = W e) (s₀ s₁ : Fin m) :
    ∑' e : Fin m → E, (if cell (e s₀) = 0 then W e else 0) = ∑' e : Fin m → E, if cell (e s₁) = 0 then W e else 0 := by
  let q : {e : Fin m → E // cell (e s₀) = 0} ≃ {e : Fin m → E // cell (e s₁) = 0} :=
    { toFun := fun e => ⟨fun s => sh (-cell (e.1 s₁)) (e.1 s), by rw [hc, add_neg_cancel]⟩
      invFun := fun e => ⟨fun s => sh (-cell (e.1 s₀)) (e.1 s), by rw [hc, add_neg_cancel]⟩
      left_inv := fun e => Subtype.ext (funext fun s => by
        show sh (-cell (sh (-cell (e.1 s₁)) (e.1 s₀))) (sh (-cell (e.1 s₁)) (e.1 s)) = e.1 s
        rw [hc, e.2, zero_add, neg_neg, ← ha, add_neg_cancel, h0])
      right_inv := fun e => Subtype.ext (funext fun s => by
        show sh (-cell (sh (-cell (e.1 s₀)) (e.1 s₁))) (sh (-cell (e.1 s₀)) (e.1 s)) = e.1 s
        rw [hc, e.2, zero_add, neg_neg, ← ha, add_neg_cancel, h0]) }
  have h : ∀ s, ∑' e : Fin m → E, (if cell (e s) = 0 then W e else 0) = ∑' e : {e : Fin m → E // cell (e s) = 0}, W e.1 := fun s => by
    rw [← tsum_subtype_eq_of_support_subset (s := {e : Fin m → E | cell (e s) = 0})]
    · exact tsum_congr fun e => if_pos e.2
    · intro e he
      by_contra q
      exact he (if_neg q)
  rw [h, h, ← q.tsum_eq]
  exact tsum_congr fun e => (hW _ _).symm

end CellCh

end YMFlow.M3.Proofs.Graphs
