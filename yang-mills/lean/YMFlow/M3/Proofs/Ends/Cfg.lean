module

public import YMFlow.Lib.Ward.RV10

/-!
# l.ends, helper: sums over configurations per cell

A density `D` is a function of a configuration of labels (`I` a finite type of slots). Its sum per cell `cs cp k D` runs over the
configurations whose slot `k` lies in the cell `0`. If `D`, summed over the colours, is invariant under the translations (`Inv`) and
decays exponentially in the distance of the slots (`Dec`), the sum converges absolutely, with a bound linear in the amplitude of `D`
(`Dec.cs_le`), and does not depend on the slot (`cs_move`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.Lib.Ward
open YMFlow.Lib.Misc (enorm4_nonneg)

variable {N : ℕ} {S : Type} {dS : SiteData S} {cp : S → Pt ℤ} {I J : Type}

/-- The cell point of a site: covariant, with finitely many sites in a cell. -/
structure CellPt (dS : SiteData S) (cp : S → Pt ℤ) : Prop where
  tr : ∀ u s, cp (dS.shift u s) = cp s + u
  fin : {s | cp s = 0}.Finite

/-- The invariance of the sum over the colours under the translations. -/
@[expose] def Inv [Fintype I] [DecidableEq I] (dS : SiteData S) (D : (I → S × LieIdx N) → T3) : Prop :=
  ∀ (u : Pt ℤ) (s : I → S), ∑ α : I → LieIdx N, D (fun r => (dS.shift u (s r), α r)) = ∑ α : I → LieIdx N, D fun r => (s r, α r)

/-- Exponential decay with the rate `c` in the distances of the slots, with the amplitude `A` and a power of the position of any slot. -/
@[expose] def Dec (dS : SiteData S) (c : ℝ) (K : ℕ) (A : ℝ) (D : (I → S × LieIdx N) → T3) : Prop :=
  ∀ (g : I → S × LieIdx N) (r₀ r : I), n3 (D g) ≤
    A * (1 + enorm4 (dS.pos (g r₀).1)) ^ K * Real.exp (-(c * enorm4 (dS.pos (g r).1 - dS.pos (g r₀).1)))

open scoped Classical in
/-- The sum per cell: the slot `k` lies in the cell `0`. -/
@[expose] def cs (cp : S → Pt ℤ) (k : I) (D : (I → S × LieIdx N) → T3) : T3 :=
  ∑' g : I → S × LieIdx N, if cp (g k).1 = 0 then D g else 0

/-! ## Sums over products -/

/-- The sum over a finite product of types of a product of summable functions. -/
theorem pi_sum [Fintype I] {B : I → Type} (g : ∀ r, B r → ℝ) (h0 : ∀ r x, 0 ≤ g r x) (hg : ∀ r, Summable (g r)) :
    (Summable fun x : ∀ r, B r => ∏ r, g r (x r)) ∧ ∑' x : ∀ r, B r, ∏ r, g r (x r) ≤ ∏ r, ∑' y, g r y := by
  classical
  have hb : ∀ u : Finset (∀ r, B r), ∑ x ∈ u, ∏ r, g r (x r) ≤ ∏ r, ∑' y, g r y := fun u => by
    calc ∑ x ∈ u, ∏ r, g r (x r) ≤ ∑ x ∈ Fintype.piFinset fun r => u.image fun x => x r, ∏ r, g r (x r) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => Fintype.mem_piFinset.2 fun r => Finset.mem_image_of_mem _ hx)
            fun x _ _ => Finset.prod_nonneg fun r _ => h0 r _
      _ = ∏ r, ∑ y ∈ u.image fun x => x r, g r y := (Finset.prod_univ_sum _ _).symm
      _ ≤ _ := Finset.prod_le_prod (fun r _ => Finset.sum_nonneg fun y _ => h0 r y) fun r _ => (hg r).sum_le_tsum _ fun y _ => h0 r y
  have hs := summable_of_sum_le (fun x => Finset.prod_nonneg fun r _ => h0 r (x r)) hb
  exact ⟨hs, hs.tsum_le_of_sum_le hb⟩

/-- A bound by each of finitely many exponentials is a bound by the product of their roots. -/
theorem exp_prod [Fintype I] {c y A : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c) [Nonempty I] (d : I → ℝ) (h : ∀ r, y ≤ A * Real.exp (-(c * d r))) :
    y ≤ A * ∏ r, Real.exp (-(c / Fintype.card I * d r)) := by
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ d Finset.univ_nonempty
  refine (h m).trans (mul_le_mul_of_nonneg_left ?_ hA)
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.2 ?_
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  have h1 : ∑ r, d r ≤ Fintype.card I * d m := by
    have := Finset.sum_le_card_nsmul Finset.univ d (d m) fun r _ => hm r (Finset.mem_univ r)
    rwa [Finset.card_univ, nsmul_eq_mul] at this
  have h2 : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have h3 : c / Fintype.card I * ∑ r, d r ≤ c / Fintype.card I * (Fintype.card I * d m) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 : c / Fintype.card I * (Fintype.card I * d m) = c * d m := by field_simp
  linarith

/-! ## Convergence -/

variable (N) in
/-- **The sums per cell converge**, with a bound linear in the amplitude. -/
theorem dec_sum [Fintype I] (hF : SOk dS) (hE : FinCell dS) (hC : CellPt dS cp) {c : ℝ} (hc : 0 < c) (K : ℕ) (k : I) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (A : ℝ) (D : (I → S × LieIdx N) → T3), 0 ≤ A → Dec dS c K A D →
      (Summable fun g : {g : I → S × LieIdx N // cp (g k).1 = 0} => n3 (D g.1)) ∧
        ∑' g : {g : I → S × LieIdx N // cp (g k).1 = 0}, n3 (D g.1) ≤ A * B := by
  classical
  haveI : Nonempty I := ⟨k⟩
  set c' := c / Fintype.card I with hc'
  have hc'0 : 0 < c' := by have : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
                           positivity
  set E := hC.fin.toFinset with hEd
  set f : S → S × LieIdx N → ℝ := fun s x => Real.exp (-(c' * enorm4 (dS.pos x.1 - dS.pos s))) with hf
  have fs : ∀ s, Summable (f s) := fun s =>
    (summable_prod_of_nonneg fun _ => (Real.exp_pos _).le).2 ⟨fun _ => Summable.of_finite, by
      simpa [hf] using (summable_sites hF hE hc'0 (dS.pos s)).mul_left (Fintype.card (LieIdx N) : ℝ)⟩
  have P := fun s => pi_sum (I := I) (fun _ => f s) (fun _ _ => (Real.exp_pos _).le) fun _ => fs s
  set M : S → ℝ := fun s => (1 + enorm4 (dS.pos s)) ^ K with hM
  have M0 : ∀ s, 0 ≤ M s := fun s => by have := enorm4_nonneg (dS.pos s); positivity
  set G : (I → S × LieIdx N) → ℝ := fun g => ∑ s ∈ E, M s * ∏ r, f s (g r) with hG
  have Gs : HasSum G (∑ s ∈ E, M s * ∑' g : I → S × LieIdx N, ∏ r, f s (g r)) :=
    hasSum_sum fun s _ => (P s).1.hasSum.mul_left _
  have G0 : ∀ g, 0 ≤ G g := fun g => Finset.sum_nonneg fun s _ => mul_nonneg (M0 s) (Finset.prod_nonneg fun r _ => (Real.exp_pos _).le)
  refine ⟨∑' g, G g, tsum_nonneg G0, fun A D hA hD => ?_⟩
  have hb : ∀ g : {g : I → S × LieIdx N // cp (g k).1 = 0}, n3 (D g.1) ≤ A * G g.1 := fun g => by
    have h1 : n3 (D g.1) ≤ A * M (g.1 k).1 * ∏ r, f (g.1 k).1 (g.1 r) :=
      exp_prod (mul_nonneg hA (M0 _)) hc.le _ fun r => hD g.1 k r
    refine h1.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hA
    exact Finset.single_le_sum (f := fun s => M s * ∏ r, f s (g.1 r))
      (fun s _ => mul_nonneg (M0 s) (Finset.prod_nonneg fun r _ => (Real.exp_pos _).le)) (hC.fin.mem_toFinset.2 g.2)
  have hs : Summable fun g : {g : I → S × LieIdx N // cp (g k).1 = 0} => A * G g.1 := (Gs.summable.subtype _).mul_left A
  have h2 := Summable.of_nonneg_of_le (fun g => n3_nonneg _) hb hs
  refine ⟨h2, (h2.tsum_le_tsum hb hs).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (Gs.summable.tsum_subtype_le G {g | cp (g k).1 = 0} G0) hA

/-- The sum per cell as a sum over a subtype. -/
theorem cs_eq (k : I) (D : (I → S × LieIdx N) → T3) : cs cp k D = ∑' g : {g : I → S × LieIdx N // cp (g k).1 = 0}, D g.1 := by
  classical
  unfold cs
  refine Eq.trans (tsum_congr fun g => ?_) (tsum_subtype {g : I → S × LieIdx N | cp (g k).1 = 0} D).symm
  rw [Set.indicator_apply]
  exact if_congr Iff.rfl rfl rfl

/-- A density which is summable per cell, in the slot `k`. -/
@[expose] def Sc (cp : S → Pt ℤ) (k : I) (D : (I → S × LieIdx N) → T3) : Prop :=
  Sm fun g : {g : I → S × LieIdx N // cp (g k).1 = 0} => D g.1

variable (N) in
/-- **The bound of the sum per cell**, linear in the amplitude. -/
theorem dec_cs [Fintype I] (hF : SOk dS) (hE : FinCell dS) (hC : CellPt dS cp) {c : ℝ} (hc : 0 < c) (K : ℕ) (k : I) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (A : ℝ) (D : (I → S × LieIdx N) → T3), 0 ≤ A → Dec dS c K A D → Sc cp k D ∧ n3 (cs cp k D) ≤ A * B := by
  obtain ⟨B, hB, h⟩ := dec_sum N hF hE hC hc K k
  refine ⟨B, hB, fun A D hA hD => ?_⟩
  obtain ⟨h1, h2⟩ := h A D hA hD
  exact ⟨h1, by rw [cs_eq]; exact (n3_tsum_le h1).trans h2⟩

/-! ## Moving the cell -/

/-- The configurations as sites and colours. -/
private def splitE (cp : S → Pt ℤ) (k : I) : {s : I → S // cp (s k) = 0} × (I → LieIdx N) ≃ {g : I → S × LieIdx N // cp (g k).1 = 0} where
  toFun p := ⟨fun r => (p.1.1 r, p.2 r), p.1.2⟩
  invFun g := (⟨fun r => (g.1 r).1, g.2⟩, fun r => (g.1 r).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem cs_sites [Fintype I] [DecidableEq I] {k : I} {D : (I → S × LieIdx N) → T3} (h : Sc cp k D) :
    (Sm fun s : {s : I → S // cp (s k) = 0} => ∑ α : I → LieIdx N, D fun r => (s.1 r, α r)) ∧
      cs cp k D = ∑' s : {s : I → S // cp (s k) = 0}, ∑ α : I → LieIdx N, D fun r => (s.1 r, α r) := by
  have h1 := h.comp_inj (splitE (N := N) cp k).injective
  have h2 := h1.colours
  refine ⟨h2.1, ?_⟩
  rw [cs_eq, ← (splitE (N := N) cp k).tsum_eq]
  exact h2.2.symm

/-- The translation of a configuration of sites which brings the slot `k'` into the cell. -/
private def moveE (hF : SOk dS) (hC : CellPt dS cp) (k k' : I) : {s : I → S // cp (s k) = 0} ≃ {s : I → S // cp (s k') = 0} where
  toFun s := ⟨fun r => dS.shift (-cp (s.1 k')) (s.1 r), by rw [hC.tr, add_neg_cancel]⟩
  invFun s := ⟨fun r => dS.shift (-cp (s.1 k)) (s.1 r), by rw [hC.tr, add_neg_cancel]⟩
  left_inv s := Subtype.ext (funext fun r => by
    show dS.shift (-cp (dS.shift (-cp (s.1 k')) (s.1 k))) (dS.shift (-cp (s.1 k')) (s.1 r)) = s.1 r
    rw [hC.tr, s.2, zero_add, hF.neg])
  right_inv s := Subtype.ext (funext fun r => by
    show dS.shift (-cp (dS.shift (-cp (s.1 k)) (s.1 k'))) (dS.shift (-cp (s.1 k)) (s.1 r)) = s.1 r
    rw [hC.tr, s.2, zero_add, hF.neg])

/-- **The sum per cell does not depend on the slot which lies in the cell.** -/
theorem cs_move [Fintype I] [DecidableEq I] (hF : SOk dS) (hC : CellPt dS cp) {D : (I → S × LieIdx N) → T3} (hD : Inv dS D) {k : I} (k' : I) (h : Sc cp k D)
    (h' : Sc cp k' D) : cs cp k D = cs cp k' D := by
  rw [(cs_sites h).2, (cs_sites h').2, ← (moveE hF hC k k').tsum_eq]
  exact tsum_congr fun s => (hD _ s.1).symm

/-! ## Relabelling, linearity, partial sums -/

theorem cs_equiv (e : I ≃ J) (k : I) (D : (I → S × LieIdx N) → T3) :
    cs cp (e k) (fun g : J → S × LieIdx N => D fun r => g (e r)) = cs cp k D := by
  unfold cs
  rw [← (e.arrowCongr (Equiv.refl (S × LieIdx N))).tsum_eq]
  refine tsum_congr fun g => ?_
  simp [Equiv.arrowCongr]

theorem sc_equiv (e : I ≃ J) {k : I} {D : (I → S × LieIdx N) → T3} (h : Sc cp k D) :
    Sc cp (e k) fun g : J → S × LieIdx N => D fun r => g (e r) := by
  refine h.comp_inj (g := fun g : {g : J → S × LieIdx N // cp (g (e k)).1 = 0} =>
    (⟨fun r => g.1 (e r), g.2⟩ : {g : I → S × LieIdx N // cp (g k).1 = 0})) fun a b q => Subtype.ext (funext fun r => ?_)
  have := congrFun (congrArg Subtype.val q) (e.symm r)
  simpa using this

theorem cs_add {k : I} {D D' : (I → S × LieIdx N) → T3} (h : Sc cp k D) (h' : Sc cp k D') :
    Sc cp k (fun g => D g + D' g) ∧ cs cp k (fun g => D g + D' g) = cs cp k D + cs cp k D' := by
  refine ⟨Sm.of_le (Summable.add h h') fun g => n3_add_le _ _, ?_⟩
  rw [cs_eq, cs_eq, cs_eq]
  exact h.summable.tsum_add h'.summable

theorem cs_smul {k : I} {D : (I → S × LieIdx N) → T3} (a : ℝ) (h : Sc cp k D) :
    Sc cp k (fun g => a • D g) ∧ cs cp k (fun g => a • D g) = a • cs cp k D := by
  refine ⟨(Summable.mul_left |a| h).congr fun g => (n3_smul _ _).symm, ?_⟩
  rw [cs_eq, cs_eq]
  exact h.summable.tsum_const_smul a

theorem cs_congr {k : I} {D D' : (I → S × LieIdx N) → T3} (h : ∀ g, cp (g k).1 = 0 → D g = D' g) : cs cp k D = cs cp k D' := by
  rw [cs_eq, cs_eq]; exact tsum_congr fun g => h g.1 g.2

private def sumE (cp : S → Pt ℤ) (k : I) : {g : I → S × LieIdx N // cp (g k).1 = 0} × (J → S × LieIdx N) ≃
    {g : I ⊕ J → S × LieIdx N // cp (g (.inl k)).1 = 0} where
  toFun p := ⟨Sum.elim p.1.1 p.2, p.1.2⟩
  invFun g := (⟨fun r => g.1 (.inl r), g.2⟩, fun r => g.1 (.inr r))
  left_inv _ := rfl
  right_inv g := Subtype.ext (funext fun r => by rcases r with r | r <;> rfl)

/-- **The sum over some of the slots first.** -/
theorem cs_iter {k : I} {D : (I ⊕ J → S × LieIdx N) → T3} (h : Sc cp (.inl k) D) :
    Sc cp k (fun g => ∑' g' : J → S × LieIdx N, D (Sum.elim g g')) ∧
      cs cp (.inl k) D = cs cp k fun g => ∑' g' : J → S × LieIdx N, D (Sum.elim g g') := by
  let f : {g : I → S × LieIdx N // cp (g k).1 = 0} × (J → S × LieIdx N) → T3 := fun p => D (Sum.elim p.1.1 p.2)
  have e0 : ∀ p, f p = D (sumE (N := N) (J := J) cp k p).1 := fun p => rfl
  have h1 : Sm f := by
    have h2 := Sm.comp_inj h (sumE (N := N) (J := J) cp k).injective
    exact (funext e0 : f = _) ▸ h2
  refine ⟨h1.iter, ?_⟩
  have e := (sumE (N := N) (J := J) cp k).tsum_eq fun g : {g : I ⊕ J → S × LieIdx N // cp (g (.inl k)).1 = 0} => D g.1
  rw [cs_eq, cs_eq, ← e, ← tsum_congr e0]
  exact h1.tsum_prod

end YMFlow.M3.Proofs.Ends
