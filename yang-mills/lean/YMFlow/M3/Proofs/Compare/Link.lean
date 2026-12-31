module

public import YMFlow.M3.Proofs.Compare.Cell

/-!
# l.compare: the product of two vertices with one common site

The product of two vertices, restricted to the configurations where a slot of the first and a slot of the second have
the same site, is a vertex in all slots (`vok_link`). The colours of the two slots are summed with the weight of the graph.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward
open YMFlow.Lib.SUChart (Ex)

variable {N : ℕ} {S : Type}

section Rot

variable {ι ι₁ ι₂ : Type} [Fintype ι] [DecidableEq ι] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

/-- The products of functions invariant under `exp(x ad_X)` in disjoint slots are invariant. -/
theorem rot_prod {X : Lie N} {A : (ι₁ → S × LieIdx N) → T3} {B : (ι₂ → S × LieIdx N) → T3}
    (hA : ∀ (x : ℝ) (s : ι₁ → S) (α : ι₁ → LieIdx N), ∑ β : ι₁ → LieIdx N, (∏ r, Ex X x (β r) (α r)) • A (fun r => (s r, β r)) = A fun r => (s r, α r))
    (hB : ∀ (x : ℝ) (s : ι₂ → S) (α : ι₂ → LieIdx N), ∑ β : ι₂ → LieIdx N, (∏ r, Ex X x (β r) (α r)) • B (fun r => (s r, β r)) = B fun r => (s r, α r))
    (e : ι₁ ⊕ ι₂ ≃ ι) (x : ℝ) (s : ι → S) (α : ι → LieIdx N) :
    ∑ β : ι → LieIdx N, (∏ r, Ex X x (β r) (α r)) • (A (fun r => (s (e (.inl r)), β (e (.inl r)))) *
      B fun r => (s (e (.inr r)), β (e (.inr r)))) =
    A (fun r => (s (e (.inl r)), α (e (.inl r)))) * B fun r => (s (e (.inr r)), α (e (.inr r))) := by
  rw [← hA x (fun r => s (e (.inl r))) fun r => α (e (.inl r)), ← hB x (fun r => s (e (.inr r))) fun r => α (e (.inr r))]
  refine Eq.trans ?_ ((Finset.sum_mul_sum _ _ _ _).trans (Fintype.sum_prod_type' _).symm).symm
  let E : (ι → LieIdx N) ≃ (ι₁ → LieIdx N) × (ι₂ → LieIdx N) :=
    (e.arrowCongr (Equiv.refl _)).symm.trans (Equiv.sumArrowEquivProdArrow _ _ _)
  refine Fintype.sum_equiv E _ _ fun β => ?_
  have h3 : ∏ r, Ex X x (β r) (α r) = (∏ r, Ex X x (β (e (.inl r))) (α (e (.inl r)))) *
      ∏ r, Ex X x (β (e (.inr r))) (α (e (.inr r))) := by
    rw [← Fintype.prod_sum_type fun q => Ex X x (β (e q)) (α (e q))]
    exact (e.prod_comp fun r => Ex X x (β r) (α r)).symm
  rw [h3]
  have key : ∀ (c d : ℝ) (p q : T3), (c * d) • (p * q) = (c • p) * (d • q) := fun c d p q => by
    rw [← smul_one_mul_T3 (c * d), ← smul_one_mul_T3 c p, ← smul_one_mul_T3 d q, ← smul_smul, ← smul_one_mul_T3 c (d • 1)]
    ring
  exact key _ _ _ _

end Rot

/-- Relabelling of the slots keeps the decay. -/
theorem du_equiv {κ ι ι' : Type} [Fintype ι] [Fintype ι'] {dS : SiteData S} {Λ : κ → ℝ} {P : κ → (ι → S × LieIdx N) → T3}
    (h : DU dS Λ P) (e : ι ≃ ι') : DU dS Λ fun i (s : ι' → S × LieIdx N) => P i fun r => s (e r) := by
  obtain ⟨c, hc, C, hC, K, h⟩ := h
  refine ⟨c, hc, C, hC, K, fun i s => (h i _).trans (le_of_eq ?_)⟩
  have h1 : wt dS (fun r => s (e r)) = wt dS s := e.sum_comp fun r => enorm4 (dS.pos (s r).1)
  have h2 : dia dS (fun r => s (e r)) = dia dS s :=
    (Finset.sum_congr rfl fun r _ => e.sum_comp fun r' => enorm4 (dS.pos (s (e r)).1 - dS.pos (s r').1)).trans
      (e.sum_comp fun r => ∑ r', enorm4 (dS.pos (s r).1 - dS.pos (s r').1))
  rw [h1, h2]

/-- The decay `DU` gives the decay of a vertex. -/
theorem dec_of_du {κ : Type} {m : ℕ} {dS : SiteData S} {V : κ → (Fin m → S × LieIdx N) → T3} (h : DU dS (fun _ => 1) V) :
    ∃ c : ℝ, 0 < c ∧ ∀ (r₀ : Fin m) (s₀ : S), ∃ C : ℝ, ∀ i (s : Fin m → S) (α : Fin m → LieIdx N), s r₀ = s₀ → ∀ r,
      n3 (V i fun r => (s r, α r)) ≤ C * Real.exp (-(c * enorm4 (dS.pos (s r) - dS.pos s₀))) := by
  obtain ⟨c, hc, C, hC, K, h⟩ := h
  obtain ⟨A, hA, hAb⟩ := pow_le_exp K (half_pos hc)
  refine ⟨c / 2, half_pos hc, fun r₀ s₀ => ⟨C * (1 + m * enorm4 (dS.pos s₀)) ^ K * A, fun i s α hs r => ?_⟩⟩
  have h1 := h i fun r => (s r, α r)
  set cfg : Fin m → S × LieIdx N := fun r => (s r, α r)
  have p0 := YMFlow.Lib.Misc.enorm4_nonneg (dS.pos s₀)
  have hd := dia_nonneg dS cfg
  have h2 : wt dS cfg ≤ m * enorm4 (dS.pos s₀) + dia dS cfg := by
    have e : ∑ _r : Fin m, enorm4 (dS.pos s₀) = m * enorm4 (dS.pos s₀) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
    have e2 : ∑ r, enorm4 (dS.pos (cfg r).1 - dS.pos (cfg r₀).1) ≤ dia dS cfg := Finset.sum_le_sum fun r _ =>
      Finset.single_le_sum (f := fun r' => enorm4 (dS.pos (cfg r).1 - dS.pos (cfg r').1))
        (fun _ _ => YMFlow.Lib.Misc.enorm4_nonneg _) (Finset.mem_univ r₀)
    rw [← e]
    refine le_trans ?_ (add_le_add_right e2 _)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    have := YMFlow.Lib.Misc.enorm4_le_add (dS.pos (cfg r).1) (dS.pos (cfg r₀).1)
    have e3 : (cfg r₀).1 = s₀ := hs
    rw [e3] at this ⊢
    linarith
  have hm : 0 ≤ (m : ℝ) * enorm4 (dS.pos s₀) := mul_nonneg (Nat.cast_nonneg _) p0
  have h3 : (1 + wt dS cfg) ^ K ≤ (1 + m * enorm4 (dS.pos s₀)) ^ K * (A * Real.exp (c / 2 * dia dS cfg)) :=
    calc (1 + wt dS cfg) ^ K ≤ ((1 + m * enorm4 (dS.pos s₀)) * (1 + dia dS cfg)) ^ K :=
          pow_le_pow_left₀ (by linarith [wt_nonneg dS cfg]) (by nlinarith) _
      _ = (1 + m * enorm4 (dS.pos s₀)) ^ K * (1 + dia dS cfg) ^ K := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hAb _ hd) (by positivity)
  have h4 : enorm4 (dS.pos (s r) - dS.pos s₀) ≤ dia dS cfg := by rw [← hs]; exact le_dia dS cfg r r₀
  rw [mul_one] at h1
  calc n3 (V i cfg) ≤ C * (1 + wt dS cfg) ^ K * Real.exp (-(c * dia dS cfg)) := h1
    _ ≤ C * ((1 + m * enorm4 (dS.pos s₀)) ^ K * (A * Real.exp (c / 2 * dia dS cfg))) * Real.exp (-(c * dia dS cfg)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hC) (Real.exp_pos _).le
    _ = C * (1 + m * enorm4 (dS.pos s₀)) ^ K * A * (Real.exp (c / 2 * dia dS cfg) * Real.exp (-(c * dia dS cfg))) := by ring
    _ = C * (1 + m * enorm4 (dS.pos s₀)) ^ K * A * Real.exp (-(c / 2 * dia dS cfg)) := by
        rw [← Real.exp_add]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by positivity)

open Classical in
/-- The product of two functions with the same site at the slots `a`, `a'`. -/
@[expose] def lnk {m n l : ℕ} (e : Fin m ⊕ Fin n ≃ Fin l) (a : Fin m) (a' : Fin n) (V : (Fin m → S × LieIdx N) → T3)
    (W : (Fin n → S × LieIdx N) → T3) (c : Fin l → S × LieIdx N) : T3 :=
  if (c (e (.inl a))).1 = (c (e (.inr a'))).1 then V (fun r => c (e (.inl r))) * W fun r => c (e (.inr r)) else 0

/-- **The product of two vertices with one common site is a vertex.** -/
theorem vok_link {X : Lie N} {dS : SiteData S} (hF : SOk dS) (hE : FinCell dS) {m n l : ℕ} {V : (Fin (m + 1) → S × LieIdx N) → T3}
    {W : (Fin (n + 1) → S × LieIdx N) → T3} (h : VOk X dS fun _ : Unit => V) (h' : VOk X dS fun _ : Unit => W)
    (e : Fin (m + 1) ⊕ Fin (n + 1) ≃ Fin l) (a : Fin (m + 1)) (a' : Fin (n + 1)) : VOk X dS fun _ : Unit => lnk e a a' V W where
  cv _ u s α := by
    have h1 := (cv_of_vok h ()).prod (cv_of_vok h' ()) e u s α
    have hi : dS.shift u (s (e (.inl a))) = dS.shift u (s (e (.inr a'))) ↔ s (e (.inl a)) = s (e (.inr a')) :=
      ⟨fun q => (hF.bij u).1 q, fun q => by rw [q]⟩
    simp only [lnk]
    by_cases q : s (e (.inl a)) = s (e (.inr a'))
    · simp only [if_pos q, if_pos (hi.2 q)]
      exact h1
    · simp only [if_neg q, if_neg (hi.not.2 q), mul_zero, Finset.sum_const_zero]
  rot _ x s α := by
    have h1 := rot_prod (h.rot ()) (h'.rot ()) e x s α
    simp only [lnk]
    by_cases q : s (e (.inl a)) = s (e (.inr a'))
    · simp only [if_pos q]
      exact h1
    · simp only [if_neg q, smul_zero, Finset.sum_const_zero]
  dec := by
    classical
    have h1 := DU.tensor (Λ := fun _ : Unit => 1) (c₀ := 1) (ρ := 0)
      (Q := fun _ s => if (s (.inl a)).1 = (s (.inr a')).1 then (1 : T3) else 0) (du_of_vok h hF hE) (du_of_vok h' hF hE)
      (fun _ => zero_le_one) (fun _ => zero_le_one) (fun _ => zero_le_one)
      (fun s => enorm4 (dS.pos (s (.inl a)).1 - dS.pos (s (.inr a')).1)) one_pos le_rfl (fun s => YMFlow.Lib.Misc.enorm4_nonneg _)
      ⟨3, by norm_num, 0, fun _ s => ?_⟩ a a' fun s => by
        linarith [dia_nonneg dS (fun r => s (.inl r)), dia_nonneg dS (fun r => s (.inr r))]
    · have h2 := du_equiv h1 e
      simp only [mul_one] at h2
      refine dec_of_du (h2.of_le zero_le_one fun _ s => le_of_eq ?_)
      rw [one_mul, lnk]
      refine congrArg n3 ?_
      split_ifs
      · exact (mul_one _).symm
      · exact (mul_zero _).symm
    · rw [pow_zero, mul_one, mul_one]
      split_ifs with q
      · rw [q, sub_self, YMFlow.Lib.Misc.enorm4_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
        have e1 : n3 (1 : T3) = 1 := by simp [n3]
        rw [e1]; norm_num
      · rw [n3_zero]; positivity

end YMFlow.M3.Proofs.Compare
