module

public import YMFlow.M3.Proofs.Ends.Cov

/-!
# l.ends, helper: from the sums over the slots of the vertices to the sums over the retained labels (B:576-612)

`app L G i = Σ_a Π_r L_r(i_r,a_r) G(a)`: a kernel `L_r` applied in every slot `r`. For a function `V` of the slots `i` and a function `G` of the slots `a`
the sum per cell of `V · app L G`, with a slot of `V` in the cell, is the sum per cell of `app Lᵀ V · G`, with a slot of `G` in the cell
(`dress`). With `V` the vertices, `L = Ξ` and `G` the lines of one lattice this expresses the graphs with the retained parts of the lines by
the vertices `V ∘ Ξ`.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.Lib.Ward
open YMFlow.Lib.Misc (enorm4_nonneg)

variable {N : ℕ} {S : Type} {X : Lie N} {dS : SiteData S} {cp : S → Pt ℤ} {I J : Type}

/-- A kernel of two slots which decays exponentially. -/
@[expose] def Ln (dS : SiteData S) (c : ℝ) (K : ℕ) (A : ℝ) (L : (Fin 2 → S × LieIdx N) → T3) : Prop :=
  ∀ p q, n3 (L ![p, q]) ≤ A * ((1 + enorm4 (dS.pos p.1)) * (1 + enorm4 (dS.pos q.1))) ^ K *
    Real.exp (-(c * enorm4 (dS.pos p.1 - dS.pos q.1)))

/-- Polynomial growth. -/
@[expose] def Gr [Fintype I] (dS : SiteData S) (G : (I → S × LieIdx N) → T3) : Prop :=
  ∃ K : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ g, n3 (G g) ≤ A * wg dS g ^ K

/-- The transposed kernel. -/
@[expose] def tr (L : (Fin 2 → S × LieIdx N) → T3) (g : Fin 2 → S × LieIdx N) : T3 := L ![g 1, g 0]

/-- The kernels `L_r` applied in the slots. -/
@[expose] def app [Fintype I] (L : I → (Fin 2 → S × LieIdx N) → T3) (G : (I → S × LieIdx N) → T3) (i : I → S × LieIdx N) : T3 :=
  ∑' a : I → S × LieIdx N, (∏ r, L r ![i r, a r]) * G a

theorem tr_mk (L : (Fin 2 → S × LieIdx N) → T3) (p q : S × LieIdx N) : tr L ![p, q] = L ![q, p] := rfl

theorem Ln.weak {c c' : ℝ} {K : ℕ} {A : ℝ} {L : (Fin 2 → S × LieIdx N) → T3} (h : Ln dS c K A L) (hA : 0 ≤ A) (hc : c' ≤ c) : Ln dS c' K A L :=
  fun p q => (h p q).trans <| by
    have h1 := enorm4_nonneg (dS.pos p.1)
    have h2 := enorm4_nonneg (dS.pos q.1)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hc (enorm4_nonneg _)))) (by positivity)

/-- The rungs between the two copies of the slots. -/
@[expose] def rungs (I : Type) [Fintype I] : List ((I ⊕ I) × (I ⊕ I)) := (Finset.univ : Finset I).toList.map fun r => (.inl r, .inr r)

theorem el_rungs [Fintype I] (g : I ⊕ I → S × LieIdx N) :
    el dS (rungs I) g = ∑ r, enorm4 (dS.pos (g (.inl r)).1 - dS.pos (g (.inr r)).1) := by
  unfold el rungs
  rw [List.map_map]
  exact Finset.sum_map_toList Finset.univ fun r => enorm4 (dS.pos (g (.inl r)).1 - dS.pos (g (.inr r)).1)

theorem ln_ed [Fintype I] {c : ℝ} {K : ℕ} {A : ℝ} {L : I → (Fin 2 → S × LieIdx N) → T3} (h : ∀ r, Ln dS c K A (L r)) :
    Ed dS c K (A ^ Fintype.card I) (rungs I) fun g : I ⊕ I → S × LieIdx N => ∏ r, L r ![g (.inl r), g (.inr r)] := fun g => by
  have h0 : ∀ (s : Finset I) (f : I → T3), n3 (∏ r ∈ s, f r) ≤ ∏ r ∈ s, n3 (f r) := fun s f => by
    classical
    induction s using Finset.induction_on with
    | empty => simp [n3]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact (n3_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (n3_nonneg _))
  refine (h0 _ _).trans ((Finset.prod_le_prod (fun r _ => n3_nonneg _) fun r _ => h r (g (.inl r)) (g (.inr r))).trans (le_of_eq ?_))
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_pow, Finset.prod_mul_distrib,
    ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum, el_rungs]
  unfold wg
  rw [Fintype.prod_sum_type]

/-- One slot of the bound below. -/
private theorem slot_le {c C : ℝ} {M : ℕ} (hCe : ∀ r : ℝ, 0 ≤ r → (1 + r) ^ M ≤ C * Real.exp (c / 2 * r)) (x y : Dir → ℝ) :
    (1 + enorm4 y) ^ M * Real.exp (-(c * enorm4 (y - x))) ≤ (1 + enorm4 x) ^ M * C * Real.exp (-(c / 2 * enorm4 (y - x))) := by
  have q0 := enorm4_nonneg x
  have qy := enorm4_nonneg y
  have hd : 0 ≤ enorm4 (y - x) := enorm4_nonneg _
  have q1 : 1 + enorm4 y ≤ (1 + enorm4 x) * (1 + enorm4 (y - x)) := by
    have e : y = x + (y - x) := by abel
    have := YMFlow.Lib.Taylor.enorm4_add_le x (y - x)
    rw [← e] at this
    nlinarith [mul_nonneg q0 hd]
  have q2 := hCe _ hd
  have q3 : Real.exp (c / 2 * enorm4 (y - x)) * Real.exp (-(c * enorm4 (y - x))) = Real.exp (-(c / 2 * enorm4 (y - x))) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (1 + enorm4 y) ^ M * Real.exp (-(c * enorm4 (y - x)))
      ≤ ((1 + enorm4 x) ^ M * (C * Real.exp (c / 2 * enorm4 (y - x)))) * Real.exp (-(c * enorm4 (y - x))) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        refine (pow_le_pow_left₀ (by positivity) q1 _).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left q2 (by positivity)
    _ = _ := by rw [← q3]; ring

/-- The bound below for all slots. -/
theorem slots_le [Fintype I] {c C : ℝ} {M : ℕ} (hCe : ∀ r : ℝ, 0 ≤ r → (1 + r) ^ M ≤ C * Real.exp (c / 2 * r))
    (i a : I → S × LieIdx N) : wg dS a ^ M * Real.exp (-(c * el dS (rungs I) (Sum.elim i a))) ≤
      wg dS i ^ M * C ^ Fintype.card I * ∏ r, Real.exp (-(c / 2 * enorm4 (dS.pos (a r).1 - dS.pos (i r).1))) := by
  have ee : Real.exp (-(c * el dS (rungs I) (Sum.elim i a))) = ∏ r, Real.exp (-(c * enorm4 (dS.pos (a r).1 - dS.pos (i r).1))) := by
    rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum, el_rungs]
    congr 3
    exact Finset.sum_congr rfl fun r _ => YMFlow.Lib.Misc.enorm4_sub_comm _ _
  rw [ee]
  unfold wg
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.card_univ, ← Finset.prod_const,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun r _ => by have := enorm4_nonneg (dS.pos (a r).1); positivity) fun r _ => ?_
  exact slot_le hCe _ _

/-- **The sum which applies a kernel in every slot converges.** -/
theorem sm_app [Fintype I] (hF : SOk dS) (hE : FinCell dS) {c : ℝ} (hc : 0 < c) {K : ℕ} {A : ℝ} {L : I → (Fin 2 → S × LieIdx N) → T3}
    (hL : ∀ r, Ln dS c K A (L r)) (hA : 0 ≤ A) {G : (I → S × LieIdx N) → T3} (hG : Gr dS G) (i : I → S × LieIdx N) :
    Sm fun a : I → S × LieIdx N => (∏ r, L r ![i r, a r]) * G a := by
  obtain ⟨M, B, hB, hG⟩ := hG
  obtain ⟨C, hC, hCe⟩ := YMFlow.Lib.Series.one_add_pow_le_exp (half_pos hc) (K + M)
  have fs : ∀ r, Summable fun x : S × LieIdx N => Real.exp (-(c / 2 * enorm4 (dS.pos x.1 - dS.pos (i r).1))) := fun r =>
    (summable_prod_of_nonneg fun _ => (Real.exp_pos _).le).2 ⟨fun _ => Summable.of_finite, by
      simpa using (summable_sites hF hE (half_pos hc) (dS.pos (i r).1)).mul_left (Fintype.card (LieIdx N) : ℝ)⟩
  have P : Summable fun a : I → S × LieIdx N => ∏ r, Real.exp (-(c / 2 * enorm4 (dS.pos (a r).1 - dS.pos (i r).1))) :=
    (pi_sum (I := I) (B := fun _ => S × LieIdx N) (fun r x => Real.exp (-(c / 2 * enorm4 (dS.pos x.1 - dS.pos (i r).1))))
      (fun _ _ => (Real.exp_pos _).le) fs).1
  have P' := P.mul_left (A ^ Fintype.card I * wg dS i ^ K * B * (wg dS i ^ (K + M) * C ^ Fintype.card I))
  refine Sm.of_le P' fun a => ?_
  have h1 := ln_ed (I := I) hL (Sum.elim i a)
  have hwa := one_le_wg (dS := dS) a
  have hwi := one_le_wg (dS := dS) i
  have ew : wg dS (Sum.elim i a) = wg dS i * wg dS a := by unfold wg; rw [Fintype.prod_sum_type]; rfl
  have h3 := mul_le_mul_of_nonneg_left (slots_le (dS := dS) hCe i a) (show 0 ≤ A ^ Fintype.card I * wg dS i ^ K * B by positivity)
  refine (n3_mul_le _ _).trans ((mul_le_mul h1 (hG a) (n3_nonneg _) ((n3_nonneg _).trans h1)).trans ?_)
  rw [ew]
  refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_))
  · rw [mul_pow, pow_add]; ring
  · ring

/-! ## The exchange -/

/-- The density on the slots of the vertices and of the lines. -/
@[expose] def dens [Fintype I] (L : I → (Fin 2 → S × LieIdx N) → T3) (V G : (I → S × LieIdx N) → T3) (g : I ⊕ I → S × LieIdx N) : T3 :=
  V (fun r => g (.inl r)) * ((∏ r, L r ![g (.inl r), g (.inr r)]) * G fun r => g (.inr r))

variable [Fintype I] [DecidableEq I]

theorem dens_inv {L : I → (Fin 2 → S × LieIdx N) → T3} {V G : (I → S × LieIdx N) → T3} (hV : Cv X dS V) (hL : ∀ r, Cv X dS (L r)) (hG : Cv X dS G) :
    Inv dS (dens L V G) := fun u s => by
  have h := (hV.mul hG).inv (Cv.prod (I := I) hL) u s
  have e : ∀ g : I ⊕ I → S × LieIdx N, dens L V G g =
      (V (fun r => g (.inl r)) * G fun r => g (.inr r)) * ∏ r, L r ![g (.inl r), g (.inr r)] := fun g => by unfold dens; ring
  simpa only [e] using h

end YMFlow.M3.Proofs.Ends
