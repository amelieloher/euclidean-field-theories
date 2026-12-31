module

public import YMFlow.M3.Proofs.Ends.DressC
public import YMFlow.Lib.Ward.RV7

/-!
# l.ends, helper: the vertices of nine slots (B:620-648)

For l.twovertices the dressed vertex `V(i) Π_r Ξ(i_r,a_r)` is written with the slots `a₀,a₁,a₂` (where the lines end), `i₀,i₁,i₂` and a second copy of
the slots `i`: `v9 = V(c₃,c₄,c₅) Π_r Ξ(c₆₊ᵣ,c_r) 1(the sites of c₃₊ᵣ and c₆₊ᵣ agree)`. It is covariant slot by slot (`v9_vok`); the equality of the colours of
the two copies goes into the weight.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.Lib.Ward
open YMFlow.Lib.Misc (enorm4_nonneg)
open YMFlow.Lib.SUChart (Ex)

variable {N : ℕ} {S : Type} {X : Lie N} {dS : SiteData S} {cp : S → Pt ℤ} {I J : Type}

/-- Invariance under the rotations `exp(x ad_X)` of all slots. -/
@[expose] def Rt [Fintype I] [DecidableEq I] (X : Lie N) (V : (I → S × LieIdx N) → T3) : Prop :=
  ∀ (x : ℝ) (s : I → S) (α : I → LieIdx N), ∑ β : I → LieIdx N, (∏ r, Ex X x (β r) (α r)) • V (fun r => (s r, β r)) = V fun r => (s r, α r)

namespace Rt

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem mul {V : (I → S × LieIdx N) → T3} {W : (J → S × LieIdx N) → T3} (hV : Rt X V) (hW : Rt X W) :
    Rt X fun g : I ⊕ J → S × LieIdx N => V (fun r => g (.inl r)) * W fun r => g (.inr r) := fun x s α => by
  have e1 := hV x (fun r => s (.inl r)) fun r => α (.inl r)
  have e2 := hW x (fun r => s (.inr r)) fun r => α (.inr r)
  rw [← (Equiv.sumArrowEquivProdArrow I J (LieIdx N)).symm.sum_comp, Fintype.sum_prod_type]
  refine Eq.trans ?_ (congrArg₂ (· * ·) e1 e2)
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => ?_
  rw [Fintype.prod_sum_type, smT, mTs, smul_smul]
  rfl

theorem equiv (e : I ≃ J) {V : (I → S × LieIdx N) → T3} (hV : Rt X V) : Rt X fun g : J → S × LieIdx N => V fun r => g (e r) :=
  fun x s α => by
    refine Eq.trans ?_ (hV x (fun r => s (e r)) fun r => α (e r))
    rw [← (e.arrowCongr (Equiv.refl (LieIdx N))).symm.sum_comp]
    refine Finset.sum_congr rfl fun β _ => congrArg₂ (· • ·) ?_ rfl
    exact (Equiv.prod_comp e fun r => Ex X x (β r) (α r)).symm

theorem smul {V : (I → S × LieIdx N) → T3} (hV : Rt X V) (w : (I → S) → ℝ) : Rt X fun g => w (fun r => (g r).1) • V g := fun x s α => by
  show ∑ β : I → LieIdx N, _ • (w s • V _) = w s • V _
  rw [← hV x s α, Finset.smul_sum]
  exact Finset.sum_congr rfl fun β _ => smul_comm _ _ _

end Rt

/-- A family of one function with the three properties. -/
theorem vok_of {m : ℕ} {V : (Fin m → S × LieIdx N) → T3} (h : Cv X dS V) (h' : Rt X V)
    (hD : ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∃ A : ℝ, 0 ≤ A ∧ Fd dS c K A V) : VOk X dS fun _ : Unit => V where
  cv _ := h
  rot _ := h'
  dec := by
    obtain ⟨c, hc, K, A, hA, hD⟩ := hD
    rcases Nat.eq_zero_or_pos m with q | q
    · subst q; exact ⟨1, one_pos, fun r => r.elim0⟩
    haveI : Nonempty (Fin m) := ⟨⟨0, q⟩⟩
    obtain ⟨c', hc', K', C, hC, h⟩ := Fd.dec (I := Fin m) N dS hc K
    have h := h A V hA hD
    refine ⟨c', hc', fun r₀ s₀ => ⟨C * A * (1 + enorm4 (dS.pos s₀)) ^ K', fun _ s α hs r => ?_⟩⟩
    have := h (fun r => (s r, α r)) r₀ r
    simpa only [hs] using this

/-! ## The vertex -/

/-- The names of the nine slots. -/
@[expose] def e9 : Fin 3 ⊕ ((Fin 2 ⊕ Fin 2) ⊕ Fin 2) ≃ Fin 9 :=
  Equiv.ofBijective (Sum.elim ![3, 4, 5] (Sum.elim (Sum.elim ![6, 0] ![7, 1]) ![8, 2])) (by decide)

open scoped Classical in
/-- The sites of the two copies agree. -/
@[expose] def dl9 (s : Fin 9 → S) : ℝ := if s 6 = s 3 ∧ s 7 = s 4 ∧ s 8 = s 5 then 1 else 0

/-- **The dressed vertex with nine slots.** -/
@[expose] def v9 (V : (Fin 3 → S × LieIdx N) → T3) (L : (Fin 2 → S × LieIdx N) → T3) (c : Fin 9 → S × LieIdx N) : T3 :=
  dl9 (fun r => (c r).1) • (V ![c 3, c 4, c 5] * (L ![c 6, c 0] * L ![c 7, c 1] * L ![c 8, c 2]))

variable {V : (Fin 3 → S × LieIdx N) → T3} {L : (Fin 2 → S × LieIdx N) → T3}

theorem v9_core (c : Fin 9 → S × LieIdx N) : V ![c 3, c 4, c 5] * (L ![c 6, c 0] * L ![c 7, c 1] * L ![c 8, c 2]) =
    (fun g : Fin 3 ⊕ ((Fin 2 ⊕ Fin 2) ⊕ Fin 2) → S × LieIdx N => V (fun r => g (.inl r)) *
      (fun g : (Fin 2 ⊕ Fin 2) ⊕ Fin 2 → S × LieIdx N => (fun g : Fin 2 ⊕ Fin 2 → S × LieIdx N => L (fun r => g (.inl r)) * L fun r => g (.inr r))
        (fun r => g (.inl r)) * L fun r => g (.inr r)) fun r => g (.inr r)) fun r => c (e9 r) := by
  refine congrArg₂ (· * ·) (congrArg V ?_) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg L ?_) (congrArg L ?_)) (congrArg L ?_)) <;>
    funext r <;> fin_cases r <;> rfl

open scoped Classical in
theorem dl9_shift (hS : SOk dS) (u : Pt ℤ) (s : Fin 9 → S) : dl9 (fun r => dS.shift u (s r)) = dl9 s := by
  have inj : ∀ a b : S, dS.shift u a = dS.shift u b ↔ a = b := fun a b =>
    ⟨fun h => by rw [← hS.neg u a, h, hS.neg], fun h => by rw [h]⟩
  unfold dl9
  exact if_congr (and_congr (inj _ _) (and_congr (inj _ _) (inj _ _))) rfl rfl

theorem v9_fd (hV : Vx X dS V) (hL : Vx X dS L) : ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∃ A : ℝ, 0 ≤ A ∧ Fd dS c K A (v9 V L) := by
  obtain ⟨c₁, hc₁, K₁, A₁, hA₁, h₁⟩ := hV.fd
  obtain ⟨c₂, hc₂, K₂, A₂, hA₂, h₂⟩ := hL.ln2
  have hc : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  set K₃ := Fintype.card (Fin 3) * K₁ + K₂ with hK₃
  set A₃ := A₁ * A₂ ^ Fintype.card (Fin 3) with hA₃'
  have hA₃ : 0 ≤ A₃ := by positivity
  refine ⟨min c₁ c₂, hc, Fintype.card (Fin 3 ⊕ Fin 3) * K₃, A₃, hA₃, fun z r s => ?_⟩
  have w0 : 0 ≤ wg dS z := zero_le_one.trans (one_le_wg z)
  by_cases q : (z 6).1 = (z 3).1 ∧ (z 7).1 = (z 4).1 ∧ (z 8).1 = (z 5).1
  swap
  · have e : v9 V L z = 0 := by
      unfold v9 dl9
      rw [if_neg q, zero_smul]
    rw [e, n3_zero]; positivity
  have e : v9 V L z = V ![z 3, z 4, z 5] * (L ![z 6, z 0] * L ![z 7, z 1] * L ![z 8, z 2]) := by
    unfold v9 dl9
    rw [if_pos q, one_smul]
  obtain ⟨q0, q1, q2⟩ := q
  let L' : Fin 3 → (Fin 2 → S × LieIdx N) → T3 := fun i p => L ![((p 0).1, (![z 6, z 7, z 8] i).2), p 1]
  have hL' : ∀ i, Ln dS (min c₁ c₂) K₂ A₂ (L' i) := fun i a b =>
    (h₂.weak hA₂ (min_le_right c₁ c₂)) (a.1, (![z 6, z 7, z 8] i).2) b
  have hd := fd_dress hc.le hA₁ hA₂ (h₁.weak hA₁ (min_le_left _ _) le_rfl le_rfl) hL'
  let m : Fin 3 ⊕ Fin 3 → Fin 9 := Sum.elim ![3, 4, 5] ![0, 1, 2]
  have e' : dvx V L' (fun r => z (m r)) = v9 V L z := by
    rw [e]
    unfold dvx
    rw [Fin.prod_univ_three]
    have k0 : ((z 3).1, (z 6).2) = z 6 := Prod.ext q0.symm rfl
    have k1 : ((z 4).1, (z 7).2) = z 7 := Prod.ext q1.symm rfl
    have k2 : ((z 5).1, (z 8).2) = z 8 := Prod.ext q2.symm rfl
    refine congrArg₂ (· * ·) (congrArg V ?_) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg L ?_) (congrArg L ?_)) (congrArg L ?_))
    · funext r; fin_cases r <;> rfl
    · funext r; fin_cases r; exacts [k0, rfl]
    · funext r; fin_cases r; exacts [k1, rfl]
    · funext r; fin_cases r; exacts [k2, rfl]
  have hm : ∀ r : Fin 9, ∃ a, (z (m a)).1 = (z r).1 := fun r => by
    fin_cases r
    exacts [⟨.inr 0, rfl⟩, ⟨.inr 1, rfl⟩, ⟨.inr 2, rfl⟩, ⟨.inl 0, rfl⟩, ⟨.inl 1, rfl⟩, ⟨.inl 2, rfl⟩, ⟨.inl 0, q0.symm⟩, ⟨.inl 1, q1.symm⟩, ⟨.inl 2, q2.symm⟩]
  obtain ⟨a, ha⟩ := hm r
  obtain ⟨b, hb⟩ := hm s
  have h := hd (fun r => z (m r)) a b
  rw [e'] at h
  refine h.trans ?_
  show A₃ * wg dS (fun r => z (m r)) ^ K₃ * Real.exp (-(min c₁ c₂ * enorm4 (dS.pos (z (m a)).1 - dS.pos (z (m b)).1))) ≤ _
  rw [ha, hb, pow_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (one_le_wg _)) (wg_comp m z) _) hA₃) (Real.exp_pos _).le

theorem v9_vok (hS : SOk dS) (hV : Vx X dS V) (hL : Vx X dS L) (rV : Rt X V) (rL : Rt X L) : VOk X dS fun _ : Unit => v9 V L := by
  refine vok_of ?_ ?_ (v9_fd hV hL)
  · have h := ((hV.cv.mul ((hL.cv.mul hL.cv).mul hL.cv)).equiv e9).smul (dl9_shift hS)
    refine (congrArg (Cv X dS) (funext fun c => ?_)).mp h
    exact congrArg (fun y : T3 => dl9 (fun r => (c r).1) • y) (v9_core (V := V) (L := L) c).symm
  · have h := ((rV.mul ((rL.mul rL).mul rL)).equiv e9).smul dl9
    refine (congrArg (Rt X) (funext fun c => ?_)).mp h
    exact congrArg (fun y : T3 => dl9 (fun r => (c r).1) • y) (v9_core (V := V) (L := L) c).symm

end YMFlow.M3.Proofs.Ends
