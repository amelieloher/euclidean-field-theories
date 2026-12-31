module

public import YMFlow.M3.Proofs.Ends.Dress

/-!
# l.ends, helper: functions of finitely many slots with exponential decay, and sums over some of the slots

`Fd dS c K A D`: the function `D` of the slots decays exponentially in the distance of any two slots, with a power of the positions and the
amplitude `A`. Two such functions which share a slot have such a product (`Fd.glue`), and the sum over some of the slots is again such a
function (`Fd.fold`), with an amplitude linear in `A`. `Vx` is a covariant function of this kind, `Tp` a covariant function of polynomial
growth. The sum over the slots in which a `Vx` is contracted with a covariant function is a `Vx` (`Vx.fold`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.Lib.Ward
open YMFlow.Lib.Taylor (phT)
open YMFlow.Lib.Misc (enorm4_nonneg)

variable {N : ℕ} {S : Type} {X : Lie N} {dS : SiteData S} {cp : S → Pt ℤ} {I J I₁ I₂ : Type}

/-- Exponential decay in the distance of any two slots. -/
@[expose] def Fd [Fintype I] (dS : SiteData S) (c : ℝ) (K : ℕ) (A : ℝ) (D : (I → S × LieIdx N) → T3) : Prop :=
  ∀ g r s, n3 (D g) ≤ A * wg dS g ^ K * Real.exp (-(c * enorm4 (dS.pos (g r).1 - dS.pos (g s).1)))

/-- The bound by a power of the positions. -/
@[expose] def Gb [Fintype I] (dS : SiteData S) (K : ℕ) (A : ℝ) (G : (I → S × LieIdx N) → T3) : Prop :=
  ∀ g, n3 (G g) ≤ A * wg dS g ^ K

theorem wg_pow_le [Fintype I] (g : I → S × LieIdx N) {K L : ℕ} (h : K ≤ L) : wg dS g ^ K ≤ wg dS g ^ L :=
  pow_le_pow_right₀ (one_le_wg g) h

theorem wg_pow_nonneg [Fintype I] (g : I → S × LieIdx N) (K : ℕ) : 0 ≤ wg dS g ^ K :=
  pow_nonneg (zero_le_one.trans (one_le_wg g)) K

theorem slot_le_wg [Fintype I] (g : I → S × LieIdx N) (r : I) : 1 + enorm4 (dS.pos (g r).1) ≤ wg dS g := by
  have := wg_pull (dS := dS) (e := fun _ : Fin 1 => r) (fun a b _ => Subsingleton.elim a b) g
  refine le_trans (le_of_eq ?_) this
  unfold wg; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]

theorem wg_comp [Fintype I] [Fintype J] (e : J → I) (g : I → S × LieIdx N) :
    wg dS (fun r => g (e r)) ≤ wg dS g ^ Fintype.card J := by
  rw [← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun r _ => by have := enorm4_nonneg (dS.pos (g (e r)).1); positivity) fun r _ => slot_le_wg g (e r)

namespace Gb

variable [Fintype I] [Fintype J] {K L : ℕ} {A B : ℝ} {G G' : (I → S × LieIdx N) → T3}

theorem weak (h : Gb dS K A G) (hA : 0 ≤ A) (hK : K ≤ L) (hB : A ≤ B) : Gb dS L B G := fun g =>
  (h g).trans (mul_le_mul hB (wg_pow_le g hK) (wg_pow_nonneg g K) (hA.trans hB))

theorem mul (h : Gb dS K A G) (h' : Gb dS L B G') (hA : 0 ≤ A) : Gb dS (K + L) (A * B) fun g => G g * G' g := fun g => by
  refine (n3_mul_le _ _).trans ((mul_le_mul (h g) (h' g) (n3_nonneg _) (mul_nonneg hA (wg_pow_nonneg g K))).trans (le_of_eq ?_))
  rw [pow_add]; ring

theorem pull (h : Gb dS K A G) (hA : 0 ≤ A) (e : I → J) : Gb dS (Fintype.card I * K) A fun g : J → S × LieIdx N => G fun r => g (e r) := fun g => by
  refine (h _).trans (mul_le_mul_of_nonneg_left ?_ hA)
  rw [pow_mul]
  exact pow_le_pow_left₀ (zero_le_one.trans (one_le_wg _)) (wg_comp e g) K

theorem add (h : Gb dS K A G) (h' : Gb dS K B G') : Gb dS K (A + B) fun g => G g + G' g := fun g =>
  (n3_add_le _ _).trans ((add_le_add (h g) (h' g)).trans (le_of_eq (by ring)))

end Gb

namespace Fd

variable [Fintype I] [Fintype J] [Fintype I₁] [Fintype I₂] {c c' : ℝ} {K K' : ℕ} {A A' : ℝ} {D D' : (I → S × LieIdx N) → T3}

theorem weak (h : Fd dS c K A D) (hA : 0 ≤ A) (hc : c' ≤ c) (hK : K ≤ K') (hA' : A ≤ A') : Fd dS c' K' A' D := fun g r s => by
  refine (h g r s).trans ?_
  refine mul_le_mul (mul_le_mul hA' (wg_pow_le g hK) (wg_pow_nonneg g K) (hA.trans hA')) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    (mul_nonneg (hA.trans hA') (wg_pow_nonneg g K'))
  exact neg_le_neg (mul_le_mul_of_nonneg_right hc (enorm4_nonneg _))

theorem mul (h : Fd dS c K A D) (h' : Gb dS K' A' D') (hA : 0 ≤ A) : Fd dS c (K + K') (A * A') fun g => D g * D' g := fun g r s => by
  refine (n3_mul_le _ _).trans ((mul_le_mul (h g r s) (h' g) (n3_nonneg _)
    (mul_nonneg (mul_nonneg hA (wg_pow_nonneg g K)) (Real.exp_pos _).le)).trans (le_of_eq ?_))
  rw [pow_add]; ring

/-- A weight with a polynomial bound. -/
theorem smul (h : Fd dS c K A D) {w : (I → S × LieIdx N) → ℝ} (hA' : 0 ≤ A') (hw : ∀ g, |w g| ≤ A' * wg dS g ^ K') :
    Fd dS c (K + K') (A * A') fun g => w g • D g := fun g r s => by
  rw [n3_smul]
  refine (mul_le_mul (hw g) (h g r s) (n3_nonneg _) (mul_nonneg hA' (wg_pow_nonneg g K'))).trans (le_of_eq ?_)
  rw [pow_add]; ring

theorem add (h : Fd dS c K A D) (h' : Fd dS c K A' D') : Fd dS c K (A + A') fun g => D g + D' g := fun g r s =>
  (n3_add_le _ _).trans ((add_le_add (h g r s) (h' g r s)).trans (le_of_eq (by ring)))

theorem gb [Nonempty I] (h : Fd dS c K A D) : Gb dS K A D := fun g => by
  have r : I := Classical.arbitrary I
  have h1 := h g r r
  rwa [sub_self, YMFlow.Lib.Misc.enorm4_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] at h1

/-- **Two functions with a common slot.** -/
theorem glue {D₁ : (I₁ → S × LieIdx N) → T3} {D₂ : (I₂ → S × LieIdx N) → T3} (h₁ : Fd dS c K A D₁) (h₂ : Fd dS c K' A' D₂) (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hc : 0 ≤ c) (e₁ : I₁ → I) (e₂ : I₂ → I) {a : I₁} {b : I₂} (hab : e₁ a = e₂ b) (hcov : ∀ r, (∃ x, e₁ x = r) ∨ ∃ x, e₂ x = r) :
    Fd dS c (Fintype.card I₁ * K + Fintype.card I₂ * K') (A * A') fun g : I → S × LieIdx N => D₁ (fun r => g (e₁ r)) * D₂ fun r => g (e₂ r) := by
  intro g r s
  have w₁ := h₁ fun r => g (e₁ r)
  have w₂ := h₂ fun r => g (e₂ r)
  set P₁ := A * wg dS (fun r => g (e₁ r)) ^ K with hP₁
  set P₂ := A' * wg dS (fun r => g (e₂ r)) ^ K' with hP₂
  have p₁ : 0 ≤ P₁ := mul_nonneg hA (wg_pow_nonneg _ _)
  have p₂ : 0 ≤ P₂ := mul_nonneg hA' (wg_pow_nonneg _ _)
  have e0 : ∀ x : Dir → ℝ, Real.exp (-(c * enorm4 x)) ≤ 1 := fun x =>
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc (enorm4_nonneg x)))
  have q₁ : n3 (D₁ fun r => g (e₁ r)) ≤ P₁ := (w₁ a a).trans (mul_le_of_le_one_right p₁ (e0 _))
  have q₂ : n3 (D₂ fun r => g (e₂ r)) ≤ P₂ := (w₂ b b).trans (mul_le_of_le_one_right p₂ (e0 _))
  have key : n3 (D₁ fun r => g (e₁ r)) * n3 (D₂ fun r => g (e₂ r)) ≤ P₁ * P₂ * Real.exp (-(c * enorm4 (dS.pos (g r).1 - dS.pos (g s).1))) := by
    have mix : ∀ (x : I₁) (y : I₂), n3 (D₁ fun r => g (e₁ r)) * n3 (D₂ fun r => g (e₂ r)) ≤
        P₁ * P₂ * Real.exp (-(c * enorm4 (dS.pos (g (e₁ x)).1 - dS.pos (g (e₂ y)).1))) := fun x y => by
      have h1 := w₁ x a
      have h2 := w₂ b y
      refine (mul_le_mul h1 h2 (n3_nonneg _) (mul_nonneg p₁ (Real.exp_pos _).le)).trans ?_
      have h3 : dS.pos (g (e₁ x)).1 - dS.pos (g (e₂ y)).1 =
          (dS.pos (g (e₁ x)).1 - dS.pos (g (e₁ a)).1) + (dS.pos (g (e₂ b)).1 - dS.pos (g (e₂ y)).1) := by rw [hab]; abel
      have h4 := mul_le_mul_of_nonneg_left (YMFlow.Lib.Taylor.enorm4_add_le (dS.pos (g (e₁ x)).1 - dS.pos (g (e₁ a)).1)
        (dS.pos (g (e₂ b)).1 - dS.pos (g (e₂ y)).1)) hc
      rw [← h3] at h4
      rw [mul_mul_mul_comm, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (mul_nonneg p₁ p₂)
    rcases hcov r with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rcases hcov s with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · refine (mul_le_mul (w₁ x y) q₂ (n3_nonneg _) (mul_nonneg p₁ (Real.exp_pos _).le)).trans (le_of_eq (by ring))
    · exact mix x y
    · rw [YMFlow.Lib.Misc.enorm4_sub_comm]; exact mix y x
    · refine (mul_le_mul q₁ (w₂ x y) (n3_nonneg _) p₁).trans (le_of_eq (by ring))
  refine (n3_mul_le _ _).trans (key.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le))
  have hw : 0 ≤ wg dS g := zero_le_one.trans (one_le_wg g)
  have k₁ : P₁ ≤ A * wg dS g ^ (Fintype.card I₁ * K) := by
    rw [hP₁, pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (one_le_wg _)) (wg_comp e₁ g) K) hA
  have k₂ : P₂ ≤ A' * wg dS g ^ (Fintype.card I₂ * K') := by
    rw [hP₂, pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (one_le_wg _)) (wg_comp e₂ g) K') hA'
  refine (mul_le_mul k₁ k₂ p₂ (mul_nonneg hA (pow_nonneg hw _))).trans (le_of_eq ?_)
  rw [pow_add]; ring

/-- The slots of a function read from other slots (onto). -/
theorem pull (h : Fd dS c K A D) (hA : 0 ≤ A) {e : I → J} (he : Function.Surjective e) :
    Fd dS c (Fintype.card I * K) A fun g : J → S × LieIdx N => D fun r => g (e r) := fun g r s => by
  obtain ⟨x, rfl⟩ := he r
  obtain ⟨y, rfl⟩ := he s
  refine (h _ x y).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hA) (Real.exp_pos _).le)
  rw [pow_mul]
  exact pow_le_pow_left₀ (zero_le_one.trans (one_le_wg _)) (wg_comp e g) K

variable (N dS) in
/-- The decay from a given slot, linearly in the amplitude. -/
theorem dec [Nonempty I] (hc : 0 < c) (K : ℕ) : ∃ c' : ℝ, 0 < c' ∧ ∃ K' : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (A : ℝ) (D : (I → S × LieIdx N) → T3), 0 ≤ A → Fd dS c K A D → Dec dS c' K' (C * A) D := by
  classical
  obtain ⟨r₁⟩ : Nonempty I := inferInstance
  set E : List (I × I) := (Finset.univ : Finset I).toList.map fun r => (r, r₁) with hE
  have hR : ∀ r, Reach E r₁ r := fun r =>
    Relation.ReflTransGen.single (Or.inr (List.mem_map.2 ⟨r, Finset.mem_toList.2 (Finset.mem_univ r), rfl⟩))
  have hn : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  obtain ⟨c', hc', K', C, hC, h⟩ := ed_dec N dS hR (show 0 < c / Fintype.card I by positivity) K
  refine ⟨c', hc', K', C, hC, fun A D hA hD => h A D hA fun g => ?_⟩
  refine (exp_prod (mul_nonneg hA (wg_pow_nonneg g K)) hc.le _ fun r => hD g r r₁).trans (le_of_eq ?_)
  congr 1
  rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
  congr 3
  unfold el
  rw [hE, List.map_map]
  exact (Finset.sum_map_toList _ _).symm

end Fd

theorem Dec.fd [Fintype I] {c : ℝ} {K : ℕ} {A : ℝ} {D : (I → S × LieIdx N) → T3} (h : Dec dS c K A D) (hA : 0 ≤ A) : Fd dS c K A D := fun g r s => by
  refine (h g s r).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ K) hA) (Real.exp_pos _).le)
  · have := enorm4_nonneg (dS.pos (g s).1); positivity
  · exact slot_le_wg g s

/-! ## The sum over some of the slots -/

variable (N dS) in
/-- The exponential decay from `x` as a summable function of the label, with a power of the position of `x`. -/
theorem exp_slot (hw : IsWt (wS (N := N) dS)) {c : ℝ} (hc : 0 < c) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (x : Dir → ℝ),
    (Summable fun p : S × LieIdx N => Real.exp (-(c * enorm4 (dS.pos p.1 - x)))) ∧
      ∑' p : S × LieIdx N, Real.exp (-(c * enorm4 (dS.pos p.1 - x))) ≤ B * (1 + enorm4 x) ^ 6 := by
  obtain ⟨C, hC, hCe⟩ := YMFlow.Lib.Series.one_add_pow_le_exp (b := c) hc 6
  refine ⟨C * IsWt.Z (wS (N := N) dS), mul_nonneg hC (tsum_nonneg fun p => inv_nonneg.2 (hw.pow_pos p 6).le), fun x => ?_⟩
  have hx := enorm4_nonneg x
  have h := hw.summable_of (f := fun p : S × LieIdx N => Real.exp (-(c * enorm4 (dS.pos p.1 - x)))) (fun p => (Real.exp_pos _).le)
    (C := C * (1 + enorm4 x) ^ 6) fun p => by
      have h1 := enorm4_nonneg (dS.pos p.1 - x)
      have h2 : wS dS p ≤ (1 + enorm4 (dS.pos p.1 - x)) * (1 + enorm4 x) := by
        have h3 := YMFlow.Lib.Taylor.enorm4_add_le (dS.pos p.1 - x) x
        rw [sub_add_cancel] at h3
        unfold wS; nlinarith [mul_nonneg h1 hx]
      have h4 : wS dS p ^ 6 ≤ C * Real.exp (c * enorm4 (dS.pos p.1 - x)) * (1 + enorm4 x) ^ 6 := by
        refine (pow_le_pow_left₀ (hw.pos p).le h2 6).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (hCe _ h1) (by positivity)
      refine (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le).trans (le_of_eq ?_)
      have h5 : Real.exp (-(c * enorm4 (dS.pos p.1 - x))) * Real.exp (c * enorm4 (dS.pos p.1 - x)) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linear_combination (C * (1 + enorm4 x) ^ 6) * h5
  exact ⟨h.1, h.2.trans (le_of_eq (by ring))⟩

variable (N dS I J) in
/-- **The sum over the slots `J`**: absolutely convergent, with exponential decay in the other slots, linearly in the amplitude. -/
theorem Fd.fold [Fintype I] [Fintype J] [Nonempty I] (hw : IsWt (wS (N := N) dS)) {c : ℝ} (hc : 0 < c) (K : ℕ) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ K' : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ) (D : (I ⊕ J → S × LieIdx N) → T3), 0 ≤ A → Fd dS c K A D →
      (∀ x : I → S × LieIdx N, Sm fun y : J → S × LieIdx N => D (Sum.elim x y)) ∧
        Fd dS c' K' (C * A) fun x : I → S × LieIdx N => ∑' y : J → S × LieIdx N, D (Sum.elim x y) := by
  classical
  obtain ⟨c₁, hc₁, K₁, C₁, hC₁, h₁⟩ := Fd.dec N dS (I := I ⊕ J) hc K
  set a := c₁ / Fintype.card (I ⊕ J) with ha
  have ha0 : 0 < a := by
    have : (0 : ℝ) < Fintype.card (I ⊕ J) := by exact_mod_cast Fintype.card_pos
    positivity
  obtain ⟨B, hB, hb⟩ := exp_slot N dS hw ha0
  refine ⟨a, ha0, K₁ + 6 * Fintype.card J, C₁ * B ^ Fintype.card J, by positivity, fun A D hA hD => ?_⟩
  have hd := h₁ A D hA hD
  have hA1 : 0 ≤ C₁ * A := mul_nonneg hC₁ hA
  set f : I → (I → S × LieIdx N) → S × LieIdx N → ℝ := fun s x p => Real.exp (-(a * enorm4 (dS.pos p.1 - dS.pos (x s).1))) with hf
  have hp : ∀ (x : I → S × LieIdx N) (r s : I) (y : J → S × LieIdx N), n3 (D (Sum.elim x y)) ≤
      C₁ * A * (1 + enorm4 (dS.pos (x s).1)) ^ K₁ * f s x (x r) * ∏ j, f s x (y j) := fun x r s y => by
    have hs := enorm4_nonneg (dS.pos (x s).1)
    refine (exp_prod (I := I ⊕ J) (by positivity) hc₁.le _ fun q => hd (Sum.elim x y) (.inl s) q).trans ?_
    rw [Fintype.prod_sum_type, mul_assoc (C₁ * A * _)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)) (by positivity)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Finset.prod_le_one (fun _ _ => (Real.exp_pos _).le) fun q _ =>
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ha0.le (enorm4_nonneg _))))
  have P := fun (s : I) (x : I → S × LieIdx N) => pi_sum (I := J) (fun _ => f s x) (fun _ _ => (Real.exp_pos _).le) fun _ => (hb (dS.pos (x s).1)).1
  refine ⟨fun x => ?_, fun x r s => ?_⟩
  · obtain ⟨s⟩ : Nonempty I := inferInstance
    exact Sm.of_le ((P s x).1.mul_left _) (hp x s s)
  · have hs := enorm4_nonneg (dS.pos (x s).1)
    have h1 := (P s x).1.mul_left (C₁ * A * (1 + enorm4 (dS.pos (x s).1)) ^ K₁ * f s x (x r))
    have hm : Sm fun y : J → S × LieIdx N => D (Sum.elim x y) := Sm.of_le h1 (hp x r s)
    refine (n3_tsum_le hm).trans ((Summable.tsum_le_tsum (hp x r s) hm h1).trans ?_)
    rw [tsum_mul_left]
    have h2 : ∑' y : J → S × LieIdx N, ∏ j, f s x (y j) ≤ (B * (1 + enorm4 (dS.pos (x s).1)) ^ 6) ^ Fintype.card J := by
      refine (P s x).2.trans ?_
      rw [← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => tsum_nonneg fun _ => (Real.exp_pos _).le) fun _ _ => (hb _).2
    have h3 : (1 + enorm4 (dS.pos (x s).1)) ^ (K₁ + 6 * Fintype.card J) ≤ wg dS x ^ (K₁ + 6 * Fintype.card J) :=
      pow_le_pow_left₀ (by positivity) (slot_le_wg x s) _
    have h4 : 0 ≤ f s x (x r) := (Real.exp_pos _).le
    calc C₁ * A * (1 + enorm4 (dS.pos (x s).1)) ^ K₁ * f s x (x r) * ∑' y : J → S × LieIdx N, ∏ j, f s x (y j)
        ≤ C₁ * A * (1 + enorm4 (dS.pos (x s).1)) ^ K₁ * f s x (x r) * (B * (1 + enorm4 (dS.pos (x s).1)) ^ 6) ^ Fintype.card J :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C₁ * B ^ Fintype.card J * A * (1 + enorm4 (dS.pos (x s).1)) ^ (K₁ + 6 * Fintype.card J) * f s x (x r) := by
          rw [mul_pow, ← pow_mul, pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) h4

end YMFlow.M3.Proofs.Ends
