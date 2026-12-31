module

public import YMFlow.Lib.Ward.RV10
public import YMFlow.Lib.Misc.RL2
public import YMFlow.Lib.Taylor.Taylor06

/-!
# l.compare: exponential decay of graphs and their summability

`DU dS P`: the function `P` of finitely many slots decays exponentially in the spread `dia` of its sites, with a
polynomial factor in the position of any one of them. Vertices have it (`du_of_vok`), and a function with `DU` is
absolutely summable over the configurations with one slot in a bounded set (`DU.sm`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {S ι : Type} [Fintype ι]

/-- The spread of the sites of a configuration. -/
@[expose] def dia (dS : SiteData S) (s : ι → S × LieIdx N) : ℝ := ∑ r, ∑ r', enorm4 (dS.pos (s r).1 - dS.pos (s r').1)

theorem dia_nonneg (dS : SiteData S) (s : ι → S × LieIdx N) : 0 ≤ dia dS s :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => YMFlow.Lib.Misc.enorm4_nonneg _

theorem le_dia (dS : SiteData S) (s : ι → S × LieIdx N) (r r' : ι) :
    enorm4 (dS.pos (s r).1 - dS.pos (s r').1) ≤ dia dS s :=
  (Finset.single_le_sum (f := fun r' => enorm4 (dS.pos (s r).1 - dS.pos (s r').1))
    (fun _ _ => YMFlow.Lib.Misc.enorm4_nonneg _) (Finset.mem_univ r')).trans
    (Finset.single_le_sum (f := fun r => ∑ r', enorm4 (dS.pos (s r).1 - dS.pos (s r').1))
      (fun _ _ => Finset.sum_nonneg fun _ _ => YMFlow.Lib.Misc.enorm4_nonneg _) (Finset.mem_univ r))

/-- The sum of the distances of the sites from the origin. -/
@[expose] def wt (dS : SiteData S) (s : ι → S × LieIdx N) : ℝ := ∑ r, enorm4 (dS.pos (s r).1)

theorem wt_nonneg (dS : SiteData S) (s : ι → S × LieIdx N) : 0 ≤ wt dS s :=
  Finset.sum_nonneg fun _ _ => YMFlow.Lib.Misc.enorm4_nonneg _

theorem le_wt (dS : SiteData S) (s : ι → S × LieIdx N) (r : ι) : enorm4 (dS.pos (s r).1) ≤ wt dS s :=
  Finset.single_le_sum (f := fun r => enorm4 (dS.pos (s r).1)) (fun _ _ => YMFlow.Lib.Misc.enorm4_nonneg _) (Finset.mem_univ r)

/-- Polynomial growth of a family, with the factor `Λ`. -/
@[expose] def PG {κ : Type} (dS : SiteData S) (Λ : κ → ℝ) (P : κ → (ι → S × LieIdx N) → T3) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℕ, ∀ i s, n3 (P i s) ≤ C * Λ i * (1 + wt dS s) ^ K

/-- Exponential decay of a family in the spread, with a polynomial factor and the factor `Λ`. -/
@[expose] def DU {κ : Type} (dS : SiteData S) (Λ : κ → ℝ) (P : κ → (ι → S × LieIdx N) → T3) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℕ, ∀ i s, n3 (P i s) ≤ C * Λ i * (1 + wt dS s) ^ K * Real.exp (-(c * dia dS s))

/-- The triangle inequality along one site. -/
theorem enorm4_tri (x y z : Dir → ℝ) : enorm4 (x - z) ≤ enorm4 (x - y) + enorm4 (y - z) := by
  have := YMFlow.Lib.Taylor.enorm4_add_le (x - y) (y - z)
  rwa [sub_add_sub_cancel] at this

/-- The spread is at most the square of the number of slots times a bound of the distances. -/
theorem dia_le (dS : SiteData S) (s : ι → S × LieIdx N) {D : ℝ} (h : ∀ a b, enorm4 (dS.pos (s a).1 - dS.pos (s b).1) ≤ D) :
    dia dS s ≤ (Fintype.card ι : ℝ) ^ 2 * D := by
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h a b).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- A vertex decays in the spread of its sites. -/
theorem du_of_vok {κ : Type} {X : Lie N} {dS : SiteData S} {m : ℕ} {V : κ → (Fin (m + 1) → S × LieIdx N) → T3} (h : VOk X dS V)
    (hF : SOk dS) (hE : FinCell dS) : DU dS (fun _ => 1) V := by
  obtain ⟨c, hc, C, hC, K, hb⟩ := h.dec_unif hF hE
  have hm : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
  refine ⟨c / (2 * ((m + 1 : ℕ) : ℝ) ^ 2), div_pos hc hm, C, hC, K, fun i s => ?_⟩
  obtain ⟨q, -, hq⟩ := Finset.exists_max_image Finset.univ (fun q => enorm4 (dS.pos (s q).1 - dS.pos (s 0).1)) ⟨0, Finset.mem_univ 0⟩
  have h1 : dia dS s ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * (2 * enorm4 (dS.pos (s q).1 - dS.pos (s 0).1)) := by
    have := dia_le dS s (D := 2 * enorm4 (dS.pos (s q).1 - dS.pos (s 0).1)) fun a b => by
      have h3 := YMFlow.Lib.Misc.enorm4_sub_comm (dS.pos (s b).1) (dS.pos (s 0).1)
      linarith [enorm4_tri (dS.pos (s a).1) (dS.pos (s 0).1) (dS.pos (s b).1), hq a (Finset.mem_univ a), hq b (Finset.mem_univ b)]
    rwa [Fintype.card_fin] at this
  have h0 := YMFlow.Lib.Misc.enorm4_nonneg (dS.pos (s 0).1)
  rw [mul_one]
  refine (hb i (fun a => (s a).1) (fun a => (s a).2) 0 q).trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith) (by linarith [le_wt dS s 0]) K) hC) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    (mul_nonneg hC (pow_nonneg (by linarith [wt_nonneg dS s]) _)))
  rw [neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ hm]
  nlinarith

section Rules

variable {κ : Type} {dS : SiteData S} {Λ Λ' : κ → ℝ} {P Q : κ → (ι → S × LieIdx N) → T3}

theorem PG.mul (h : PG dS Λ P) (h' : PG dS Λ' Q) (hΛ : ∀ i, 0 ≤ Λ i) : PG dS (fun i => Λ i * Λ' i) fun i s => P i s * Q i s := by
  obtain ⟨C, hC, K, hb⟩ := h
  obtain ⟨C', hC', K', hb'⟩ := h'
  refine ⟨C * C', mul_nonneg hC hC', K + K', fun i s => (n3_mul_le _ _).trans ?_⟩
  have h1 : 0 ≤ 1 + wt dS s := by linarith [wt_nonneg dS s]
  calc n3 (P i s) * n3 (Q i s) ≤ C * Λ i * (1 + wt dS s) ^ K * (C' * Λ' i * (1 + wt dS s) ^ K') :=
        mul_le_mul (hb i s) (hb' i s) (n3_nonneg _) (mul_nonneg (mul_nonneg hC (hΛ i)) (pow_nonneg h1 _))
    _ = _ := by rw [pow_add]; ring

theorem DU.mul (h : DU dS Λ P) (h' : PG dS Λ' Q) (hΛ : ∀ i, 0 ≤ Λ i) : DU dS (fun i => Λ i * Λ' i) fun i s => P i s * Q i s := by
  obtain ⟨c, hc, C, hC, K, hb⟩ := h
  obtain ⟨C', hC', K', hb'⟩ := h'
  refine ⟨c, hc, C * C', mul_nonneg hC hC', K + K', fun i s => (n3_mul_le _ _).trans ?_⟩
  have h1 : 0 ≤ 1 + wt dS s := by linarith [wt_nonneg dS s]
  calc n3 (P i s) * n3 (Q i s) ≤ C * Λ i * (1 + wt dS s) ^ K * Real.exp (-(c * dia dS s)) * (C' * Λ' i * (1 + wt dS s) ^ K') :=
        mul_le_mul (hb i s) (hb' i s) (n3_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg hC (hΛ i)) (pow_nonneg h1 _)) (Real.exp_pos _).le)
    _ = _ := by rw [pow_add]; ring

theorem DU.of_le (h : DU dS Λ P) {a : ℝ} (ha : 0 ≤ a) (hQ : ∀ i s, n3 (Q i s) ≤ a * n3 (P i s)) : DU dS Λ Q := by
  obtain ⟨c, hc, C, hC, K, hb⟩ := h
  refine ⟨c, hc, a * C, mul_nonneg ha hC, K, fun i s => (hQ i s).trans ((mul_le_mul_of_nonneg_left (hb i s) ha).trans (le_of_eq ?_))⟩
  ring

end Rules

/-- A product over the slots of a summable function is summable over the configurations. -/
theorem summable_slots {A : Type} {f : A → ℝ} (hf : Summable f) (h0 : ∀ a, 0 ≤ f a) : Summable fun s : ι → A => ∏ r, f (s r) := by
  classical
  refine summable_of_sum_le (c := ∏ _r : ι, ∑' a, f a) (fun s => Finset.prod_nonneg fun r _ => h0 _) fun u => ?_
  have h1 : u ⊆ Fintype.piFinset fun r => u.image fun s => s r := fun s hs =>
    Fintype.mem_piFinset.2 fun r => Finset.mem_image_of_mem (fun s => s r) hs
  refine (Finset.sum_le_sum_of_subset_of_nonneg h1 fun s _ _ => Finset.prod_nonneg fun r _ => h0 _).trans ?_
  rw [← Finset.prod_univ_sum]
  exact Finset.prod_le_prod (fun r _ => Finset.sum_nonneg fun _ _ => h0 _) fun r _ => hf.sum_le_tsum _ fun _ _ => h0 _

/-- Polynomials are absorbed by exponentials. -/
theorem pow_le_exp (K : ℕ) {c : ℝ} (hc : 0 < c) : ∃ A : ℝ, 0 ≤ A ∧ ∀ d : ℝ, 0 ≤ d → (1 + d) ^ K ≤ A * Real.exp (c * d) := by
  refine ⟨(K.factorial : ℝ) / c ^ K * Real.exp c, by positivity, fun d hd => ?_⟩
  have h := Real.pow_div_factorial_le_exp (c * (1 + d)) (by positivity) K
  rw [div_le_iff₀ (by positivity), mul_pow, mul_add, mul_one, Real.exp_add] at h
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- **Summability.** A family with exponential decay is absolutely summable over the configurations with one slot in
a bounded set, with the sum at most a constant times `Λ`. -/
theorem DU.sm {κ : Type} {dS : SiteData S} (hF : SOk dS) (hE : FinCell dS) {Λ : κ → ℝ} {P : κ → (ι → S × LieIdx N) → T3}
    (h : DU dS Λ P) (hΛ : ∀ i, 0 ≤ Λ i) (r₀ : ι) {q : S → Prop}
    [DecidablePred q] {B : ℝ} (hq : ∀ x, q x → enorm4 (dS.pos x) ≤ B) : ∃ A : ℝ, 0 ≤ A ∧ ∀ i,
      (Sm fun s => if q (s r₀).1 then P i s else 0) ∧ ∑' s, n3 (if q (s r₀).1 then P i s else 0) ≤ A * Λ i := by
  obtain ⟨c, hc, C, hC, K, hb⟩ := h
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  obtain ⟨A, hA, hAb⟩ := pow_le_exp K (half_pos hc)
  have hs : Summable fun p : S × LieIdx N => Real.exp (-(c / 2 * enorm4 (dS.pos p.1 - 0))) := by
    have := (summable_sites hF hE (half_pos hc) 0).mul_of_nonneg (summable_of_hasFiniteSupport (Set.toFinite _) :
      Summable fun _ : LieIdx N => (1 : ℝ)) (fun _ => (Real.exp_pos _).le) fun _ => zero_le_one
    simpa using this
  have hS := summable_slots (ι := ι) hs fun _ => (Real.exp_pos _).le
  have key : ∀ i (s : ι → S × LieIdx N), n3 (if q (s r₀).1 then P i s else 0) ≤
      C * A * Real.exp (c * (n * |B|)) * Λ i * ∏ r, Real.exp (-(c / 2 * enorm4 (dS.pos (s r).1 - 0))) := fun i s => by
    by_cases h1 : q (s r₀).1
    · rw [if_pos h1]
      have h2 : wt dS s ≤ n * |B| + dia dS s := by
        have e : ∑ _r : ι, |B| = n * |B| := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have e2 : ∑ r, enorm4 (dS.pos (s r).1 - dS.pos (s r₀).1) ≤ dia dS s := Finset.sum_le_sum fun r _ =>
          Finset.single_le_sum (f := fun r' => enorm4 (dS.pos (s r).1 - dS.pos (s r').1))
            (fun _ _ => YMFlow.Lib.Misc.enorm4_nonneg _) (Finset.mem_univ r₀)
        rw [← e]
        refine le_trans ?_ (add_le_add_right e2 _)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun r _ => ?_
        have := enorm4_tri (dS.pos (s r).1) (dS.pos (s r₀).1) 0
        simp only [sub_zero] at this
        linarith [hq _ h1, le_abs_self B]
      have h3 : ∏ r, Real.exp (-(c / 2 * enorm4 (dS.pos (s r).1 - 0))) = Real.exp (-(c / 2 * wt dS s)) := by
        rw [← Real.exp_sum]
        simp only [sub_zero, wt, Finset.mul_sum, Finset.sum_neg_distrib]
      rw [h3]
      have hCL : 0 ≤ C * Λ i := mul_nonneg hC (hΛ i)
      calc n3 (P i s) ≤ C * Λ i * (1 + wt dS s) ^ K * Real.exp (-(c * dia dS s)) := hb i s
        _ ≤ C * Λ i * (A * Real.exp (c / 2 * wt dS s)) * Real.exp (c * (n * |B|) - c * wt dS s) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (hAb _ (wt_nonneg dS s)) hCL) (Real.exp_le_exp.2 (by nlinarith))
              (Real.exp_pos _).le (mul_nonneg hCL (by positivity))
        _ = C * A * Λ i * (Real.exp (c / 2 * wt dS s) * Real.exp (c * (n * |B|) - c * wt dS s)) := by ring
        _ = C * A * Λ i * (Real.exp (c * (n * |B|)) * Real.exp (-(c / 2 * wt dS s))) := by
            rw [← Real.exp_add, ← Real.exp_add]
            ring_nf
        _ = _ := by ring
    · rw [if_neg h1, n3_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (hΛ i)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  have hsum : ∀ i, Summable fun s : ι → S × LieIdx N => n3 (if q (s r₀).1 then P i s else 0) := fun i =>
    Summable.of_nonneg_of_le (fun _ => n3_nonneg _) (key i) (hS.mul_left _)
  refine ⟨C * A * Real.exp (c * (n * |B|)) * ∑' s : ι → S × LieIdx N, ∏ r, Real.exp (-(c / 2 * enorm4 (dS.pos (s r).1 - 0))),
    mul_nonneg (by positivity) (tsum_nonneg fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le), fun i => ⟨hsum i, ?_⟩⟩
  refine ((hsum i).tsum_le_tsum (key i) (hS.mul_left _)).trans (le_of_eq ?_)
  rw [tsum_mul_left]
  ring

section Two

variable {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]

theorem wt_sum (dS : SiteData S) (s : ι₁ ⊕ ι₂ → S × LieIdx N) :
    wt dS s = wt dS (fun r => s (.inl r)) + wt dS fun r => s (.inr r) := Fintype.sum_sum_type _

/-- **Two vertices and a link between them.** Two functions with exponential decay times a factor which decays in a
quantity `E` that controls, up to the spreads, the distance of a slot of the first from a slot of the second. -/
theorem DU.tensor {κ : Type} {dS : SiteData S} {Λ₁ Λ₂ Λ : κ → ℝ} {P₁ : κ → (ι₁ → S × LieIdx N) → T3} {P₂ : κ → (ι₂ → S × LieIdx N) → T3}
    {Q : κ → (ι₁ ⊕ ι₂ → S × LieIdx N) → T3} (h₁ : DU dS Λ₁ P₁) (h₂ : DU dS Λ₂ P₂) (hΛ₁ : ∀ i, 0 ≤ Λ₁ i) (hΛ₂ : ∀ i, 0 ≤ Λ₂ i)
    (hΛ : ∀ i, 0 ≤ Λ i) (E : (ι₁ ⊕ ι₂ → S × LieIdx N) → ℝ) {ρ c₀ : ℝ} (hc₀ : 0 < c₀) (hρ : 0 ≤ ρ) (hE0 : ∀ s, 0 ≤ E s)
    (hQ : ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℕ, ∀ i s, n3 (Q i s) ≤ C * Λ i * (1 + wt dS s) ^ K * Real.exp (-(c₀ * E s))) (a : ι₁) (a' : ι₂)
    (hE : ∀ s, enorm4 (dS.pos (s (.inl a)).1 - dS.pos (s (.inr a')).1) ≤
      ρ + E s + dia dS (fun r => s (.inl r)) + dia dS fun r => s (.inr r)) :
    DU dS (fun i => Λ₁ i * Λ₂ i * Λ i) fun i s => P₁ i (fun r => s (.inl r)) * P₂ i (fun r => s (.inr r)) * Q i s := by
  obtain ⟨c₁, hc₁, C₁, hC₁, K₁, hb₁⟩ := h₁
  obtain ⟨c₂, hc₂, C₂, hC₂, K₂, hb₂⟩ := h₂
  obtain ⟨C, hC, K, hb⟩ := hQ
  set c := min c₀ (min c₁ c₂) with hcdef
  have hc : 0 < c := lt_min hc₀ (lt_min hc₁ hc₂)
  have l0 : c ≤ c₀ := min_le_left _ _
  have l1 : c ≤ c₁ := (min_le_right _ _).trans (min_le_left _ _)
  have l2 : c ≤ c₂ := (min_le_right _ _).trans (min_le_right _ _)
  set n : ℝ := (Fintype.card (ι₁ ⊕ ι₂) : ℝ) ^ 2 * 2 + 1 with hn
  have hn0 : 0 < n := by positivity
  refine ⟨c / n, div_pos hc hn0, C₁ * C₂ * C * Real.exp (c * ρ), by positivity, K₁ + K₂ + K, fun i s => ?_⟩
  set d₁ := dia dS fun r => s (.inl r) with hd₁
  set d₂ := dia dS fun r => s (.inr r) with hd₂
  set w₁ := wt dS fun r => s (.inl r) with hw₁
  set w₂ := wt dS fun r => s (.inr r) with hw₂
  have hw : wt dS s = w₁ + w₂ := wt_sum dS s
  have p1 : 0 ≤ w₁ := wt_nonneg _ _
  have p2 : 0 ≤ w₂ := wt_nonneg _ _
  have q1 : 0 ≤ d₁ := dia_nonneg _ _
  have q2 : 0 ≤ d₂ := dia_nonneg _ _
  have hdia : dia dS s ≤ (Fintype.card (ι₁ ⊕ ι₂) : ℝ) ^ 2 * (2 * (d₁ + d₂) + ρ + E s) := dia_le dS s fun x y => by
    have hs' := hE s
    have hs'' := hs'
    rw [YMFlow.Lib.Misc.enorm4_sub_comm] at hs''
    have t1 : ∀ x y, enorm4 (dS.pos (s (.inl x)).1 - dS.pos (s (.inl y)).1) ≤ d₁ := fun x y => le_dia dS (fun r => s (.inl r)) x y
    have t2 : ∀ x y, enorm4 (dS.pos (s (.inr x)).1 - dS.pos (s (.inr y)).1) ≤ d₂ := fun x y => le_dia dS (fun r => s (.inr r)) x y
    rcases x with x | x <;> rcases y with y | y
    · linarith [t1 x y, hE0 s]
    · linarith [t1 x a, t2 a' y, enorm4_tri (dS.pos (s (.inl x)).1) (dS.pos (s (.inl a)).1) (dS.pos (s (.inr y)).1),
        enorm4_tri (dS.pos (s (.inl a)).1) (dS.pos (s (.inr a')).1) (dS.pos (s (.inr y)).1)]
    · linarith [t2 x a', t1 a y, enorm4_tri (dS.pos (s (.inr x)).1) (dS.pos (s (.inr a')).1) (dS.pos (s (.inl y)).1),
        enorm4_tri (dS.pos (s (.inr a')).1) (dS.pos (s (.inl a)).1) (dS.pos (s (.inl y)).1)]
    · linarith [t2 x y, hE0 s]
  have hexp : Real.exp (-(c₁ * d₁)) * Real.exp (-(c₂ * d₂)) * Real.exp (-(c₀ * E s)) ≤
      Real.exp (c * ρ) * Real.exp (-(c / n * dia dS s)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e1 : c / n * dia dS s ≤ c * (d₁ + d₂ + ρ + E s) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hn0]
      have : dia dS s ≤ (d₁ + d₂ + ρ + E s) * n := by nlinarith [hE0 s, sq_nonneg (Fintype.card (ι₁ ⊕ ι₂) : ℝ)]
      nlinarith
    nlinarith [hE0 s, mul_le_mul_of_nonneg_right l0 (hE0 s), mul_le_mul_of_nonneg_right l1 q1, mul_le_mul_of_nonneg_right l2 q2]
  have b1 : n3 (P₁ i fun r => s (.inl r)) ≤ C₁ * Λ₁ i * (1 + wt dS s) ^ K₁ * Real.exp (-(c₁ * d₁)) :=
    (hb₁ i _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _)
      (mul_nonneg hC₁ (hΛ₁ i))) (Real.exp_pos _).le)
  have b2 : n3 (P₂ i fun r => s (.inr r)) ≤ C₂ * Λ₂ i * (1 + wt dS s) ^ K₂ * Real.exp (-(c₂ * d₂)) :=
    (hb₂ i _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _)
      (mul_nonneg hC₂ (hΛ₂ i))) (Real.exp_pos _).le)
  have hW : 0 ≤ 1 + wt dS s := by linarith
  have r1 := mul_nonneg hC₁ (hΛ₁ i)
  have r2 := mul_nonneg hC₂ (hΛ₂ i)
  have r3 := mul_nonneg hC (hΛ i)
  calc _ ≤ n3 (P₁ i fun r => s (.inl r)) * n3 (P₂ i fun r => s (.inr r)) * n3 (Q i s) :=
        (n3_mul_le _ _).trans (mul_le_mul_of_nonneg_right (n3_mul_le _ _) (n3_nonneg _))
    _ ≤ (C₁ * Λ₁ i * (1 + wt dS s) ^ K₁ * Real.exp (-(c₁ * d₁))) * (C₂ * Λ₂ i * (1 + wt dS s) ^ K₂ * Real.exp (-(c₂ * d₂))) *
          (C * Λ i * (1 + wt dS s) ^ K * Real.exp (-(c₀ * E s))) := by
        refine mul_le_mul (mul_le_mul b1 b2 (n3_nonneg _) (by positivity)) (hb i s) (n3_nonneg _) (by positivity)
    _ = C₁ * Λ₁ i * (C₂ * Λ₂ i) * (C * Λ i) * (1 + wt dS s) ^ (K₁ + K₂ + K) *
          (Real.exp (-(c₁ * d₁)) * Real.exp (-(c₂ * d₂)) * Real.exp (-(c₀ * E s))) := by rw [pow_add, pow_add]; ring
    _ ≤ C₁ * Λ₁ i * (C₂ * Λ₂ i) * (C * Λ i) * (1 + wt dS s) ^ (K₁ + K₂ + K) *
          (Real.exp (c * ρ) * Real.exp (-(c / n * dia dS s))) := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := by ring

end Two

end YMFlow.M3.Proofs.Compare
