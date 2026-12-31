module

public import YMFlow.M3.Proofs.Compare.Lines

/-!
# l.compare: graphs with one and with two vertices

`Two`: the sum over the configurations of two vertices with three slots each, joined by three lines, with the weight `w`
and one slot in the cell. Summability, linearity in the lines, the exchange of the vertices, and the sum of l.twovertices.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ}

/-- The slots of two vertices. -/
abbrev I6 : Type := Fin 3 ⊕ Fin 3

/-- Three lines, from the slots of the first vertex to the slots of the second. -/
@[expose] def L3 (L₀ L₁ L₂ : TKer N JSite JSite) (s : I6 → JSlot N) : T3 :=
  lin L₀ ![s (.inl 0), s (.inr 0)] * lin L₁ ![s (.inl 1), s (.inr 1)] * lin L₂ ![s (.inl 2), s (.inr 2)]

/-- Two vertices. -/
@[expose] def V22 (V V' : (Fin 3 → JSlot N) → T3) (s : I6 → JSlot N) : T3 := V (fun r => s (.inl r)) * V' fun r => s (.inr r)

/-- The graph with two vertices, the weight `w` and the slot `a` in the cell. -/
@[expose] def Two (b : ℕ) (V V' : (Fin 3 → JSlot N) → T3) (a : I6) (w : (I6 → JSite) → ℝ) (L₀ L₁ L₂ : TKer N JSite JSite) : T3 :=
  CG b a w fun s => V22 V V' s * L3 L₀ L₁ L₂ s

theorem cv_V22 {X : Lie N} {b : ℕ} {V V' : (Fin 3 → JSlot N) → T3} (h : Cv X (jointSiteSites b) V) (h' : Cv X (jointSiteSites b) V') :
    Cv X (jointSiteSites b) (V22 V V') := h.prod h' (Equiv.refl _)

section Growth

variable {κ : Type} {b : ℕ} {Λ₀ Λ₁ Λ₂ : κ → ℝ} {L₀ L₁ L₂ : κ → TKer N JSite JSite}

theorem pg_L3 (h₀ : KG (jointSiteSites b) (jointSiteSites b) Λ₀ L₀) (h₁ : KG (jointSiteSites b) (jointSiteSites b) Λ₁ L₁)
    (h₂ : KG (jointSiteSites b) (jointSiteSites b) Λ₂ L₂) (p₀ : ∀ i, 0 ≤ Λ₀ i) (p₁ : ∀ i, 0 ≤ Λ₁ i) (p₂ : ∀ i, 0 ≤ Λ₂ i) :
    PG (jointSiteSites b) (fun i => Λ₀ i * Λ₁ i * Λ₂ i) fun i => L3 (L₀ i) (L₁ i) (L₂ i) :=
  ((pg_line h₀ p₀ _ _).mul (pg_line h₁ p₁ _ _) p₀).mul (pg_line h₂ p₂ _ _) fun i => mul_nonneg (p₀ i) (p₁ i)

end Growth

/-- The distance of two slots up to the spreads of the vertices. -/
@[expose] def lk (b : ℕ) (a : Fin 3) (s : I6 → JSlot N) : ℝ :=
  max 0 (enorm4 ((jointSiteSites b).pos (s (.inl a)).1 - (jointSiteSites b).pos (s (.inr a)).1) -
    dia (jointSiteSites b) (fun r => s (.inl r)) - dia (jointSiteSites b) fun r => s (.inr r))

theorem cell_bdd {b : ℕ} (hb : 0 < b) : ∃ B : ℝ, ∀ x : JSite, sCellPt b x = 0 → enorm4 ((jointSiteSites b).pos x) ≤ B := by
  obtain ⟨B, hB⟩ := ((finite_cell hb).image fun x => enorm4 ((jointSiteSites b).pos x)).bddAbove
  exact ⟨B, fun x hx => hB ⟨x, hx, rfl⟩⟩

/-- Summability of a graph with two vertices joined by a factor which decays in `lk`. -/
theorem sm_two_core {b : ℕ} (hb : 0 < b) {V V' : (Fin 3 → JSlot N) → T3} (hV : DU (jointSiteSites b) (fun _ : Unit => 1) fun _ => V)
    (hV' : DU (jointSiteSites b) (fun _ : Unit => 1) fun _ => V') (Q : (I6 → JSlot N) → T3) (a : Fin 3) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hQ : ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℕ, ∀ s, n3 (Q s) ≤ C * (1 + wt (jointSiteSites b) s) ^ K * Real.exp (-(c₀ * lk b a s))) (r : I6) :
    Sm fun s : I6 → JSlot N => if sCellPt b (s r).1 = 0 then V22 V V' s * Q s else 0 := by
  obtain ⟨C, hC, K, h⟩ := hQ
  have h1 := DU.tensor (Λ := fun _ : Unit => 1) (Q := fun _ => Q) hV hV' (fun _ => zero_le_one) (fun _ => zero_le_one)
    (fun _ => zero_le_one) (lk b a) hc₀ le_rfl (fun s => le_max_left _ _) ⟨C, hC, K, fun _ s => by rw [mul_one]; exact h s⟩ a a
    fun s => by
      have := le_max_right 0 (enorm4 ((jointSiteSites b).pos (s (.inl a)).1 - (jointSiteSites b).pos (s (.inr a)).1) -
        dia (jointSiteSites b) (fun r => s (.inl r)) - dia (jointSiteSites b) fun r => s (.inr r))
      unfold lk
      linarith
  obtain ⟨B, hB⟩ := cell_bdd hb
  obtain ⟨A, -, h2⟩ := h1.sm (sok_jointSite hb) (finCell_jointSite hb) (fun _ => by norm_num) r (q := fun x => sCellPt b x = 0) hB
  exact (h2 ()).1

section Sums

variable {b : ℕ} (hb : 0 < b) {V V' : (Fin 3 → JSlot N) → T3} (hV : DU (jointSiteSites b) (fun _ : Unit => 1) fun _ => V)
  (hV' : DU (jointSiteSites b) (fun _ : Unit => 1) fun _ => V') {L₀ L₁ L₂ : TKer N JSite JSite}

include hb hV hV'

/-- **Summability with a weight of bounded range.** -/
theorem sm_two_w (h₀ : KG (jointSiteSites b) (jointSiteSites b) (fun _ : Unit => 1) fun _ => L₀)
    (h₁ : KG (jointSiteSites b) (jointSiteSites b) (fun _ : Unit => 1) fun _ => L₁)
    (h₂ : KG (jointSiteSites b) (jointSiteSites b) (fun _ : Unit => 1) fun _ => L₂) {w : (I6 → JSite) → ℝ} {M ρ : ℝ} (hM : ∀ s, |w s| ≤ M)
    (a : Fin 3) (hw : ∀ s : I6 → JSlot N, w (fun r => (s r).1) ≠ 0 → lk b a s ≤ ρ) (r : I6) :
    Sm fun s : I6 → JSlot N => if sCellPt b (s r).1 = 0 then w (fun r => (s r).1) • (V22 V V' s * L3 L₀ L₁ L₂ s) else 0 := by
  obtain ⟨C, hC, K, h⟩ := pg_L3 h₀ h₁ h₂ (fun _ => zero_le_one) (fun _ => zero_le_one) fun _ => zero_le_one
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM fun _ => .inr 0)
  have := sm_two_core hb hV hV' (fun s => w (fun r => (s r).1) • L3 L₀ L₁ L₂ s) a one_pos
    ⟨M * C * Real.exp ρ, by positivity, K, fun s => ?_⟩ r
  · refine Eq.mp (congrArg Sm (funext fun s => ?_)) this
    rw [mul_smul_comm]
  · have p := wt_nonneg (jointSiteSites b) s
    rw [n3_smul]
    by_cases h0 : w (fun r => (s r).1) = 0
    · rw [h0, abs_zero, zero_mul]
      positivity
    · have h1 := h () s
      simp only [mul_one] at h1
      have h2 : 1 ≤ Real.exp ρ * Real.exp (-(1 * lk b a s)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith [hw s h0])
      calc |w fun r => (s r).1| * n3 (L3 L₀ L₁ L₂ s) ≤ M * (C * (1 + wt (jointSiteSites b) s) ^ K) :=
            mul_le_mul (hM _) h1 (n3_nonneg _) hM0
        _ = M * (C * (1 + wt (jointSiteSites b) s) ^ K) * 1 := (mul_one _).symm
        _ ≤ M * (C * (1 + wt (jointSiteSites b) s) ^ K) * (Real.exp ρ * Real.exp (-(1 * lk b a s))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring

/-- **Summability with a decaying line**, the line `a`. -/
theorem sm_two_line (h₀ : KG (jointSiteSites b) (jointSiteSites b) (fun _ : Unit => 1) fun _ => L₀)
    (h₁ : KG (jointSiteSites b) (jointSiteSites b) (fun _ : Unit => 1) fun _ => L₁)
    (h₂ : KG (jointSiteSites b) (jointSiteSites b) (fun _ : Unit => 1) fun _ => L₂) {w : (I6 → JSite) → ℝ} {M : ℝ} (hM : ∀ s, |w s| ≤ M)
    (a : Fin 3) (ha : DU (jointSiteSites b) (fun _ : Unit => 1) fun _ => lin (![L₀, L₁, L₂] a)) (r : I6) :
    Sm fun s : I6 → JSlot N => if sCellPt b (s r).1 = 0 then w (fun r => (s r).1) • (V22 V V' s * L3 L₀ L₁ L₂ s) else 0 := by
  have hk : ∀ a, KG (jointSiteSites b) (jointSiteSites b) (fun _ : Unit => 1) fun _ => ![L₀, L₁, L₂] a := fun a => by
    fin_cases a
    exacts [h₀, h₁, h₂]
  obtain ⟨c, hc, C₀, hC₀, K₀, hd⟩ := ha
  have hp : ∀ a, PG (jointSiteSites b) (fun _ : Unit => 1) fun _ (s : I6 → JSlot N) => lin (![L₀, L₁, L₂] a) ![s (.inl a), s (.inr a)] :=
    fun a => pg_line (hk a) (fun _ => zero_le_one) _ _
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM fun _ => .inr 0)
  have e : ∀ s : I6 → JSlot N, L3 L₀ L₁ L₂ s = lin (![L₀, L₁, L₂] a) ![s (.inl a), s (.inr a)] *
      (lin (![L₀, L₁, L₂] (a + 1)) ![s (.inl (a + 1)), s (.inr (a + 1))] *
        lin (![L₀, L₁, L₂] (a + 2)) ![s (.inl (a + 2)), s (.inr (a + 2))]) := fun s => by
    unfold L3
    fin_cases a
    · exact mul_assoc _ _ _
    · show lin L₀ ![s (.inl 0), s (.inr 0)] * lin L₁ ![s (.inl 1), s (.inr 1)] * lin L₂ ![s (.inl 2), s (.inr 2)] =
        lin L₁ ![s (.inl 1), s (.inr 1)] * (lin L₂ ![s (.inl 2), s (.inr 2)] * lin L₀ ![s (.inl 0), s (.inr 0)])
      ring
    · show lin L₀ ![s (.inl 0), s (.inr 0)] * lin L₁ ![s (.inl 1), s (.inr 1)] * lin L₂ ![s (.inl 2), s (.inr 2)] =
        lin L₂ ![s (.inl 2), s (.inr 2)] * (lin L₀ ![s (.inl 0), s (.inr 0)] * lin L₁ ![s (.inl 1), s (.inr 1)])
      ring
  obtain ⟨C, hC, K, h⟩ := (hp (a + 1)).mul (hp (a + 2)) fun _ => zero_le_one
  have := sm_two_core hb hV hV' (fun s => w (fun r => (s r).1) • L3 L₀ L₁ L₂ s) a hc
    ⟨M * (C₀ * 2 ^ K₀ * C), by positivity, K₀ + K, fun s => ?_⟩ r
  · refine Eq.mp (congrArg Sm (funext fun s => ?_)) this
    rw [mul_smul_comm]
  · have p := wt_nonneg (jointSiteSites b) s
    have h2 := hd () ![s (.inl a), s (.inr a)]
    have h3 := h () s
    simp only [mul_one] at h2 h3
    have h4 : wt (jointSiteSites b) ![s (.inl a), s (.inr a)] ≤ 2 * wt (jointSiteSites b) s := by
      rw [wt, Fin.sum_univ_two]
      exact (add_le_add (le_wt _ s (.inl a)) (le_wt _ s (.inr a))).trans (le_of_eq (two_mul _).symm)
    have h5 : lk b a s ≤ dia (jointSiteSites b) ![s (.inl a), s (.inr a)] := by
      have h6 := le_dia (jointSiteSites b) ![s (.inl a), s (.inr a)] 0 1
      refine max_le (dia_nonneg _ _) ?_
      have h6' : enorm4 ((jointSiteSites b).pos (s (.inl a)).1 - (jointSiteSites b).pos (s (.inr a)).1) ≤
        dia (jointSiteSites b) ![s (.inl a), s (.inr a)] := h6
      linarith [dia_nonneg (jointSiteSites b) (fun r => s (.inl r)), dia_nonneg (jointSiteSites b) (fun r => s (.inr r))]
    have h7 : (1 + wt (jointSiteSites b) ![s (.inl a), s (.inr a)]) ^ K₀ ≤ 2 ^ K₀ * (1 + wt (jointSiteSites b) s) ^ K₀ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith [wt_nonneg (jointSiteSites b) ![s (.inl a), s (.inr a)]]) (by linarith) _
    have h8 : n3 (lin (![L₀, L₁, L₂] a) ![s (.inl a), s (.inr a)]) ≤
        C₀ * (2 ^ K₀ * (1 + wt (jointSiteSites b) s) ^ K₀) * Real.exp (-(c * lk b a s)) :=
      h2.trans (mul_le_mul (mul_le_mul_of_nonneg_left h7 hC₀) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (by positivity))
    rw [n3_smul, e]
    calc _ ≤ M * (C₀ * (2 ^ K₀ * (1 + wt (jointSiteSites b) s) ^ K₀) * Real.exp (-(c * lk b a s)) *
          (C * (1 + wt (jointSiteSites b) s) ^ K)) :=
          mul_le_mul (hM _) ((n3_mul_le _ _).trans (mul_le_mul h8 h3 (n3_nonneg _) (by positivity))) (n3_nonneg _) hM0
      _ = _ := by rw [pow_add]; ring

end Sums

/-! ## Linearity -/

section Linear

variable {ι : Type} {b : ℕ} {a : ι} {w w' : (ι → JSite) → ℝ} {P Q : (ι → JSlot N) → T3}

theorem CG_add (h : Sm fun s : ι → JSlot N => if sCellPt b (s a).1 = 0 then w (fun r => (s r).1) • P s else 0)
    (h' : Sm fun s : ι → JSlot N => if sCellPt b (s a).1 = 0 then w (fun r => (s r).1) • Q s else 0) :
    CG b a w (fun s => P s + Q s) = CG b a w P + CG b a w Q := by
  unfold CG
  rw [← h.summable.tsum_add h'.summable]
  refine tsum_congr fun s => ?_
  split_ifs
  · exact smul_add _ _ _
  · exact (add_zero _).symm

theorem CG_sub_w (h : Sm fun s : ι → JSlot N => if sCellPt b (s a).1 = 0 then w (fun r => (s r).1) • P s else 0)
    (h' : Sm fun s : ι → JSlot N => if sCellPt b (s a).1 = 0 then w' (fun r => (s r).1) • P s else 0) :
    CG b a (fun s => w s - w' s) P = CG b a w P - CG b a w' P := by
  unfold CG
  rw [← h.summable.tsum_sub h'.summable]
  refine tsum_congr fun s => ?_
  split_ifs
  · exact sub_smul _ _ _
  · exact (sub_zero _).symm

/-- Relabelling of the slots. -/
theorem CG_relabel {κ : Type} (e : ι ≃ κ) (a : ι) (w : (κ → JSite) → ℝ) (P : (κ → JSlot N) → T3) :
    CG b (e a) w P = CG b a (fun s => w fun r => s (e.symm r)) fun s => P fun r => s (e.symm r) := by
  unfold CG
  rw [← (e.arrowCongr (Equiv.refl (JSlot N))).tsum_eq]
  refine tsum_congr fun s => ?_
  have h : (e.arrowCongr (Equiv.refl (JSlot N))) s = fun r => s (e.symm r) := rfl
  rw [h]
  simp only [e.symm_apply_apply]

end Linear

/-! ## The variation of the lines, the exchange of the vertices -/

section Var

variable {b : ℕ} (hb : 0 < b) {V V' : (Fin 3 → JSlot N) → T3} (hV : DU (jointSiteSites b) (fun _ : Unit => 1) fun _ => V)
  (hV' : DU (jointSiteSites b) (fun _ : Unit => 1) fun _ => V') {L₀ L₁ L₂ D₀ D₁ D₂ : TKer N JSite JSite}

/-- A real number as an element of the ring. -/
def hT (h : ℝ) : T3 := h • (1 : T3)

theorem smul_T3 (h : ℝ) (x : T3) : h • x = hT h * x := (smul_one_mul_T3 h x).symm

theorem hT_mul (h k : ℝ) : hT (h * k) = hT h * hT k := by
  rw [← smul_T3, hT, hT, smul_smul]

theorem hT_pow (h : ℝ) (n : ℕ) : hT (h ^ n) = hT h ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, hT, one_smul]
  | succ n ih => rw [pow_succ, pow_succ, hT_mul, ih]

theorem L3_var (h : ℝ) (s : I6 → JSlot N) : L3 (L₀ + h • D₀) (L₁ + h • D₁) (L₂ + h • D₂) s =
    L3 L₀ L₁ L₂ s + h • (L3 D₀ L₁ L₂ s + L3 L₀ D₁ L₂ s + L3 L₀ L₁ D₂ s) +
      h ^ 2 • (L3 D₀ D₁ L₂ s + L3 D₀ L₁ D₂ s + L3 L₀ D₁ D₂ s) + h ^ 3 • L3 D₀ D₁ D₂ s := by
  simp only [L3, lin_add, lin_smul, smul_T3, hT_pow]
  ring

include hb hV hV' in
/-- The graph is a cubic polynomial along a straight line of lines. -/
theorem two_var (h₀ : KG (jointSiteSites b) (jointSiteSites b) (fun _ : Unit => 1) fun _ => L₀)
    (h₁ : KG (jointSiteSites b) (jointSiteSites b) (fun _ : Unit => 1) fun _ => L₁)
    (h₂ : KG (jointSiteSites b) (jointSiteSites b) (fun _ : Unit => 1) fun _ => L₂)
    (k₀ : KG (jointSiteSites b) (jointSiteSites b) (fun _ : Unit => 1) fun _ => D₀)
    (k₁ : KG (jointSiteSites b) (jointSiteSites b) (fun _ : Unit => 1) fun _ => D₁)
    (k₂ : KG (jointSiteSites b) (jointSiteSites b) (fun _ : Unit => 1) fun _ => D₂) {w : (I6 → JSite) → ℝ} {M ρ : ℝ}
    (hM : ∀ s, |w s| ≤ M) (a : Fin 3) (hw : ∀ s : I6 → JSlot N, w (fun r => (s r).1) ≠ 0 → lk b a s ≤ ρ) (r : I6) :
    ∃ Q₂ Q₃ : T3, ∀ h : ℝ, Two b V V' r w (L₀ + h • D₀) (L₁ + h • D₁) (L₂ + h • D₂) = Two b V V' r w L₀ L₁ L₂ +
      h • (Two b V V' r w D₀ L₁ L₂ + Two b V V' r w L₀ D₁ L₂ + Two b V V' r w L₀ L₁ D₂) + h ^ 2 • Q₂ + h ^ 3 • Q₃ := by
  have sm := fun {A B C : TKer N JSite JSite} (hA : KG (jointSiteSites b) (jointSiteSites b) (fun _ : Unit => 1) fun _ => A)
    (hB : KG (jointSiteSites b) (jointSiteSites b) (fun _ : Unit => 1) fun _ => B)
    (hC : KG (jointSiteSites b) (jointSiteSites b) (fun _ : Unit => 1) fun _ => C) => sm_two_w hb hV hV' hA hB hC hM a hw r
  refine ⟨Two b V V' r w D₀ D₁ L₂ + Two b V V' r w D₀ L₁ D₂ + Two b V V' r w L₀ D₁ D₂, Two b V V' r w D₀ D₁ D₂, fun h => ?_⟩
  unfold Two CG
  have s1 := (sm h₀ h₁ h₂).summable
  have s2 := (sm k₀ h₁ h₂).summable
  have s3 := (sm h₀ k₁ h₂).summable
  have s4 := (sm h₀ h₁ k₂).summable
  have s5 := (sm k₀ k₁ h₂).summable
  have s6 := (sm k₀ h₁ k₂).summable
  have s7 := (sm h₀ k₁ k₂).summable
  have s8 := (sm k₀ k₁ k₂).summable
  refine Eq.trans (tsum_congr fun s => ?_) (((s1.hasSum.add (((s2.hasSum.add s3.hasSum).add s4.hasSum).const_smul h)).add
    (((s5.hasSum.add s6.hasSum).add s7.hasSum).const_smul (h ^ 2))).add (s8.hasSum.const_smul (h ^ 3))).tsum_eq
  split_ifs
  · simp only [L3_var, smul_T3, hT_pow]
    ring
  · simp

theorem lin_adj (L : TKer N JSite JSite) (x y : JSlot N) : lin L.adj ![x, y] = lin L ![y, x] := rfl

/-- **The exchange of the vertices.** -/
theorem two_swap (V V' : (Fin 3 → JSlot N) → T3) (a : I6) (w : (I6 → JSite) → ℝ) (L₀ L₁ L₂ : TKer N JSite JSite) :
    Two b V V' a w L₀ L₁ L₂ = Two b V' V a.swap (fun s => w fun r => s r.swap) L₀.adj L₁.adj L₂.adj := by
  have h := CG_relabel (N := N) (b := b) (Equiv.sumComm (Fin 3) (Fin 3)) a.swap w fun s => V22 V V' s * L3 L₀ L₁ L₂ s
  rw [Equiv.sumComm_apply, Sum.swap_swap] at h
  refine h.trans (congrArg (CG b a.swap _) (funext fun s => ?_))
  show V _ * V' _ * L3 L₀ L₁ L₂ _ = V' _ * V _ * L3 L₀.adj L₁.adj L₂.adj s
  rw [mul_comm (V _)]
  rfl

/-- The permutation of the lines. -/
theorem two_perm (σ : Equiv.Perm (Fin 3)) (V V' : (Fin 3 → JSlot N) → T3) (a : I6) (w : (I6 → JSite) → ℝ) (L : Fin 3 → TKer N JSite JSite) :
    Two b V V' (a.map σ σ) w (L 0) (L 1) (L 2) = Two b (fun c => V fun r => c (σ.symm r)) (fun c => V' fun r => c (σ.symm r)) a
      (fun s => w fun r => s (r.map σ.symm σ.symm)) (L (σ 0)) (L (σ 1)) (L (σ 2)) := by
  have h := CG_relabel (N := N) (b := b) (Equiv.sumCongr σ σ) a w fun s => V22 V V' s * L3 (L 0) (L 1) (L 2) s
  refine h.trans (congrArg (CG b a _) (funext fun s => ?_))
  have e : ∀ (L : Fin 3 → TKer N JSite JSite) (s : I6 → JSlot N), L3 (L 0) (L 1) (L 2) s = ∏ r, lin (L r) ![s (.inl r), s (.inr r)] :=
    fun L s => (Fin.prod_univ_three fun r => lin (L r) ![s (.inl r), s (.inr r)]).symm
  have e2 : L3 (L 0) (L 1) (L 2) (fun r => s ((Equiv.sumCongr σ σ).symm r)) = L3 (L (σ 0)) (L (σ 1)) (L (σ 2)) s := by
    rw [e L, e (fun r => L (σ r)), ← Equiv.prod_comp σ]
    refine Finset.prod_congr rfl fun r _ => ?_
    have h1 : (Equiv.sumCongr σ σ).symm (.inl (σ r)) = .inl r := by simp
    have h2 : (Equiv.sumCongr σ σ).symm (.inr (σ r)) = .inr r := by simp
    rw [h1, h2]
  rw [e2]
  rfl

end Var

end YMFlow.M3.Proofs.Compare
