module

public import SigmaModel.Defs.Step.Prefix
public import SigmaModel.Statements.Exp.Log
public import SigmaModel.Statements.Exp.Main
public import SigmaModel.Statements.Exp.Scales

/-!
# Assembly of Proposition p.exp.log (paper, L1686-L1739)

`expLog`: p.exp.log follows from p.exp.product (`SelectionsLocal`, `ProductIdentity`), l.exp.weights
(`SelectionBound`), and the abstract facts `LogIdentity`, `LogBounds`. The multipliers are those of
L1722-L1726: `(g X_*^D)^{-s}` for ordinary factors of order `s`, with orders above six counted as
six, and `g^{-10} e^{√p}` for exceptions. This checks in particular the order of the constants: the
exponent `s₁` first, then the power `m`, then `D`, then `H`.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel

open Bg.Polymer

/-! ### Monotonicity -/

section Mono

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' Λ : Type} [AddCommGroup G] [AddCommGroup G']

theorem SiteLe.mono {T' : Periods G'} {M' : ℕ} {s s' : ℝ} {supp : Λ → Finset G'} {a a' : Λ → ℝ}
    {N N' : ℝ} (h : SiteLe T' M' s' supp a' N) (hs : s ≤ s') (ha : ∀ l, a l ≤ a' l)
    (ha' : ∀ l, 0 ≤ a' l) (hN : N ≤ N') : SiteLe T' M' s supp a N' := by
  intro y Y hY
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) ((h y Y hY).trans hN)
  have h1 : Real.exp (s * T'.load M' (supp l)) ≤ Real.exp (s' * T'.load M' (supp l)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _))
  exact (mul_le_mul_of_nonneg_left (ha l) (Real.exp_nonneg _)).trans
    (mul_le_mul_of_nonneg_right h1 (ha' l))

theorem SiteLe.add {T' : Periods G'} {M' : ℕ} {s : ℝ} {supp : Λ → Finset G'} {a a' : Λ → ℝ}
    {N N' : ℝ} (h : SiteLe T' M' s supp a N) (h' : SiteLe T' M' s supp a' N') :
    SiteLe T' M' s supp (fun l => a l + a' l) (N + N') := by
  intro y Y hY
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_le_add (h y Y hY) (h' y Y hY)

theorem SiteLe.smul {T' : Periods G'} {M' : ℕ} {s : ℝ} {supp : Λ → Finset G'} {a : Λ → ℝ}
    {N c : ℝ} (h : SiteLe T' M' s supp a N) (hc : 0 ≤ c) :
    SiteLe T' M' s supp (fun l => c * a l) (c * N) := by
  intro y Y hY
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h y Y hY) hc)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem Selections.HasBounds.mono {S : Selections 𝕜 n G' Λ} {T' : Periods G'} {u' : ℝ} {r M' : ℕ}
    {Q Q' X : ℝ} {m m' : ℕ} {a : Λ → ℝ} (h : S.HasBounds T' u' r M' Q X m a) (hX : 1 ≤ X)
    (hQ : 0 ≤ Q) (hQ' : Q ≤ Q') (hm : m ≤ m') : S.HasBounds T' u' r M' Q' X m' a := by
  have key : ∀ C : Finset Λ, Q * (X + ∑ l ∈ C, (T'.load M' (S.supp l) : ℝ)) ^ m * ∏ l ∈ C, a l ≤
      Q' * (X + ∑ l ∈ C, (T'.load M' (S.supp l) : ℝ)) ^ m' * ∏ l ∈ C, a l := by
    intro C
    have h1 : 1 ≤ X + ∑ l ∈ C, (T'.load M' (S.supp l) : ℝ) :=
      le_add_of_le_of_nonneg hX (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun l _ => h.nonneg l)
    exact mul_le_mul hQ' (pow_le_pow_right₀ h1 hm) (by positivity) (hQ.trans hQ')
  refine ⟨h.nonneg, h.conn, h.smooth, fun C hC o ho => ?_, fun C hC V hV =>
    (h.value C hC V hV).trans (key C)⟩
  obtain ⟨b, hb, h2⟩ := h.jet C hC o ho
  exact ⟨b, hb.trans (key C), h2⟩

theorem StepOn.IsRegular.mono {X : StepOn 𝕜 n G G'} {r : ℕ} {K K' δ κ : ℝ} {disk : Bool}
    (h : X.IsRegular r K' δ κ disk) (hK : K ≤ K') : X.IsRegular r K δ κ disk :=
  ⟨h.coarse, h.long.mono (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)), h.order, h.smooth,
    h.cover, h.small, h.small'⟩

end Mono

/-- On tori and on the plane there are countably many labels. -/
instance {G G' : Type} [Countable G] [Countable G'] : Countable (StepLabel G G') := by
  let f : StepLabel G G' → (EdgeOf G × Bool) ⊕ G' ⊕ EdgeOf G' ⊕ (Finset G × Finset (EdgeOf G)) ⊕
      (EdgeOf G ⊕ G') ⊕ G' ⊕ (TermKind × G' × Finset G' × Fin 3)
    | .fineMark e l => .inl (e, l)
    | .blockMark Y => .inr (.inl Y)
    | .outMark f => .inr (.inr (.inl f))
    | .old P J => .inr (.inr (.inr (.inl (P, J))))
    | .prof a => .inr (.inr (.inr (.inr (.inl a))))
    | .chart o => .inr (.inr (.inr (.inr (.inr (.inl o)))))
    | .term κ o P r => .inr (.inr (.inr (.inr (.inr (.inr (κ, o, P, r))))))
  refine Function.Injective.countable (f := f) fun a b h => ?_
  cases a <;> cases b <;> simp_all [f]

/-- The torus is countable. -/
theorem Periods.countable {G : Type} [AddCommGroup G] (T : Periods G) : Countable G :=
  Function.Surjective.countable (f := T.proj) fun x => ⟨T.lift x, T.proj_lift x⟩

/-! ### The multipliers -/

section Multipliers

variable {G G' : Type}

open Classical in
/-- The multipliers of L1722-L1726, with `y = g X_*^D`, `e = g` and `p`. -/
noncomputable def expMult (y e p : ℝ) (l : StepLabel G G') : ℝ :=
  if l.IsExceptional then e⁻¹ ^ 10 * Real.exp (l.outs.card * √p) else y⁻¹ ^ min 6 l.order

theorem selections_outs {𝕜 : Type} [RCLike 𝕜] {n : ℕ} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') : X.selections.outs = StepLabel.outs := rfl

theorem StepLabel.two_le_order (l : StepLabel G G') : 2 ≤ l.order := by
  cases l with
  | term κ o P r =>
    have h : 2 ≤ κ.order := by cases κ <;> simp [TermKind.order]
    exact h.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  | _ => simp [StepLabel.order]

theorem one_le_expMult {y e p : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) (he : 0 < e) (he1 : e ≤ 1)
    (l : StepLabel G G') : 1 ≤ expMult y e p l := by
  unfold expMult
  split_ifs
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ ((one_le_inv₀ he).2 he1))
      (Real.one_le_exp (by positivity))
  · exact one_le_pow₀ ((one_le_inv₀ hy).2 hy1)

theorem le_expMult_of_exceptional {y e p : ℝ} (he : 0 < e) {l : StepLabel G G'}
    (hl : l.IsExceptional) : e⁻¹ ^ 10 ≤ expMult y e p l := by
  unfold expMult
  rw [ite_eq_left hl]
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))

/-- Every multiplier is at least `y⁻²`. -/
theorem sq_le_expMult {y e p : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) (he : 0 < e) (he1 : e ≤ 1)
    (hey : e ≤ y) (l : StepLabel G G') : y⁻¹ ^ 2 ≤ expMult y e p l := by
  by_cases hl : l.IsExceptional
  · refine le_trans ?_ (le_expMult_of_exceptional he hl)
    calc y⁻¹ ^ 2 ≤ e⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ he hey) 2
      _ ≤ e⁻¹ ^ 10 := pow_le_pow_right₀ ((one_le_inv₀ he).2 he1) (by norm_num)
  · unfold expMult
    rw [ite_eq_right hl]
    exact pow_le_pow_right₀ ((one_le_inv₀ hy).2 hy1) (le_min (by norm_num) l.two_le_order)

theorem StepLabel.order_cases (l : StepLabel G G') : l.order = 2 ∨ l.order = 4 ∨ 6 ≤ l.order := by
  cases l with
  | term κ o P r =>
    have h : κ.order = 2 ∨ κ.order = 4 ∨ κ.order = 6 := by
      cases κ with
      | mat j => fin_cases j <;> simp [TermKind.order]
      | poly j => fin_cases j <;> simp [TermKind.order]
      | _ => simp [TermKind.order]
    change ((r : ℕ) + 1) * κ.order = 2 ∨ ((r : ℕ) + 1) * κ.order = 4 ∨ 6 ≤ ((r : ℕ) + 1) * κ.order
    fin_cases r <;> rcases h with h | h | h <;> simp [h]
  | _ => simp [StepLabel.order]

/-- A family of total order at least six has multiplier at least `y⁻⁶`. -/
theorem six_le_prod {α : Type*} {y e p : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) (he : 0 < e) (he1 : e ≤ 1)
    (hey : e ≤ y) (A : Finset α) (f : α → StepLabel G G') (hA : 6 ≤ ∑ x ∈ A, (f x).order) :
    y⁻¹ ^ 6 ≤ ∏ x ∈ A, expMult y e p (f x) := by
  classical
  have hY : 1 ≤ y⁻¹ := (one_le_inv₀ hy).2 hy1
  have h1 : ∀ x ∈ A, 1 ≤ expMult y e p (f x) := fun x _ => one_le_expMult hy hy1 he he1 _
  by_cases hex : ∃ x ∈ A, (f x).IsExceptional
  · obtain ⟨x, hx, hl⟩ := hex
    calc y⁻¹ ^ 6 ≤ e⁻¹ ^ 6 := pow_le_pow_left₀ (by positivity) (inv_anti₀ he hey) 6
      _ ≤ e⁻¹ ^ 10 := pow_le_pow_right₀ ((one_le_inv₀ he).2 he1) (by norm_num)
      _ ≤ expMult y e p (f x) := le_expMult_of_exceptional he hl
      _ ≤ _ := by
        rw [← Finset.mul_prod_erase A _ hx]
        refine le_mul_of_one_le_right (zero_le_one.trans (h1 x hx)) ?_
        exact Finset.one_le_prod₀ fun i hi => h1 i (Finset.mem_of_mem_erase hi)
  · push Not at hex
    have h2 : ∏ x ∈ A, expMult y e p (f x) = y⁻¹ ^ ∑ x ∈ A, min 6 (f x).order := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun x hx => ?_
      unfold expMult
      rw [ite_eq_right (hex x hx)]
    rw [h2]
    refine pow_le_pow_right₀ hY ?_
    by_cases h6 : ∃ x ∈ A, 6 ≤ (f x).order
    · obtain ⟨x, hx, h6⟩ := h6
      have := Finset.single_le_sum (f := fun x => min 6 (f x).order) (fun _ _ => Nat.zero_le _) hx
      simp only [min_eq_left h6] at this
      exact this
    · push Not at h6
      rw [Finset.sum_congr rfl fun x hx => min_eq_right (h6 x hx).le]
      exact hA

/-- The site norm of the factors with their multipliers (L1727-L1729). -/
theorem siteLe_expMult {𝕜 : Type} [RCLike 𝕜] {n : ℕ} [AddCommGroup G] [AddCommGroup G']
    {X : StepOn 𝕜 n G G'} {m D : ℕ} {K s δ : ℝ} {a : StepLabel G G' → ℝ}
    (h : X.HasSiteBounds m 11 K s δ a) (hK : 1 ≤ K) (hX : 1 ≤ X.big) (he : 0 < X.eps)
    (hD : m ≤ D) (hy1 : X.eps * X.big ^ D ≤ 1) :
    SiteLe X.T' X.M' s X.supp (fun l => expMult (X.eps * X.big ^ D) X.eps X.p l * a l)
      (4 * K / X.big ^ D) := by
  classical
  set y := X.eps * X.big ^ D with hy
  have hB : 1 ≤ X.big ^ D := one_le_pow₀ hX
  have hB0 : 0 < X.big ^ D := by positivity
  have hy0 : 0 < y := by positivity
  have hsum := (((h.two.smul (c := y⁻¹ ^ 2) (by positivity)).add
    (h.four.smul (c := y⁻¹ ^ 4) (by positivity))).add
    (h.six.smul (c := y⁻¹ ^ 6) (by positivity))).add
    (h.exceptional.smul (c := X.eps⁻¹ ^ 10) (by positivity))
  have key : ∀ j : ℕ, 2 ≤ j → y⁻¹ ^ j * (K * X.big ^ m * X.eps ^ j) ≤ K / X.big ^ D := by
    intro j hj
    have h1 : y⁻¹ ^ j * (K * X.big ^ m * X.eps ^ j) = K * (X.big ^ m / (X.big ^ D) ^ j) := by
      rw [hy, inv_pow, mul_pow]; field_simp
    rw [h1, div_eq_mul_inv K]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [div_le_iff₀ (by positivity)]
    calc X.big ^ m ≤ X.big ^ D := pow_le_pow_right₀ hX hD
      _ = (X.big ^ D)⁻¹ * (X.big ^ D) ^ 2 := by field_simp
      _ ≤ (X.big ^ D)⁻¹ * (X.big ^ D) ^ j :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hj) (by positivity)
  have key' : X.eps⁻¹ ^ 10 * (K * X.eps ^ 11) ≤ K / X.big ^ D := by
    have h1 : X.eps⁻¹ ^ 10 * (K * X.eps ^ 11) = K * X.eps := by field_simp
    rw [h1, le_div_iff₀ hB0, mul_assoc]
    exact mul_le_of_le_one_right (by linarith) hy1
  intro z Y hY
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_)) ((hsum z Y hY).trans ?_)
  · congr 1
    by_cases hl : l.IsExceptional
    · simp only [expMult, hl, not_true_eq_false, false_and, ite_false, ite_true]
      ring
    · rcases l.order_cases with h2 | h4 | h6
      · simp [expMult, hl, h2]
      · simp [expMult, hl, h4]
      · have h2 : l.order ≠ 2 := by omega
        have h4 : l.order ≠ 4 := by omega
        simp [expMult, hl, h6, h2, h4]
  · have := key 2 le_rfl
    have := key 4 (by norm_num)
    have := key 6 (by norm_num)
    have h4 : 4 * K / X.big ^ D =
        K / X.big ^ D + K / X.big ^ D + K / X.big ^ D + K / X.big ^ D := by
      ring
    rw [h4]
    linarith

end Multipliers

/-! ### The proposition -/

/-- **p.exp.log from p.exp.product, l.exp.weights and the polymer facts** (L1686-L1739). -/
theorem expLogDisk (hS : LargeStep.Stmt) (hL : SelectionsLocal.Stmt) (hP : ProductIdentity.Stmt)
    (hB : SelectionBound.Stmt) (hI : LogIdentity.Stmt) (hE : LogBounds.Stmt) : ExpLogDisk.Stmt := by
  classical
  intro n Cl s hn hCl hs
  obtain ⟨sI, hsI, hI⟩ := hI
  choose CI NI hCI hI using hI
  obtain ⟨sE, hsE, hE⟩ := hE s hs
  choose CE NE hCE hE using hE
  set s₁ := max sI sE with hs₁
  have h2 : 2 ≤ n := by omega
  -- the three inputs with one power and one constant
  have hB' := (hB n Cl s₁ hn hCl (hsI.trans (le_max_left _ _))).atAccuracy 11
  have h := ((hL n Cl hn hCl).and h2 (hP n Cl hn hCl) ?_ ?_).and h2 hB' ?_ ?_
  rotate_left
  · intro m m' K K' X₀ _ _ _ hK h 𝕜 _ G G' _ _ X r δ κ hX hR
    exact h 𝕜 G G' X r δ κ hX (hR.mono hK)
  · intro m m' K K' X₀ _ _ _ hK h 𝕜 _ G G' _ _ X r δ κ hX hR
    exact h 𝕜 G G' X r δ κ hX (hR.mono hK)
  · rintro m m' K K' X₀ hN hm h1 hK ⟨h, h'⟩
    refine ⟨fun 𝕜 _ G G' _ _ X r δ κ hX hR => h 𝕜 G G' X r δ κ hX (hR.mono hK),
      fun 𝕜 _ G G' _ _ X r δ κ hX hR => h' 𝕜 G G' X r δ κ hX (hR.mono hK)⟩
  · intro m m' K K' X₀ hN hm h1 hK h 𝕜 _ G G' _ _ X r δ κ hX hR
    obtain ⟨a, ha, hb⟩ := h 𝕜 G G' X r δ κ hX (hR.mono hK)
    subst hX
    have hb1 : 1 ≤ X.big := hN.big
    have hpow : X.big ^ m ≤ X.big ^ m' := pow_le_pow_right₀ hb1 hm
    have he : 0 ≤ X.eps := by unfold StepData.eps; positivity
    have hδ : 0 ≤ δ := hR.small.1
    have key : ∀ c : ℝ, 0 ≤ c → K * X.big ^ m * c ≤ K' * X.big ^ m' * c := fun c hc =>
      mul_le_mul_of_nonneg_right (mul_le_mul hK hpow (by positivity) (by linarith)) hc
    have hn0 : ∀ (l : StepLabel G G') (c : ℝ) (q : Prop) [Decidable q], 0 ≤ c →
        0 ≤ if q then c * a l else 0 := fun l c q _ hc => by
      split_ifs
      · exact mul_nonneg hc (ha.nonneg l)
      · exact le_rfl
    refine ⟨a, ha.mono hb1 (by linarith) hK hm, ?_, ?_, ?_, ?_, fun i => ?_⟩
    · exact hb.two.mono le_rfl (fun _ => le_rfl) (fun l => by simpa using hn0 l 1 _ zero_le_one)
        (key _ (by positivity))
    · exact hb.four.mono le_rfl (fun _ => le_rfl) (fun l => by simpa using hn0 l 1 _ zero_le_one)
        (key _ (by positivity))
    · exact hb.six.mono le_rfl (fun _ => le_rfl) (fun l => by simpa using hn0 l 1 _ zero_le_one)
        (key _ (by positivity))
    · exact hb.exceptional.mono le_rfl (fun _ => le_rfl) (fun l => hn0 l _ _ (Real.exp_nonneg _))
        (mul_le_mul_of_nonneg_right hK (by positivity))
    · exact (hb.smooth i).mono le_rfl (fun _ => le_rfl)
        (fun l => by simpa using hn0 l 1 _ zero_le_one) (key _ (by positivity))
  -- the constants
  let C : ℕ → ℝ := fun m => ∑ r ∈ Finset.range 9, (CI r m + CE r m)
  let N : ℕ → ℕ := fun m => ∑ r ∈ Finset.range 9, (NI r m + NE r m)
  have hC : ∀ r ≤ 8, ∀ m, CI r m ≤ C m ∧ CE r m ≤ C m := by
    intro r hr m
    have h1 : CI r m + CE r m ≤ C m :=
      Finset.single_le_sum (f := fun r => CI r m + CE r m)
        (fun i _ => by linarith [hCI i m, hCE i m]) (Finset.mem_range.2 (by omega))
    constructor <;> linarith [hCI r m, hCE r m]
  have hNN : ∀ r ≤ 8, ∀ m, NI r m ≤ N m ∧ NE r m ≤ N m := by
    intro r hr m
    have h1 : NI r m + NE r m ≤ N m :=
      Finset.single_le_sum (f := fun r => NI r m + NE r m)
        (fun i _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
    constructor <;> omega
  let D : ℕ → ℕ := fun m => m + N m + 1
  refine h.step hS hn (fun m => 2 * D m) (fun m => 6 * D m) (fun m K => 4 * C m * K ^ 2)
    (fun _ K => K) (fun _ _ h => h) ?_
  rintro m K X₀ hK hLg ⟨⟨hL, hP⟩, hB⟩ 𝕜 _ G G' _ _ X r δ κ rfl hR
  have hL := hL 𝕜 G G' X r δ κ rfl hR
  obtain ⟨a, ha, hb⟩ := hB 𝕜 G G' X r δ κ rfl hR
  have hX : 1 ≤ X.big := hLg.normal.big
  have hb1 : 1 ≤ X.b := hLg.normal.strength
  have he : 0 < X.eps := by unfold StepData.eps; positivity
  have he1 : X.eps ≤ 1 := by
    unfold StepData.eps
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hb1)
  have hC1 : 1 ≤ C m := (hCI 0 m).trans (hC 0 (by norm_num) m).1
  have hy2 : X.eps * X.big ^ (2 * D m) ≤ 1 := by
    refine le_trans ?_ hLg.small
    rw [mul_assoc, mul_comm X.eps]
    exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  have hyD : X.big ^ D m ≤ X.big ^ (2 * D m) := pow_le_pow_right₀ hX (by omega)
  have hy1 : X.eps * X.big ^ D m ≤ 1 := (mul_le_mul_of_nonneg_left hyD he.le).trans hy2
  have hy0 : 0 < X.eps * X.big ^ D m := by positivity
  have hey : X.eps ≤ X.eps * X.big ^ D m := le_mul_of_one_le_right he.le (one_le_pow₀ hX)
  have hsite := siteLe_expMult hb hK hX he (D := D m) (by simp only [D]; omega) hy1
  -- smallness
  have hsmall : C m * K * X.big ^ N m * (4 * K / X.big ^ D m) ≤ 1 := by
    have h1 : 4 * C m * K ^ 2 ≤ X.big := by
      have h3 := (le_max_right 1 (4 * C m * K ^ 2)).trans hLg.range.1
      have h4 := hLg.one_le_p
      unfold StepData.big
      linarith
    have h3 : X.big ^ (N m + 1) ≤ X.big ^ D m := pow_le_pow_right₀ hX (by simp only [D]; omega)
    have h4 : 0 < X.big ^ D m := by positivity
    rw [mul_div_assoc', div_le_one h4]
    refine le_trans ?_ h3
    calc C m * K * X.big ^ N m * (4 * K) = X.big ^ N m * (4 * C m * K ^ 2) := by ring
      _ ≤ X.big ^ N m * X.big := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := (pow_succ _ _).symm
  have hr := hR.order
  have hε : 0 ≤ 4 * K / X.big ^ D m := by positivity
  have hsm : ∀ c : ℝ, ∀ N' : ℕ, 1 ≤ c → c ≤ C m → N' ≤ N m →
      c * K * X.big ^ N' * (4 * K / X.big ^ D m) ≤ 1 := by
    intro c N' h0 h1 h3
    refine le_trans ?_ hsmall
    refine mul_le_mul_of_nonneg_right ?_ hε
    exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (by linarith)) (pow_le_pow_right₀ hX h3)
      (by positivity) (by positivity)
  have hu : 0 < X.u' := hLg.ratioU.1.trans_le hLg.ratioU.2.1
  have hM1 : 1 ≤ X.M' := by
    have h3 := (le_max_left 1 (4 * C m * K ^ 2)).trans hLg.range.2
    exact_mod_cast h3
  have hMX : (X.M' : ℝ) ≤ X.big := by
    have h3 : (X.M' : ℝ) ≤ X.M := by exact_mod_cast hLg.ratioM.1
    have h4 := hLg.one_le_p
    unfold StepData.big
    linarith
  have : Countable G := X.T.countable
  have : Countable G' := X.T'.countable
  set t : StepLabel G G' → ℝ := expMult (X.eps * X.big ^ D m) X.eps X.p with ht
  have ht1 : ∀ l, 1 ≤ t l := one_le_expMult hy0 hy1 he he1
  have hta : ∀ l, 0 ≤ t l * a l := fun l => mul_nonneg (zero_le_one.trans (ht1 l)) (ha.nonneg l)
  have hsiteE := hsite.mono (le_max_right sI sE) (fun _ => le_rfl) hta le_rfl
  obtain ⟨hsmooth, hcover, hsplit⟩ := hE r m 𝕜 n G' (StepLabel G G') X.selections X.T' X.u' X.M' K
    X.big (4 * K / X.big ^ D m) a t hL hu hM1 hMX hK ha ht1 hsiteE hε
    (hsm _ _ (hCE r m) (hC r hr m).2 (hNN r hr m).2)
  have hamp : ∀ θ : ℝ, 0 < θ →
      CE r m * K * X.big ^ NE r m * (4 * K / X.big ^ D m) / θ ≤ θ⁻¹ := by
    intro θ hθ
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (hsm _ _ (hCE r m) (hC r hr m).2 (hNN r hr m).2)
  have hroot : X.eps ≤ X.eps ^ (1 / 4 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one X.eps]
    exact Real.rpow_le_rpow_of_exponent_ge he he1 (by norm_num)
  have hprod : ∀ c : Tuple (Finset (StepLabel G G')), ∏ i, ∏ l ∈ c.2 i, t l =
      ∏ x ∈ Finset.univ.sigma c.2, t x.2 := fun c => by
    rw [Finset.prod_sigma]
  refine ⟨?_, ?_, hsplit, ?_, ?_⟩
  · -- all smooth terms
    refine (hsmooth (fun _ => True) ((X.eps * X.big ^ D m)⁻¹ ^ 2) (by positivity) ?_).mono ?_
    · intro c hc _
      obtain ⟨⟨l, hl⟩⟩ : Nonempty _ := (hc 0).1.nonempty
      rw [hprod, ← Finset.mul_prod_erase _ _
        (show (⟨0, l⟩ : Σ _ : Fin (c.1 + 1), StepLabel G G') ∈ Finset.univ.sigma c.2 by
          simpa using hl)]
      exact (sq_le_expMult hy0 hy1 he he1 hey l).trans (le_mul_of_one_le_right
        (zero_le_one.trans (ht1 l)) (Finset.one_le_prod₀ fun x _ => ht1 _))
    · refine (hamp _ (by positivity)).trans ?_
      rw [← inv_pow, inv_inv]
      calc (X.eps * X.big ^ D m) ^ 2 = X.eps * (X.eps * X.big ^ (2 * D m)) := by ring
        _ ≤ X.eps * 1 := mul_le_mul_of_nonneg_left hy2 he.le
        _ ≤ _ := by rwa [mul_one]
  · -- total order at least six
    refine (hsmooth (fun c => 6 ≤ X.selections.tupleOrder c) ((X.eps * X.big ^ D m)⁻¹ ^ 6)
      (by positivity) ?_).mono ?_
    · intro c _ h6
      rw [hprod]
      refine six_le_prod (p := X.p) hy0 hy1 he he1 hey (Finset.univ.sigma c.2)
        (fun x : Σ _ : Fin (c.1 + 1), StepLabel G G' => x.2) ?_
      rw [Finset.sum_sigma]
      exact h6
    · refine (hamp _ (by positivity)).trans ?_
      rw [← inv_pow, inv_inv]
      calc (X.eps * X.big ^ D m) ^ 6 = 1 * (X.eps ^ 6 * X.big ^ (6 * D m)) := by ring
        _ ≤ K * (X.eps ^ 6 * X.big ^ (6 * D m)) := mul_le_mul_of_nonneg_right hK (by positivity)
        _ = _ := by ring
  · -- the cover
    refine (hcover (X.eps⁻¹ ^ 10 * Real.exp √X.p) (by positivity) ?_).mono ?_
    · intro c hc
      obtain ⟨f, hf⟩ := hc.2.2
      obtain ⟨l, hl, hfl⟩ := Finset.mem_biUnion.1 hf
      have hle : X.eps⁻¹ ^ 10 * Real.exp √X.p ≤ t l := by
        cases l with
        | outMark f => simp [ht, expMult, StepLabel.IsExceptional, StepLabel.outs]
        | _ => simp [selections_outs, StepLabel.outs] at hfl
      rw [← Finset.mul_prod_erase c _ hl]
      exact hle.trans (le_mul_of_one_le_right
        (zero_le_one.trans (ht1 l)) (Finset.one_le_prod₀ fun x _ => ht1 _))
    · refine (hamp _ (by positivity)).trans ?_
      rw [mul_inv, ← inv_pow, inv_inv, ← Real.exp_neg]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
      exact (pow_le_of_le_one he.le he1 (by norm_num)).trans hroot
  · -- the identity
    intro _ _ vol V
    have hsite' : SiteLe X.T' X.M' (sI) X.supp a (4 * K / X.big ^ D m) :=
      hsite.mono (le_max_left sI sE) (fun l => le_mul_of_one_le_left (ha.nonneg l) (ht1 l)) hta
        le_rfl
    have h1 := hI r m 𝕜 n G' (StepLabel G G') X.selections X.T' X.u' X.M' K X.big
      (4 * K / X.big ^ D m) a hL hu hM1 hMX hK ha hsite'
      (hsm _ _ (hCI r m) (hC r hr m).1 (hNN r hr m).1) V
    rw [hP 𝕜 G G' X r δ κ rfl hR vol V, h1]
    unfold Periods.densityForm
    have h0 : X.T'.polySum X.sym 0 X.b X.u' V = 0 := by simp [Periods.polySum]
    rw [h0, sub_zero, sub_eq_add_neg, NormedSpace.exp_add_of_commute (Commute.all _ _)]
    simp only [mul_assoc]
    rfl

/-- Proposition p.exp.log (L1686–L1694) on the ordinary regular class. -/
theorem expLog (hS : LargeStep.Stmt) (hL : SelectionsLocal.Stmt) (hP : ProductIdentity.Stmt)
    (hB : SelectionBound.Stmt) (hI : LogIdentity.Stmt) (hE : LogBounds.Stmt) : ExpLog.Stmt := by
  intro n Cl s hn hCl hs
  exact (expLogDisk hS hL hP hB hI hE n Cl s hn hCl hs).forSteps (by omega)

end SigmaModel

