module

public import YMFlow.M3.Proofs.Compare.Cell
public import YMFlow.M3.Proofs.Compare.Decay
public import YMFlow.Lib.Ward.RV10

/-!
# l.compare: matrices over the slots of the joint space

Kernels as matrices over the slots (joint sites with a colour index), their decay (`ED`), covariance (`CM`), products, and the
pairing of two covariant vectors over the cell (`cs`), in which a covariant matrix moves from one vector to the other.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ}

/-- A matrix over the slots. -/
abbrev Mx (N : ℕ) : Type := JSlot N → JSlot N → T3
/-- A vector over the slots. -/
abbrev Vx (N : ℕ) : Type := JSlot N → T3

/-- The weight `1 + |x|` of a slot. -/
abbrev wJ (b : ℕ) : JSlot N → ℝ := wS (jointSiteSites b)

/-- The action of a matrix on a vector. -/
@[expose] def av (A : Mx N) (u : Vx N) : Vx N := fun x => ∑' y, A x y * u y

/-- Exponential decay away from the diagonal, with a polynomial factor in the first slot. -/
@[expose] def ED (b : ℕ) (A : Mx N) : Prop := ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℕ, ∀ x y,
  n3 (A x y) ≤ C * wJ b x ^ K * Real.exp (-(c * enorm4 ((jointSiteSites b).pos x.1 - (jointSiteSites b).pos y.1)))

/-- The kernel as a matrix over the slots, along injections of the sites. -/
@[expose] def emb {S S' : Type} (j : S → JSite) (j' : S' → JSite) (F : TKer N S S') : Mx N := fun x y => kSlots j j' (tl F.lab) ![x, y]

section Emb

variable {S S' S'' : Type} {j : S → JSite} {j' : S' → JSite} {j'' : S'' → JSite} (hj : Function.Injective j)
  (hj' : Function.Injective j') (hj'' : Function.Injective j'')

include hj hj' in
theorem emb_at (F : TKer N S S') (s : S) (α : LieIdx N) (s' : S') (β : LieIdx N) : emb j j' F (j s, α) (j' s', β) = tl F.lab (s, α) (s', β) :=
  kSlots_mk hj hj' (tl F.lab) rfl rfl

theorem emb_off_l (F : TKer N S S') {x : JSlot N} (h : ¬∃ s, j s = x.1) (y : JSlot N) : emb j j' F x y = 0 :=
  kSlots_off _ fun q => h q.1

theorem emb_off_r (F : TKer N S S') (x : JSlot N) {y : JSlot N} (h : ¬∃ s, j' s = y.1) : emb j j' F x y = 0 :=
  kSlots_off _ fun q => h q.2

include hj hj' in
/-- Two functions which vanish outside the images and agree on them agree. -/
theorem emb_ext {F : TKer N S S'} {A : Mx N} (h1 : ∀ x y, (¬∃ s, j s = x.1) → A x y = 0) (h2 : ∀ x y, (¬∃ s, j' s = y.1) → A x y = 0)
    (h : ∀ s α s' β, A (j s, α) (j' s', β) = tl F.lab (s, α) (s', β)) : A = emb j j' F := by
  funext x y
  by_cases q : ∃ s, j s = x.1
  · by_cases q' : ∃ s, j' s = y.1
    · obtain ⟨s, hs⟩ := q
      obtain ⟨s', hs'⟩ := q'
      obtain ⟨x, α⟩ := x
      obtain ⟨y, β⟩ := y
      subst hs hs'
      rw [h, emb_at hj hj']
    · rw [h2 _ _ q', emb_off_r _ _ q']
  · rw [h1 _ _ q, emb_off_l _ q]

include hj hj' in
theorem emb_tp (F : TKer N S S') : tp (emb j j' F) = emb j' j F.adj :=
  emb_ext hj' hj (fun _ _ h => emb_off_r _ _ h) (fun _ _ h => emb_off_l _ h _) fun s α s' β => emb_at hj hj' F s' β s α

include hj hj' in

include hj hj' in
theorem emb_sub (F G : TKer N S S') : (fun x y => emb j j' F x y - emb j j' G x y) = emb j j' (F - G) :=
  emb_ext hj hj' (fun _ _ h => by rw [emb_off_l _ h, emb_off_l _ h, sub_zero]) (fun _ _ h => by rw [emb_off_r _ _ h, emb_off_r _ _ h, sub_zero])
    fun s α s' β => by rw [emb_at hj hj', emb_at hj hj']; rfl

include hj hj' hj'' in
/-- The product of kernels is the product of the matrices. -/
theorem emb_mul {F : TKer N S S'} {G : TKer N S' S''} (h : ∀ x z, Summable fun y => n3 (emb j j' F x y) * n3 (emb j' j'' G y z)) :
    mm (emb j j' F) (emb j' j'' G) = emb j j'' (F.mul G) := by
  have hi : Function.Injective fun r : S' × LieIdx N => ((j' r.1, r.2) : JSlot N) := fun r r' e =>
    Prod.ext (hj' (Prod.mk.inj e).1) (Prod.mk.inj e).2
  have hn : ∀ p q, Summable fun r => n3 (tl F.lab p r) * n3 (tl G.lab r q) := fun p q =>
    ((h (j p.1, p.2) (j'' q.1, q.2)).comp_injective hi).congr fun r =>
      congrArg₂ (fun a b => n3 a * n3 b) (emb_at hj hj' F p.1 p.2 r.1 r.2) (emb_at hj' hj'' G r.1 r.2 q.1 q.2)
  refine emb_ext hj hj'' (fun x z q => ?_) (fun x z q => ?_) fun s α s' β => ?_
  · exact (tsum_congr fun y => by rw [emb_off_l _ q, zero_mul]).trans tsum_zero
  · exact (tsum_congr fun y => by rw [emb_off_r _ _ q, mul_zero]).trans tsum_zero
  · rw [NN.mul_lab (fun p q => hn p q)]
    refine (hi.tsum_eq fun y hy => ?_).symm.trans (tsum_congr fun r => ?_)
    · by_contra q
      refine hy ?_
      show emb j j' F _ y * _ = 0
      rw [emb_off_r _ _ fun ⟨s, hs⟩ => q ⟨(s, y.2), Prod.ext hs rfl⟩, zero_mul]
    · exact congrArg₂ (· * ·) (emb_at hj hj' F s α r.1 r.2) (emb_at hj' hj'' G r.1 r.2 s' β)

end Emb

/-! ## Weights and decay -/

section Decay

variable {b : ℕ} (hb : 0 < b)

include hb in
theorem isWt_J : IsWt (wJ (N := N) b) := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have e4 := YMFlow.Lib.Misc.enorm4_nonneg
  have sc : ∀ x : Dir → ℝ, enorm4 x = b * enorm4 ((b : ℝ)⁻¹ • x) := fun x => by
    rw [YMFlow.Lib.Misc.enorm4_smul (inv_nonneg.2 hb0.le), ← mul_assoc, mul_inv_cancel₀ hb0.ne', one_mul]
  refine isWt_of (T := (Dir ⊕ Dir) ⊕ Unit) (C := 2 * b)
    (Sum.elim (Sum.elim (fun e : Link ℤ => e.1) fun e => e.1) fun x => x)
    (Sum.map (Sum.map (fun e : Link ℤ => e.2) fun e : Link ℤ => e.2) fun _ : Pt ℤ => ()) ?_ ?_
  · rintro ((e | e) | x) ((f | f) | y) h
    all_goals first | (exfalso; have h' := (Prod.mk.inj h).2; simp at h'; done) | skip
    · have h2 := Sum.inl_injective (Sum.inl_injective (Prod.mk.inj h).2)
      exact congrArg _ (congrArg _ (Prod.ext (Prod.mk.inj h).1 h2))
    · have h2 := Sum.inr_injective (Sum.inl_injective (Prod.mk.inj h).2)
      exact congrArg _ (congrArg _ (Prod.ext (Prod.mk.inj h).1 h2))
    · exact congrArg _ (Prod.mk.inj h).1
  · rintro ((e | e) | x)
    · have h1 := ptR_le_midpt e
      have h2 := sc (midpt e)
      have h3 := e4 ((b : ℝ)⁻¹ • midpt e)
      show 1 + enorm4 (ptR e.1) ≤ 2 * b * (1 + enorm4 ((b : ℝ)⁻¹ • midpt e))
      nlinarith
    · have h1 := ptR_le_midpt e
      have h3 := e4 (midpt e)
      show 1 + enorm4 (ptR e.1) ≤ 2 * b * (1 + enorm4 (midpt e))
      nlinarith
    · have h2 := sc (ptR x)
      have h3 := e4 ((b : ℝ)⁻¹ • ptR x)
      show 1 + enorm4 (ptR x) ≤ 2 * b * (1 + enorm4 ((b : ℝ)⁻¹ • ptR x))
      nlinarith

/-- A vertex with two slots decays. -/
theorem ed_of_vok {X : Lie N} {V : (Fin 2 → JSlot N) → T3} (hb : 0 < b) (h : VOk X (jointSiteSites b) fun _ : Unit => V) :
    ED b fun x y => V ![x, y] := by
  obtain ⟨c, hc, C, hC, K, hV⟩ := h.dec_unif (sok_jointSite hb) (finCell_jointSite hb)
  refine ⟨c, hc, C, hC, K, fun x y => ?_⟩
  have h1 := hV () ![x.1, y.1] ![x.2, y.2] 0 1
  rw [← vec_pair] at h1
  refine h1.trans (le_of_eq ?_)
  rw [YMFlow.Lib.Misc.enorm4_sub_comm]
  rfl

/-- The transport of the weight. -/
theorem wJ_le (x y : JSlot N) : wJ b y ≤ wJ b x * (1 + enorm4 ((jointSiteSites b).pos x.1 - (jointSiteSites b).pos y.1)) :=
  w_le_dd _ _

/-- The polynomial factor may stand in the other slot. -/
theorem ED.tp {A : Mx N} (h : ED b A) : ED b (tp A) := by
  obtain ⟨c, hc, C, hC, K, h⟩ := h
  obtain ⟨A₁, hA0, hA⟩ := YMFlow.Lib.Series.one_add_pow_le_exp (b := c / 2) (by positivity) K
  refine ⟨c / 2, by positivity, C * A₁, by positivity, K, fun y x => (h x y).trans ?_⟩
  have e4 := YMFlow.Lib.Misc.enorm4_nonneg ((jointSiteSites b).pos y.1 - (jointSiteSites b).pos x.1)
  have hy : 0 ≤ wJ b y := zero_le_one.trans (wS_one_le _ _)
  have hx : 0 ≤ wJ b x := zero_le_one.trans (wS_one_le _ _)
  rw [YMFlow.Lib.Misc.enorm4_sub_comm]
  calc C * wJ b x ^ K * Real.exp (-(c * enorm4 ((jointSiteSites b).pos y.1 - (jointSiteSites b).pos x.1)))
      ≤ C * (wJ b y ^ K * (A₁ * Real.exp (c / 2 * enorm4 ((jointSiteSites b).pos y.1 - (jointSiteSites b).pos x.1)))) *
        Real.exp (-(c * enorm4 ((jointSiteSites b).pos y.1 - (jointSiteSites b).pos x.1))) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC) (Real.exp_pos _).le
        exact (pow_le_pow_left₀ hx (wJ_le y x) K).trans (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hA _ e4) (by positivity))
    _ = C * A₁ * wJ b y ^ K * Real.exp (c / 2 * enorm4 ((jointSiteSites b).pos y.1 - (jointSiteSites b).pos x.1) +
        -(c * enorm4 ((jointSiteSites b).pos y.1 - (jointSiteSites b).pos x.1))) := by rw [Real.exp_add]; ring
    _ = _ := by congr 2; ring

theorem ED.gd {A : Mx N} (h : ED b A) : GD (wJ b) (wJ b) A := fun Q => by
  obtain ⟨c, hc, C, hC, K, h⟩ := h
  obtain ⟨A₁, hA0, hA⟩ := YMFlow.Lib.Series.one_add_pow_le_exp hc Q
  refine ⟨K + Q, C * A₁, by positivity, fun x y => ?_⟩
  have e4 := YMFlow.Lib.Misc.enorm4_nonneg ((jointSiteSites b).pos x.1 - (jointSiteSites b).pos y.1)
  have hy : 0 ≤ wJ b y := zero_le_one.trans (wS_one_le _ _)
  have hx : 0 ≤ wJ b x := zero_le_one.trans (wS_one_le _ _)
  calc n3 (A x y) * wJ b y ^ Q ≤ C * wJ b x ^ K * Real.exp (-(c * enorm4 ((jointSiteSites b).pos x.1 - (jointSiteSites b).pos y.1))) *
        (wJ b x ^ Q * (A₁ * Real.exp (c * enorm4 ((jointSiteSites b).pos x.1 - (jointSiteSites b).pos y.1)))) := by
        refine mul_le_mul (h x y) ?_ (by positivity) (by positivity)
        exact (pow_le_pow_left₀ hy (wJ_le x y) Q).trans (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hA _ e4) (by positivity))
    _ = C * A₁ * wJ b x ^ (K + Q) * Real.exp (-(c * enorm4 ((jointSiteSites b).pos x.1 - (jointSiteSites b).pos y.1)) +
        c * enorm4 ((jointSiteSites b).pos x.1 - (jointSiteSites b).pos y.1)) := by rw [Real.exp_add, pow_add]; ring
    _ = _ := by rw [neg_add_cancel, Real.exp_zero, mul_one]

theorem ED.ll {A : Mx N} (h : ED b A) : LL (wJ b) (wJ b) A := ⟨h.gd, h.tp.gd⟩

include hb in
/-- The sum of an exponential over the slots. -/
theorem sum_exp {c : ℝ} (hc : 0 < c) : ∃ D : ℝ, 0 ≤ D ∧ ∀ x : JSlot N,
    (Summable fun y : JSlot N => Real.exp (-(c * enorm4 ((jointSiteSites b).pos y.1 - (jointSiteSites b).pos x.1)))) ∧
      ∑' y : JSlot N, Real.exp (-(c * enorm4 ((jointSiteSites b).pos y.1 - (jointSiteSites b).pos x.1))) ≤ D * wJ b x ^ 6 := by
  obtain ⟨A₁, hA0, hA⟩ := YMFlow.Lib.Series.one_add_pow_le_exp hc 6
  have e4 := YMFlow.Lib.Misc.enorm4_nonneg
  have w0 : ∀ x : JSlot N, 0 < wJ b x := fun x => zero_lt_one.trans_le (wS_one_le _ _)
  have hS := (isWt_J (N := N) hb).summ
  have key : ∀ x y : JSlot N, Real.exp (-(c * enorm4 ((jointSiteSites b).pos y.1 - (jointSiteSites b).pos x.1))) ≤
      A₁ * wJ b x ^ 6 * (wJ b y ^ 6)⁻¹ := fun x y => by
    have h1 := hA _ (e4 ((jointSiteSites b).pos y.1 - (jointSiteSites b).pos x.1))
    have h2 := pow_le_pow_left₀ (w0 y).le (wJ_le (b := b) x y) 6
    have h0 := w0 x
    rw [mul_pow, YMFlow.Lib.Misc.enorm4_sub_comm] at h2
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (w0 y) 6), Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    calc _ ≤ _ := h2
      _ ≤ wJ b x ^ 6 * (A₁ * Real.exp (c * enorm4 ((jointSiteSites b).pos y.1 - (jointSiteSites b).pos x.1))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have hs : ∀ x : JSlot N, Summable fun y : JSlot N => Real.exp (-(c * enorm4 ((jointSiteSites b).pos y.1 - (jointSiteSites b).pos x.1))) :=
    fun x => Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (key x) (hS.mul_left _)
  refine ⟨A₁ * ∑' y : JSlot N, (wJ b y ^ 6)⁻¹, mul_nonneg (by positivity) (tsum_nonneg fun y => by have := w0 y; positivity),
    fun x => ⟨hs x, ((hs x).tsum_le_tsum (key x) (hS.mul_left _)).trans (le_of_eq ?_)⟩⟩
  rw [tsum_mul_left]
  ring

include hb in
/-- The product of two matrices which decay decays. -/
theorem ED.mm {A B : Mx N} (h : ED b A) (h' : ED b B) : ED b (mm A B) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, K₁, h⟩ := h
  obtain ⟨c₂, hc₂, C₂, hC₂, K₂, h'⟩ := h'
  set c := min c₁ c₂ with hcd
  have hc : 0 < c := lt_min hc₁ hc₂
  have e4 := YMFlow.Lib.Misc.enorm4_nonneg
  have w0 : ∀ x : JSlot N, 0 ≤ wJ b x := fun x => zero_le_one.trans (wS_one_le _ _)
  obtain ⟨A₁, hA0, hA⟩ := YMFlow.Lib.Series.one_add_pow_le_exp (b := c / 4) (by positivity) K₂
  let P := (jointSiteSites b).pos
  have key : ∀ x y z : JSlot N, n3 (A x y * B y z) ≤ C₁ * C₂ * A₁ * wJ b x ^ (K₁ + K₂) * Real.exp (-(c / 2 * enorm4 (P z.1 - P x.1))) *
      Real.exp (-(c / 4 * enorm4 (P y.1 - P x.1))) := fun x y z => by
    refine (n3_mul_le _ _).trans (ctr_core hc hC₁ hC₂ hA0 hA (n3_nonneg _) ((h x y).trans ?_) (.inr ((h' y z).trans ?_)))
    · rw [YMFlow.Lib.Misc.enorm4_sub_comm]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (e4 _))))
        (mul_nonneg hC₁ (pow_nonneg (w0 x) _))
    · rw [YMFlow.Lib.Misc.enorm4_sub_comm]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (e4 _))))
        (mul_nonneg hC₂ (pow_nonneg (w0 y) _))
  have hb4 : (0 : ℝ) < c / 4 := by positivity
  obtain ⟨D, hD0, hD⟩ := sum_exp hb (N := N) hb4
  refine ⟨c / 2, by positivity, C₁ * C₂ * A₁ * D, by positivity, K₁ + K₂ + 6, fun x z => ?_⟩
  have hs : Summable fun y => n3 (A x y * B y z) := Summable.of_nonneg_of_le (fun _ => n3_nonneg _) (fun y => key x y z) ((hD x).1.mul_left _)
  refine (n3_tsum_le hs).trans ((hs.tsum_le_tsum (fun y => key x y z) ((hD x).1.mul_left _)).trans ?_)
  rw [tsum_mul_left, YMFlow.Lib.Misc.enorm4_sub_comm ((jointSiteSites b).pos x.1) ((jointSiteSites b).pos z.1)]
  have h0 := w0 x
  refine (mul_le_mul_of_nonneg_left (hD x).2 (by positivity)).trans (le_of_eq ?_)
  rw [pow_add _ (K₁ + K₂) 6]
  ring

end Decay

end YMFlow.M3.Proofs.Compare
