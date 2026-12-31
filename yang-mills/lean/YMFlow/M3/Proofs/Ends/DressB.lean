module

public import YMFlow.M3.Proofs.Ends.SplitErr
public import YMFlow.M3.Proofs.Ends.Dress
public import YMFlow.Lib.Ward.XQ1

/-!
# l.ends, helper: lines dressed by a kernel

For a kernel `L` with exponential decay and a line `G` of polynomial growth, `app L G` is a line (`tp_app`), and the product of lines is dressed
factor by factor (`app_mul`). `cut_glue`: two vertices joined by a weight of finite range.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.Lib.Ward
open YMFlow.Lib.Misc (enorm4_nonneg)

variable {N : ℕ} {S : Type} {X : Lie N} {dS : SiteData S} {cp : S → Pt ℤ} {I J I₁ I₂ : Type}

theorem wg_two (p q : S × LieIdx N) : wg dS ![p, q] = (1 + enorm4 (dS.pos p.1)) * (1 + enorm4 (dS.pos q.1)) := by
  unfold wg; rw [Fin.prod_univ_two]; rfl

theorem Vx.ln2 {L : (Fin 2 → S × LieIdx N) → T3} (h : Vx X dS L) : ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∃ A : ℝ, 0 ≤ A ∧ Ln dS c K A L := by
  obtain ⟨c, hc, K, A, hA, h⟩ := h.fd
  exact ⟨c, hc, K, A, hA, fun p q => by rw [← wg_two]; exact h ![p, q] 0 1⟩

section

variable [Fintype I] [Fintype J]

theorem app_sm (hS : StOk N dS cp) {L : (Fin 2 → S × LieIdx N) → T3} (hL : Vx X dS L) {G : (I → S × LieIdx N) → T3}
    (hG : ∃ K : ℕ, ∃ A : ℝ, 0 ≤ A ∧ Gb dS K A G) (i : I → S × LieIdx N) : Sm fun a : I → S × LieIdx N => (∏ r, L ![i r, a r]) * G a := by
  obtain ⟨c, hc, K, A, hA, hL⟩ := hL.ln2
  exact sm_app hS.ok hS.fc hc (L := fun _ => L) (fun _ => hL) hA hG i

/-- The dressed line has polynomial growth. -/
theorem app_gb (hS : StOk N dS cp) {L : (Fin 2 → S × LieIdx N) → T3} (hL : Vx X dS L) (M : ℕ) : ∃ K' : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (B : ℝ) (G : (I → S × LieIdx N) → T3), 0 ≤ B → Gb dS M B G → Gb dS K' (C * B) (app (fun _ => L) G) := by
  obtain ⟨c, hc, K, A, hA, hL⟩ := hL.ln2
  obtain ⟨C, hC, hCe⟩ := YMFlow.Lib.Series.one_add_pow_le_exp (half_pos hc) (K + M)
  obtain ⟨Z, hZ, hz⟩ := exp_slot N dS hS.wt (half_pos hc)
  refine ⟨K + (K + M) + 6, A ^ Fintype.card I * C ^ Fintype.card I * Z ^ Fintype.card I, by positivity, fun B G hB hG i => ?_⟩
  have hwi := one_le_wg (dS := dS) i
  have P := pi_sum (I := I) (B := fun _ => S × LieIdx N) (fun r x => Real.exp (-(c / 2 * enorm4 (dS.pos x.1 - dS.pos (i r).1))))
    (fun _ _ => (Real.exp_pos _).le) fun r => (hz (dS.pos (i r).1)).1
  have hb : ∀ a : I → S × LieIdx N, n3 ((∏ r, L ![i r, a r]) * G a) ≤ A ^ Fintype.card I * wg dS i ^ K * B * (wg dS i ^ (K + M) * C ^ Fintype.card I) *
      ∏ r, Real.exp (-(c / 2 * enorm4 (dS.pos (a r).1 - dS.pos (i r).1))) := fun a => by
    have h1 := ln_ed (I := I) (L := fun _ => L) (fun _ => hL) (Sum.elim i a)
    have hwa := one_le_wg (dS := dS) a
    have ew : wg dS (Sum.elim i a) = wg dS i * wg dS a := by unfold wg; rw [Fintype.prod_sum_type]; rfl
    have h3 := mul_le_mul_of_nonneg_left (slots_le (dS := dS) hCe i a) (show 0 ≤ A ^ Fintype.card I * wg dS i ^ K * B by positivity)
    refine (n3_mul_le _ _).trans ((mul_le_mul h1 (hG a) (n3_nonneg _) ((n3_nonneg _).trans h1)).trans ?_)
    rw [ew]
    refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_))
    · rw [mul_pow, pow_add]; ring
    · ring
  have P' := P.1.mul_left (A ^ Fintype.card I * wg dS i ^ K * B * (wg dS i ^ (K + M) * C ^ Fintype.card I))
  have hm : Sm fun a : I → S × LieIdx N => (∏ r, L ![i r, a r]) * G a := Sm.of_le P' hb
  refine (n3_tsum_le hm).trans ((Summable.tsum_le_tsum hb hm P').trans ?_)
  rw [tsum_mul_left]
  have h4 : ∑' x : I → S × LieIdx N, ∏ r, Real.exp (-(c / 2 * enorm4 (dS.pos (x r).1 - dS.pos (i r).1))) ≤ Z ^ Fintype.card I * wg dS i ^ 6 := by
    refine P.2.trans ((Finset.prod_le_prod (fun _ _ => tsum_nonneg fun _ => (Real.exp_pos _).le) fun r _ => (hz (dS.pos (i r).1)).2).trans (le_of_eq ?_))
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_pow]; rfl
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq ?_)
  rw [pow_add, pow_add]; ring

variable [DecidableEq I] [DecidableEq J]

theorem tp_app (hS : StOk N dS cp) {L : (Fin 2 → S × LieIdx N) → T3} (hL : Vx X dS L) {G : (I → S × LieIdx N) → T3} (hG : Tp X dS G) :
    Tp X dS (app (fun _ => L) G) where
  cv := Cv.fold hS.ok (V := fun g : I ⊕ I → S × LieIdx N => ∏ r, L ![g (.inl r), g (.inr r)]) (Cv.prod fun _ => hL.cv) hG.cv fun x => app_sm hS hL hG.gb x
  gb := by
    obtain ⟨K, A, hA, hG⟩ := hG.gb
    obtain ⟨K', C, hC, h⟩ := app_gb (I := I) hS hL K
    exact ⟨K', C * A, mul_nonneg hC hA, h A G hA hG⟩

end

theorem app_mul [Fintype I] [Fintype J] {L : (Fin 2 → S × LieIdx N) → T3} {G : (I → S × LieIdx N) → T3} {G' : (J → S × LieIdx N) → T3}
    (h : ∀ i : I → S × LieIdx N, Sm fun a : I → S × LieIdx N => (∏ r, L ![i r, a r]) * G a)
    (h' : ∀ i : J → S × LieIdx N, Sm fun a : J → S × LieIdx N => (∏ r, L ![i r, a r]) * G' a) (i : I ⊕ J → S × LieIdx N) :
    app (fun _ => L) (fun z : I ⊕ J → S × LieIdx N => G (fun r => z (.inl r)) * G' fun r => z (.inr r)) i =
      app (fun _ => L) G (fun r => i (.inl r)) * app (fun _ => L) G' fun r => i (.inr r) := by
  unfold app
  rw [← (YMFlow.Lib.Ward.tsum_mul_T3 (h _) (h' _)).2, ← (Equiv.sumArrowEquivProdArrow I J (S × LieIdx N)).symm.tsum_eq]
  refine tsum_congr fun p => ?_
  rw [Fintype.prod_sum_type]
  simp only [Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk, Sum.elim_inl, Sum.elim_inr]
  ring

theorem app_equiv [Fintype I] [Fintype J] (e : I ≃ J) {L : (Fin 2 → S × LieIdx N) → T3} (G : (I → S × LieIdx N) → T3) (i : J → S × LieIdx N) :
    app (fun _ => L) (fun z : J → S × LieIdx N => G fun r => z (e r)) i = app (fun _ => L) G fun r => i (e r) := by
  unfold app
  rw [← (e.arrowCongr (Equiv.refl (S × LieIdx N))).symm.tsum_eq]
  refine tsum_congr fun a => congrArg₂ (· * ·) ?_ rfl
  exact (Equiv.prod_comp e fun r => L ![i r, a r]).symm

variable (N dS I₁ I₂) in
/-- **Two vertices joined by a weight of range `M`**, linearly in the amplitudes. -/
theorem cut_glue [Fintype I₁] [Fintype I₂] [Nonempty I₁] [Nonempty I₂] {c : ℝ} (hc : 0 < c) (K : ℕ) {M : ℝ} (hM : 0 ≤ M) : ∃ K' : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (A₁ A₂ : ℝ) (D₁ : (I₁ → S × LieIdx N) → T3) (D₂ : (I₂ → S × LieIdx N) → T3) (w : (I₁ ⊕ I₂ → S × LieIdx N) → ℝ), 0 ≤ A₁ → 0 ≤ A₂ →
      Fd dS c K A₁ D₁ → Fd dS c K A₂ D₂ → (∀ z, |w z| ≤ 1) →
      (∀ z, w z ≠ 0 → ∃ a a' b b', enorm4 (dS.pos (z (.inl a)).1 - dS.pos (z (.inr b)).1) ≤
        M + enorm4 (dS.pos (z (.inl a)).1 - dS.pos (z (.inl a')).1) + enorm4 (dS.pos (z (.inr b)).1 - dS.pos (z (.inr b')).1)) →
      Fd dS (c / 2) K' (C * (A₁ * A₂)) fun z => w z • (D₁ (fun r => z (.inl r)) * D₂ fun r => z (.inr r)) := by
  refine ⟨Fintype.card I₁ * K + Fintype.card I₂ * K, Real.exp (c * M), (Real.exp_pos _).le, fun A₁ A₂ D₁ D₂ w hA₁ hA₂ h₁ h₂ hw hcut z r s => ?_⟩
  have w0 : 0 ≤ wg dS z := zero_le_one.trans (one_le_wg z)
  set P₁ := A₁ * wg dS z ^ (Fintype.card I₁ * K) with hP₁
  set P₂ := A₂ * wg dS z ^ (Fintype.card I₂ * K) with hP₂
  have p₁ : 0 ≤ P₁ := mul_nonneg hA₁ (pow_nonneg w0 _)
  have p₂ : 0 ≤ P₂ := mul_nonneg hA₂ (pow_nonneg w0 _)
  have e1 : ∀ a a' : I₁, n3 (D₁ fun r => z (.inl r)) ≤ P₁ * Real.exp (-(c * enorm4 (dS.pos (z (.inl a)).1 - dS.pos (z (.inl a')).1))) :=
    fun a a' => (h₁ _ a a').trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by
      rw [pow_mul]; exact pow_le_pow_left₀ (zero_le_one.trans (one_le_wg _)) (wg_comp (J := I₁) Sum.inl z) K) hA₁) (Real.exp_pos _).le)
  have e2 : ∀ a a' : I₂, n3 (D₂ fun r => z (.inr r)) ≤ P₂ * Real.exp (-(c * enorm4 (dS.pos (z (.inr a)).1 - dS.pos (z (.inr a')).1))) :=
    fun a a' => (h₂ _ a a').trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by
      rw [pow_mul]; exact pow_le_pow_left₀ (zero_le_one.trans (one_le_wg _)) (wg_comp (J := I₂) Sum.inr z) K) hA₂) (Real.exp_pos _).le)
  have fin : ∀ t : ℝ, n3 (D₁ fun r => z (.inl r)) * n3 (D₂ fun r => z (.inr r)) ≤ P₁ * P₂ * t →
      t ≤ Real.exp (c * M) * Real.exp (-(c / 2 * enorm4 (dS.pos (z r).1 - dS.pos (z s).1))) →
      n3 (w z • (D₁ (fun r => z (.inl r)) * D₂ fun r => z (.inr r))) ≤ Real.exp (c * M) * (A₁ * A₂) * wg dS z ^ (Fintype.card I₁ * K + Fintype.card I₂ * K) *
        Real.exp (-(c / 2 * enorm4 (dS.pos (z r).1 - dS.pos (z s).1))) := fun t h1 h2 => by
    rw [n3_smul]
    refine (mul_le_mul (hw z) ((n3_mul_le _ _).trans (h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg p₁ p₂)))) (n3_nonneg _) zero_le_one).trans (le_of_eq ?_)
    rw [hP₁, hP₂, pow_add]; ring
  by_cases q : w z = 0
  · show n3 (w z • _) ≤ _
    rw [q, zero_smul, n3_zero]; positivity
  obtain ⟨a, a', b, b', hab⟩ := hcut z q
  have exM : 1 ≤ Real.exp (c * M) := Real.one_le_exp (by positivity)
  have sq : ∀ {x u v P : ℝ}, 0 ≤ x → 0 ≤ P → x ≤ P * Real.exp (-u) → x ≤ P * Real.exp (-v) → x ≤ P * Real.exp (-(u / 2 + v / 2)) := fun {x u v P} hx hP h h' => by
    rcases le_total u v with q | q
    · exact h'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hP)
    · exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hP)
  have tri : ∀ x y v : Dir → ℝ, enorm4 (x - v) ≤ enorm4 (x - y) + enorm4 (y - v) := fun x y v => by
    have := YMFlow.Lib.Taylor.enorm4_add_le (x - y) (y - v)
    rwa [sub_add_sub_cancel] at this
  have one : ∀ x : Dir → ℝ, Real.exp (-(c * enorm4 x)) ≤ 1 := fun x => Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc.le (enorm4_nonneg x)))
  have mix : ∀ (x : I₁) (y : I₂), n3 (D₁ fun r => z (.inl r)) * n3 (D₂ fun r => z (.inr r)) ≤ P₁ * P₂ *
      (Real.exp (c * M) * Real.exp (-(c / 2 * enorm4 (dS.pos (z (.inl x)).1 - dS.pos (z (.inr y)).1)))) := fun x y => by
    have k1 := sq (n3_nonneg _) p₁ (e1 x a) (e1 a a')
    have k2 := sq (n3_nonneg _) p₂ (e2 b y) (e2 b b')
    refine (mul_le_mul k1 k2 (n3_nonneg _) (mul_nonneg p₁ (Real.exp_pos _).le)).trans ?_
    rw [mul_mul_mul_comm, ← Real.exp_add, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mul_nonneg p₁ p₂)
    have t1 := tri (dS.pos (z (.inl x)).1) (dS.pos (z (.inl a)).1) (dS.pos (z (.inr y)).1)
    have t2 := tri (dS.pos (z (.inl a)).1) (dS.pos (z (.inr b)).1) (dS.pos (z (.inr y)).1)
    have := mul_le_mul_of_nonneg_left (t1.trans (add_le_add le_rfl (t2.trans (add_le_add hab le_rfl)))) hc.le
    nlinarith [mul_nonneg hc.le hM]
  have half : ∀ x : Dir → ℝ, Real.exp (-(c * enorm4 x)) ≤ Real.exp (c * M) * Real.exp (-(c / 2 * enorm4 x)) := fun x => by
    refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le exM)
    exact Real.exp_le_exp.2 (by nlinarith [enorm4_nonneg x, mul_nonneg hc.le (enorm4_nonneg x)])
  rcases r with r | r <;> rcases s with s | s
  · refine fin _ ((mul_le_mul (e1 r s) ((e2 b b').trans (mul_le_of_le_one_right p₂ (one _))) (n3_nonneg _) (mul_nonneg p₁ (Real.exp_pos _).le)).trans
      (le_of_eq (by ring))) (half _)
  · exact fin _ (mix r s) le_rfl
  · exact fin _ (mix s r) (by rw [YMFlow.Lib.Misc.enorm4_sub_comm])
  · refine fin _ ((mul_le_mul ((e1 a a').trans (mul_le_of_le_one_right p₁ (one _))) (e2 r s) (n3_nonneg _) p₁).trans (le_of_eq (by ring))) (half _)

end YMFlow.M3.Proofs.Ends
