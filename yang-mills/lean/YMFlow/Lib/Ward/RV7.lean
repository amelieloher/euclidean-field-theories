module

public import YMFlow.Lib.Ward.RV6

/-!
# YMFlow.Lib.Ward.RV7

Library subject `Ward`: the sum over a common label of two vertices is a vertex.

* `FinCell dS`: finitely many sites up to the translations; `summable_sites`, `VOk.dec_unif` (the decay from every slot, with a
  constant of polynomial growth in the position of the slot).
* `C1.growth`: a covariant function of one label grows at most polynomially.
* `ctr V W`: the sum over the common first label of `V` and `W`; the slots of `V` come first, then those of `W`.
  `VOk.contract`: the properties `VOk` of `V` and `W` give those of `ctr V W`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter YMFlow YMFlow.M3
open YMFlow.Lib.Taylor (phT)
open YMFlow.Lib.SUChart (Ex)
variable {N : ℕ}

/-! ## Sites -/

section Sites

variable {S : Type} {dS : SiteData S}

/-- Up to the translations there are finitely many sites. -/
def FinCell (dS : SiteData S) : Prop := ∃ E : Finset S, ∀ s, ∃ u, ∃ e ∈ E, dS.shift u e = s

theorem finCell_jointSite {b : ℕ} (hb : 0 < b) : FinCell (jointSiteSites b) := by
  refine ⟨(finite_cell hb).toFinset, fun s => ⟨sCellPt b s, (jointSiteSites b).shift (-sCellPt b s) s, ?_, ?_⟩⟩
  · rw [Set.Finite.mem_toFinset]
    show sCellPt b _ = 0
    rw [sCellPt_tr hb, add_neg_cancel]
  · have := (sok_jointSite hb).neg (-sCellPt b s) s
    rwa [neg_neg] at this

theorem finCell_link : FinCell linkSites :=
  ⟨Finset.univ.image fun d : Dir => ((0 : Pt ℤ), d), fun e => ⟨e.1, (0, e.2), Finset.mem_image_of_mem _ (Finset.mem_univ _), by
    simp [linkSites]⟩⟩

theorem finCell_pt : FinCell ptSites := ⟨{0}, fun x => ⟨x, 0, Finset.mem_singleton_self _, by simp [ptSites]⟩⟩

/-- The sites of the joint links. -/
theorem finCell_jointLink {b : ℕ} (hb : 0 < b) : FinCell (jointLinkSites b) := by
  obtain ⟨E, hE⟩ := finCell_jointSite hb
  refine ⟨E.toLeft, fun s => ?_⟩
  obtain ⟨u, e, he, h⟩ := hE (.inl s)
  cases e with
  | inl e => exact ⟨u, e, Finset.mem_toLeft.2 he, Sum.inl_injective h⟩
  | inr e => cases h

theorem summable_sites (hF : SOk dS) (hE : FinCell dS) {c : ℝ} (hc : 0 < c) (p : Dir → ℝ) :
    Summable fun s : S => Real.exp (-(c * enorm4 (dS.pos s - p))) := by
  obtain ⟨E, hE⟩ := hE
  choose u e he hs using hE
  obtain ⟨A, hA0, hA⟩ := YMFlow.Lib.Series.one_add_pow_le_exp hc 6
  have h1 : Summable fun q : Pt ℤ × E => ((1 + enorm4 (ptR q.1)) ^ 6)⁻¹ * Real.exp (c * enorm4 (p - dS.pos q.2.1)) :=
    summable_pt.mul_of_nonneg (Summable.of_finite (f := fun e : E => Real.exp (c * enorm4 (p - dS.pos e.1))))
      (fun x => by have := YMFlow.Lib.Misc.enorm4_nonneg (ptR x); positivity) fun _ => (Real.exp_pos _).le
  have hi : Function.Injective fun s : S => ((u s, ⟨e s, he s⟩) : Pt ℤ × E) := fun s s' h => by
    have h1 := (Prod.mk.inj h).1
    have h2 := congrArg Subtype.val (Prod.mk.inj h).2
    rw [← hs s, ← hs s', h1]
    exact congrArg _ h2
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun s => ?_) ((h1.comp_injective hi).mul_left A)
  show _ ≤ A * (((1 + enorm4 (ptR (u s))) ^ 6)⁻¹ * Real.exp (c * enorm4 (p - dS.pos (e s))))
  have h3 : dS.pos s = dS.pos (e s) + ptR (u s) := by conv_lhs => rw [← hs s, hF.pos]
  have hu := YMFlow.Lib.Misc.enorm4_nonneg (ptR (u s))
  have h4 : enorm4 (ptR (u s)) ≤ enorm4 (dS.pos s - p) + enorm4 (p - dS.pos (e s)) := by
    have := YMFlow.Lib.Taylor.enorm4_add_le (dS.pos s - p) (p - dS.pos (e s))
    rwa [sub_add_sub_cancel, h3, add_sub_cancel_left, ← h3] at this
  have h5 := hA _ hu
  have h6 : 0 < (1 + enorm4 (ptR (u s))) ^ 6 := by positivity
  rw [mul_left_comm, ← div_eq_inv_mul, le_div_iff₀ h6]
  calc _ ≤ Real.exp (-(c * enorm4 (dS.pos s - p))) * (A * Real.exp (c * enorm4 (ptR (u s)))) := by gcongr
    _ = A * Real.exp (-(c * enorm4 (dS.pos s - p)) + c * enorm4 (ptR (u s))) := by rw [Real.exp_add]; ring
    _ ≤ _ := by gcongr; nlinarith

end Sites

/-! ## The decay from every slot -/

theorem VOk.dec_unif {ι : Type*} {S : Type} {X : Lie N} {dS : SiteData S} {m : ℕ} {V : ι → (Fin m → S × LieIdx N) → T3}
    (h : VOk X dS V) (hF : SOk dS) (hE : FinCell dS) : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℕ,
      ∀ i (s : Fin m → S) (α : Fin m → LieIdx N) (r₀ r : Fin m), n3 (V i fun r => (s r, α r)) ≤
        C * (1 + enorm4 (dS.pos (s r₀))) ^ K * Real.exp (-(c * enorm4 (dS.pos (s r) - dS.pos (s r₀)))) := by
  classical
  obtain ⟨c, hc, hd⟩ := h.dec
  obtain ⟨E, hE⟩ := hE
  choose C₀ hC₀ using hd
  obtain ⟨A, hA0, hA⟩ := YMFlow.Lib.Series.one_add_pow_le_exp (half_pos hc) (2 * m)
  have hcA := YMFlow.Lib.Taylor.cA_nonneg (adMat X)
  set a : ℝ := 3 * YMFlow.Lib.Taylor.cA (adMat X) with ha
  have ha0 : 0 ≤ a := by positivity
  set P : ℝ := ∑ e ∈ E, enorm4 (dS.pos e) with hP
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ => YMFlow.Lib.Misc.enorm4_nonneg _
  set B : ℝ := ∑ r₀ : Fin m, ∑ e ∈ E, |C₀ r₀ e| with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  set D₀ : ℝ := (Fintype.card (Fin m → LieIdx N) : ℝ) * ((a * ((1 + P) ^ 2 * (1 + P) ^ 2)) ^ m * A * B) with hD₀
  refine ⟨c / 2, half_pos hc, D₀, by positivity, 2 * m, fun i s α r₀ r => ?_⟩
  obtain ⟨u, e, he, hs⟩ := hE (s r₀)
  set s' : Fin m → S := fun r => dS.shift (-u) (s r) with hs'
  have hb : ∀ r, dS.shift u (s' r) = s r := fun r => by have := hF.neg (-u) (s r); rwa [neg_neg] at this
  have h0 : s' r₀ = e := by show dS.shift (-u) (s r₀) = e; rw [← hs]; exact hF.neg u e
  have hpe : enorm4 (dS.pos e) ≤ P := Finset.single_le_sum (f := fun e => enorm4 (dS.pos e))
    (fun _ _ => YMFlow.Lib.Misc.enorm4_nonneg _) he
  have hpos : ∀ r, dS.pos (s r) = dS.pos (s' r) + ptR u := fun r => by rw [← hb r, hF.pos]
  set w : ℝ := 1 + enorm4 (dS.pos (s r₀)) with hw
  have hw1 : 1 ≤ w := by rw [hw]; linarith [YMFlow.Lib.Misc.enorm4_nonneg (dS.pos (s r₀))]
  have hu : 1 + |(u 0 : ℝ)| ≤ (1 + P) * w := by
    have h1 : |(u 0 : ℝ)| ≤ enorm4 (ptR u) := YMFlow.Lib.Misc.abs_le_enorm4 (ptR u) 0
    have h2 := YMFlow.Lib.Taylor.enorm4_add_le (dS.pos (s r₀)) (-dS.pos e)
    rw [YMFlow.Lib.Taylor.enorm4_neg, hpos r₀, h0, ← sub_eq_add_neg, add_sub_cancel_left, ← h0, ← hpos r₀] at h2
    rw [h0] at h2
    nlinarith [YMFlow.Lib.Misc.enorm4_nonneg (dS.pos (s r₀))]
  obtain ⟨r₁, -, hr₁⟩ := Finset.exists_max_image Finset.univ (fun r => enorm4 (dS.pos (s' r) - dS.pos e)) ⟨r₀, Finset.mem_univ _⟩
  set D : ℝ := enorm4 (dS.pos (s' r₁) - dS.pos e) with hD
  have hD0 : 0 ≤ D := YMFlow.Lib.Misc.enorm4_nonneg _
  have hV : ∀ β : Fin m → LieIdx N, n3 (V i fun r => (s' r, β r)) ≤ B * Real.exp (-(c * D)) := fun β => by
    refine (hC₀ r₀ e i s' β h0 r₁).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (Real.exp_pos _).le)
    exact (Finset.single_le_sum (f := fun e => |C₀ r₀ e|) (fun _ _ => abs_nonneg _) he).trans
      (Finset.single_le_sum (f := fun r₀ => ∑ e ∈ E, |C₀ r₀ e|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ r₀))
  have hph : ∀ β : Fin m → LieIdx N, n3 (∏ r, tT fun t => phT X t u (dS.pos (s' r)) (β r) (α r)) ≤
      (a * ((1 + P) ^ 2 * (1 + P) ^ 2)) ^ m * (w ^ (2 * m) * (A * Real.exp (c / 2 * D))) := fun β => by
    have h1 : ∀ r ∈ (Finset.univ : Finset (Fin m)), n3 (tT fun t => phT X t u (dS.pos (s' r)) (β r) (α r)) ≤
        a * (((1 + P) * w) ^ 2 * ((1 + P) * (1 + D)) ^ 2) := fun r _ => by
      refine (n3_eM_le X u (dS.pos (s' r)) (β r) (α r)).trans ?_
      have h2 : 1 + enorm4 (dS.pos (s' r)) ≤ (1 + P) * (1 + D) := by
        have h3 := YMFlow.Lib.Taylor.enorm4_add_le (dS.pos (s' r) - dS.pos e) (dS.pos e)
        rw [sub_add_cancel] at h3
        have h4 := hr₁ r (Finset.mem_univ r)
        nlinarith
      have h5 := YMFlow.Lib.Misc.enorm4_nonneg (dS.pos (s' r))
      calc 3 * (1 + |(u 0 : ℝ)|) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X) * (1 + enorm4 (dS.pos (s' r))) ^ 2
          = a * ((1 + |(u 0 : ℝ)|) ^ 2 * (1 + enorm4 (dS.pos (s' r))) ^ 2) := by rw [ha]; ring
        _ ≤ _ := by gcongr
    refine (n3_prod_le _ _ h1).trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
    have h2 := hA D hD0
    calc (a * (((1 + P) * w) ^ 2 * ((1 + P) * (1 + D)) ^ 2)) ^ m
        = (a * ((1 + P) ^ 2 * (1 + P) ^ 2)) ^ m * (w ^ (2 * m) * (1 + D) ^ (2 * m)) := by
          rw [pow_mul w, pow_mul (1 + D), ← mul_pow (w ^ 2) ((1 + D) ^ 2) m, ← mul_pow (a * _) (w ^ 2 * (1 + D) ^ 2) m]
          congr 1; ring
      _ ≤ _ := by gcongr
  have hr : enorm4 (dS.pos (s r) - dS.pos (s r₀)) ≤ D := by
    rw [hpos r, hpos r₀, add_sub_add_right_eq_sub, h0]; exact hr₁ r (Finset.mem_univ r)
  have e1 : (fun r => (s r, α r)) = fun r => (dS.shift u (s' r), α r) := funext fun r => by rw [hb]
  rw [e1, h.cv i u s' α]
  refine (n3_sum_le _ _).trans ((Finset.sum_le_sum fun β _ => (n3_mul_le _ _).trans
    (mul_le_mul (hph β) (hV β) (n3_nonneg _) (by positivity))).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have e2 : Real.exp (c / 2 * D) * Real.exp (-(c * D)) = Real.exp (-(c / 2 * D)) := by rw [← Real.exp_add]; congr 1; ring
  calc _ = D₀ * w ^ (2 * m) * (Real.exp (c / 2 * D) * Real.exp (-(c * D))) := by rw [hD₀]; ring
    _ = D₀ * w ^ (2 * m) * Real.exp (-(c / 2 * D)) := by rw [e2]
    _ ≤ _ := by gcongr

/-! ## The sum over a common label -/

section Ctr

variable {S : Type} {m n : ℕ}

/-- The sum over the common first label of two vertices: the slots of `V`, then the slots of `W`. -/
def ctr (V : (Fin (m + 1) → S × LieIdx N) → T3) (W : (Fin (n + 1) → S × LieIdx N) → T3) (cfg : Fin (m + n) → S × LieIdx N) : T3 :=
  ∑' s : S, ∑ γ, V (Fin.cons (s, γ) fun r => cfg (Fin.castAdd n r)) * W (Fin.cons (s, γ) fun r => cfg (Fin.natAdd m r))

theorem cons_pair {A B : Type} (x : A) (a : B) (s : Fin m → A) (α : Fin m → B) :
    (Fin.cons (x, a) fun r => (s r, α r) : Fin (m + 1) → A × B) =
      fun r => ((Fin.cons x s : Fin (m + 1) → A) r, (Fin.cons a α : Fin (m + 1) → B) r) :=
  funext fun r => Fin.cases rfl (fun _ => rfl) r

/-- The matrix of `exp(x ad_X)` is orthogonal, over `T3`. -/
theorem tT_Ex_orth (X : Lie N) (x : ℝ) (a b : LieIdx N) :
    (∑ γ, (tT fun _ => Ex X x a γ) * tT fun _ => Ex X x b γ) = if a = b then 1 else 0 := by
  have e : (∑ γ, Ex X x a γ * Ex X x b γ) = if a = b then 1 else 0 := by
    have h1 : Ex X x * (Ex X x).transpose = 1 := by
      rw [YMFlow.Lib.SUChart.Ex_transpose, ← YMFlow.Lib.SUChart.Ex_add, add_neg_cancel, YMFlow.Lib.SUChart.Ex_zero]
    have := congrFun (congrFun h1 a) b
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  have e2 : ∀ γ, (tT fun _ => Ex X x a γ) * (tT fun _ => Ex X x b γ) = tT fun _ => Ex X x a γ * Ex X x b γ := fun γ =>
    (tT_mul contDiffAt_const contDiffAt_const).symm
  rw [Finset.sum_congr rfl fun γ _ => e2 γ, ← tT_sum _ _ fun γ => contDiffAt_const, e, tT_const]
  split_ifs <;> simp

/-- The sum over the colour of the common label is invariant under orthogonal matrices. -/
theorem sum_orth {I R : Type} [Fintype I] [DecidableEq I] [CommRing R] {M : I → I → R}
    (hM : ∀ a b, ∑ γ, M a γ * M b γ = if a = b then 1 else 0) (A B : I → R) :
    ∑ γ, (∑ a, M a γ * A a) * (∑ b, M b γ * B b) = ∑ a, A a * B a := by
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  have e : ∀ b, ∑ γ, M a γ * A a * (M b γ * B b) = (if a = b then 1 else 0) * (A a * B b) := fun b => by
    rw [← hM a b, Finset.sum_mul]
    exact Finset.sum_congr rfl fun γ _ => by ring
  simp only [e, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The transformation of the first slot separately. -/
theorem tr_cons {σ : S → S} {M : S → LieIdx N → LieIdx N → T3} {V : (Fin (m + 1) → S × LieIdx N) → T3}
    (hV : ∀ (s : Fin (m + 1) → S) (α : Fin (m + 1) → LieIdx N), V (fun r => (σ (s r), α r)) = ∑ β : Fin (m + 1) → LieIdx N, (∏ r, M (s r) (β r) (α r)) * V fun r => (s r, β r))
    (x : S) (γ : LieIdx N) (s : Fin m → S) (α : Fin m → LieIdx N) : V (Fin.cons (σ x, γ) fun r => (σ (s r), α r)) =
      ∑ a, M x a γ * ∑ β : Fin m → LieIdx N, (∏ r, M (s r) (β r) (α r)) * V (Fin.cons (x, a) fun r => (s r, β r)) := by
  have e : (Fin.cons (σ x, γ) fun r => (σ (s r), α r) : Fin (m + 1) → S × LieIdx N) =
      fun r => (σ ((Fin.cons x s : Fin (m + 1) → S) r), (Fin.cons γ α : Fin (m + 1) → LieIdx N) r) :=
    funext fun r => Fin.cases rfl (fun _ => rfl) r
  rw [e, hV, ← (Fin.consEquiv fun _ : Fin (m + 1) => LieIdx N).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Fin.prod_univ_succ, cons_pair, ← mul_assoc]
  rfl

/-- The sum over a common label in transformed slots, for orthogonal matrices. -/
theorem ctr_tr (σ : S ≃ S) {M : S → LieIdx N → LieIdx N → T3} (hM : ∀ s a b, ∑ γ, M s a γ * M s b γ = if a = b then 1 else 0)
    {V : (Fin (m + 1) → S × LieIdx N) → T3} {W : (Fin (n + 1) → S × LieIdx N) → T3}
    (hV : ∀ (s : Fin (m + 1) → S) (α : Fin (m + 1) → LieIdx N), V (fun r => (σ (s r), α r)) = ∑ β : Fin (m + 1) → LieIdx N, (∏ r, M (s r) (β r) (α r)) * V fun r => (s r, β r))
    (hW : ∀ (s : Fin (n + 1) → S) (α : Fin (n + 1) → LieIdx N), W (fun r => (σ (s r), α r)) = ∑ β : Fin (n + 1) → LieIdx N, (∏ r, M (s r) (β r) (α r)) * W fun r => (s r, β r))
    (s : Fin (m + n) → S) (α : Fin (m + n) → LieIdx N)
    (sm : ∀ β : Fin (m + n) → LieIdx N, Sm fun x : S => ∑ γ, V (Fin.cons (x, γ) fun r => (s (Fin.castAdd n r), β (Fin.castAdd n r))) *
      W (Fin.cons (x, γ) fun r => (s (Fin.natAdd m r), β (Fin.natAdd m r)))) :
    ctr V W (fun r => (σ (s r), α r)) = ∑ β : Fin (m + n) → LieIdx N, (∏ r, M (s r) (β r) (α r)) * ctr V W fun r => (s r, β r) := by
  unfold ctr
  rw [← σ.tsum_eq]
  have e : ∀ x, ∑ γ, V (Fin.cons (σ x, γ) fun r => (σ (s (Fin.castAdd n r)), α (Fin.castAdd n r))) *
      W (Fin.cons (σ x, γ) fun r => (σ (s (Fin.natAdd m r)), α (Fin.natAdd m r))) =
      ∑ β : Fin (m + n) → LieIdx N, (∏ r, M (s r) (β r) (α r)) *
        ∑ γ, V (Fin.cons (x, γ) fun r => (s (Fin.castAdd n r), β (Fin.castAdd n r))) *
          W (Fin.cons (x, γ) fun r => (s (Fin.natAdd m r), β (Fin.natAdd m r))) := fun x => by
    simp only [tr_cons hV x _ (fun r => s (Fin.castAdd n r)) fun r => α (Fin.castAdd n r),
      tr_cons hW x _ (fun r => s (Fin.natAdd m r)) fun r => α (Fin.natAdd m r)]
    rw [sum_orth (hM x), ← (Fin.appendEquiv m n).sum_comp, Fintype.sum_prod_type]
    simp only [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Fin.prod_univ_add]
    simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.append_left, Fin.append_right]
    ring
  rw [tsum_congr e, Summable.tsum_finsetSum fun β _ => ((sm β).mul_left _).summable]
  exact Finset.sum_congr rfl fun β _ => (sm β).summable.tsum_mul_left _

end Ctr

/-- The bound of one term: `p₀` is the position of the given slot of the first vertex, `x` that of the common label, `q` that of another
slot of one of the two vertices. -/
theorem ctr_core {c C₁ C₂ A : ℝ} {K₁ K₂ : ℕ} (hc : 0 < c) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hA0 : 0 ≤ A)
    (hA : ∀ d : ℝ, 0 ≤ d → (1 + d) ^ K₂ ≤ A * Real.exp (c / 4 * d)) {v w : ℝ} (hw : 0 ≤ w) {p₀ x q : Dir → ℝ}
    (h1 : v ≤ C₁ * (1 + enorm4 p₀) ^ K₁ * Real.exp (-(c * enorm4 (x - p₀))))
    (h2 : (v ≤ C₁ * (1 + enorm4 p₀) ^ K₁ * Real.exp (-(c * enorm4 (q - p₀))) ∧ w ≤ C₂ * (1 + enorm4 x) ^ K₂) ∨
      w ≤ C₂ * (1 + enorm4 x) ^ K₂ * Real.exp (-(c * enorm4 (q - x)))) :
    v * w ≤ C₁ * C₂ * A * (1 + enorm4 p₀) ^ (K₁ + K₂) * Real.exp (-(c / 2 * enorm4 (q - p₀))) *
      Real.exp (-(c / 4 * enorm4 (x - p₀))) := by
  have hp := YMFlow.Lib.Misc.enorm4_nonneg p₀
  have hx := YMFlow.Lib.Misc.enorm4_nonneg x
  have ha := YMFlow.Lib.Misc.enorm4_nonneg (x - p₀)
  have hq := YMFlow.Lib.Misc.enorm4_nonneg (q - x)
  have hb := YMFlow.Lib.Misc.enorm4_nonneg (q - p₀)
  have hX : (1 + enorm4 x) ^ K₂ ≤ (1 + enorm4 p₀) ^ K₂ * (A * Real.exp (c / 4 * enorm4 (x - p₀))) := by
    have h3 := YMFlow.Lib.Taylor.enorm4_add_le (x - p₀) p₀
    rw [sub_add_cancel] at h3
    calc (1 + enorm4 x) ^ K₂ ≤ ((1 + enorm4 p₀) * (1 + enorm4 (x - p₀))) ^ K₂ :=
          pow_le_pow_left₀ (by positivity) (by nlinarith) _
      _ = (1 + enorm4 p₀) ^ K₂ * (1 + enorm4 (x - p₀)) ^ K₂ := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hA _ ha) (by positivity)
  have fin : ∀ E₁ E₂ : ℝ, E₁ + E₂ + c / 4 * enorm4 (x - p₀) ≤ -(c / 2 * enorm4 (q - p₀)) + -(c / 4 * enorm4 (x - p₀)) →
      v ≤ C₁ * (1 + enorm4 p₀) ^ K₁ * Real.exp E₁ → w ≤ C₂ * (1 + enorm4 x) ^ K₂ * Real.exp E₂ →
      v * w ≤ C₁ * C₂ * A * (1 + enorm4 p₀) ^ (K₁ + K₂) * Real.exp (-(c / 2 * enorm4 (q - p₀))) *
        Real.exp (-(c / 4 * enorm4 (x - p₀))) := fun E₁ E₂ hE g1 g2 => by
    calc v * w ≤ (C₁ * (1 + enorm4 p₀) ^ K₁ * Real.exp E₁) * (C₂ * (1 + enorm4 x) ^ K₂ * Real.exp E₂) :=
          mul_le_mul g1 g2 hw (by positivity)
      _ ≤ (C₁ * (1 + enorm4 p₀) ^ K₁ * Real.exp E₁) *
          (C₂ * ((1 + enorm4 p₀) ^ K₂ * (A * Real.exp (c / 4 * enorm4 (x - p₀)))) * Real.exp E₂) := by gcongr
      _ = C₁ * C₂ * A * (1 + enorm4 p₀) ^ (K₁ + K₂) * Real.exp (E₁ + E₂ + c / 4 * enorm4 (x - p₀)) := by
          rw [Real.exp_add, Real.exp_add, pow_add]; ring
      _ ≤ C₁ * C₂ * A * (1 + enorm4 p₀) ^ (K₁ + K₂) *
          Real.exp (-(c / 2 * enorm4 (q - p₀)) + -(c / 4 * enorm4 (x - p₀))) := by gcongr
      _ = _ := by rw [Real.exp_add]; ring
  rcases h2 with ⟨h2, h3⟩ | h2
  · rcases le_total (enorm4 (x - p₀)) (enorm4 (q - p₀)) with g | g
    · refine fin _ 0 ?_ h2 (by rwa [Real.exp_zero, mul_one]); nlinarith
    · refine fin _ 0 ?_ h1 (by rwa [Real.exp_zero, mul_one]); nlinarith
  · refine fin _ _ ?_ h1 h2
    have h4 := YMFlow.Lib.Taylor.enorm4_add_le (q - x) (x - p₀)
    rw [sub_add_sub_cancel] at h4
    nlinarith

section Main

variable {ι : Type*} {S : Type} {X : Lie N} {dS : SiteData S} {m n : ℕ} {V : ι → (Fin (m + 1) → S × LieIdx N) → T3}
  {W : ι → (Fin (n + 1) → S × LieIdx N) → T3}

/-- The terms of the sum over the common label. -/
theorem VOk.ctr_bound (h : VOk X dS V) (h' : VOk X dS W) (hF : SOk dS) (hE : FinCell dS) : ∃ c : ℝ, 0 < c ∧
    ∀ (r₀ : Fin (m + n)) (s₀ : S), ∃ B : ℝ, 0 ≤ B ∧ ∀ i (s : Fin (m + n) → S) (α : Fin (m + n) → LieIdx N), s r₀ = s₀ → ∀ r x γ,
      n3 (V i (Fin.cons (x, γ) fun r => (s (Fin.castAdd n r), α (Fin.castAdd n r))) *
        W i (Fin.cons (x, γ) fun r => (s (Fin.natAdd m r), α (Fin.natAdd m r)))) ≤
      B * Real.exp (-(c / 2 * enorm4 (dS.pos (s r) - dS.pos s₀))) * Real.exp (-(c / 4 * enorm4 (dS.pos x - dS.pos s₀))) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, K₁, hV⟩ := h.dec_unif hF hE
  obtain ⟨c₂, hc₂, C₂, hC₂, K₂, hW⟩ := h'.dec_unif hF hE
  set c := min c₁ c₂ with hcd
  have hc : 0 < c := lt_min hc₁ hc₂
  have weak : ∀ {c' C w : ℝ} {K : ℕ} {a d v : ℝ}, c ≤ c' → 0 ≤ C → 0 ≤ a → 0 ≤ d → v ≤ C * (1 + a) ^ K * Real.exp (-(c' * d)) →
      v ≤ C * (1 + a) ^ K * Real.exp (-(c * d)) := fun {c' C w K a d v} hcc hC ha hd hv =>
    hv.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by positivity))
  have e4 := YMFlow.Lib.Misc.enorm4_nonneg
  have hV' : ∀ i (s : Fin m → S) (α : Fin m → LieIdx N) x γ (r₀ r : Fin (m + 1)),
      n3 (V i (Fin.cons (x, γ) fun r => (s r, α r))) ≤ C₁ * (1 + enorm4 (dS.pos ((Fin.cons x s : Fin (m + 1) → S) r₀))) ^ K₁ *
        Real.exp (-(c * enorm4 (dS.pos ((Fin.cons x s : Fin (m + 1) → S) r) - dS.pos ((Fin.cons x s : Fin (m + 1) → S) r₀)))) :=
    fun i s α x γ r₀ r => by
      rw [cons_pair]; exact weak (w := 0) (min_le_left _ _) hC₁ (e4 _) (e4 _) (hV i _ _ r₀ r)
  have hW' : ∀ i (s : Fin n → S) (α : Fin n → LieIdx N) x γ (r₀ r : Fin (n + 1)),
      n3 (W i (Fin.cons (x, γ) fun r => (s r, α r))) ≤ C₂ * (1 + enorm4 (dS.pos ((Fin.cons x s : Fin (n + 1) → S) r₀))) ^ K₂ *
        Real.exp (-(c * enorm4 (dS.pos ((Fin.cons x s : Fin (n + 1) → S) r) - dS.pos ((Fin.cons x s : Fin (n + 1) → S) r₀)))) :=
    fun i s α x γ r₀ r => by
      rw [cons_pair]; exact weak (w := 0) (min_le_right _ _) hC₂ (e4 _) (e4 _) (hW i _ _ r₀ r)
  obtain ⟨A₁, hA₁0, hA₁⟩ := YMFlow.Lib.Series.one_add_pow_le_exp (b := c / 4) (by positivity) K₁
  obtain ⟨A₂, hA₂0, hA₂⟩ := YMFlow.Lib.Series.one_add_pow_le_exp (b := c / 4) (by positivity) K₂
  have z : ∀ p : Dir → ℝ, Real.exp (-(c * enorm4 (p - p))) = 1 := fun p => by
    rw [sub_self, YMFlow.Lib.Misc.enorm4_zero, mul_zero, neg_zero, Real.exp_zero]
  refine ⟨c, hc, fun r₀ s₀ => ?_⟩
  refine Fin.addCases (fun r₁ => ?_) (fun r₂ => ?_) r₀
  · refine ⟨C₁ * C₂ * A₂ * (1 + enorm4 (dS.pos s₀)) ^ (K₁ + K₂), by have := e4 (dS.pos s₀); positivity, fun i s α hs r x γ => ?_⟩
    refine (n3_mul_le _ _).trans (ctr_core hc hC₁ hC₂ hA₂0 hA₂ (n3_nonneg _) ?_ ?_)
    · have := hV' i (fun r => s (Fin.castAdd n r)) (fun r => α (Fin.castAdd n r)) x γ r₁.succ 0
      simp only [Fin.cons_succ, Fin.cons_zero, hs] at this
      exact this
    · refine Fin.addCases (fun r' => Or.inl ⟨?_, ?_⟩) (fun r' => Or.inr ?_) r
      · have := hV' i (fun r => s (Fin.castAdd n r)) (fun r => α (Fin.castAdd n r)) x γ r₁.succ r'.succ
        simp only [Fin.cons_succ, hs] at this
        exact this
      · have := hW' i (fun r => s (Fin.natAdd m r)) (fun r => α (Fin.natAdd m r)) x γ 0 0
        simp only [Fin.cons_zero, z, mul_one] at this
        exact this
      · have := hW' i (fun r => s (Fin.natAdd m r)) (fun r => α (Fin.natAdd m r)) x γ 0 r'.succ
        simp only [Fin.cons_zero, Fin.cons_succ] at this
        exact this
  · refine ⟨C₂ * C₁ * A₁ * (1 + enorm4 (dS.pos s₀)) ^ (K₂ + K₁), by have := e4 (dS.pos s₀); positivity, fun i s α hs r x γ => ?_⟩
    refine (n3_mul_le _ _).trans (le_trans (le_of_eq (mul_comm _ _))
      (ctr_core hc hC₂ hC₁ hA₁0 hA₁ (n3_nonneg _) ?_ ?_))
    · have := hW' i (fun r => s (Fin.natAdd m r)) (fun r => α (Fin.natAdd m r)) x γ r₂.succ 0
      simp only [Fin.cons_succ, Fin.cons_zero, hs] at this
      exact this
    · refine Fin.addCases (fun r' => Or.inr ?_) (fun r' => Or.inl ⟨?_, ?_⟩) r
      · have := hV' i (fun r => s (Fin.castAdd n r)) (fun r => α (Fin.castAdd n r)) x γ 0 r'.succ
        simp only [Fin.cons_zero, Fin.cons_succ] at this
        exact this
      · have := hW' i (fun r => s (Fin.natAdd m r)) (fun r => α (Fin.natAdd m r)) x γ r₂.succ r'.succ
        simp only [Fin.cons_succ, hs] at this
        exact this
      · have := hV' i (fun r => s (Fin.castAdd n r)) (fun r => α (Fin.castAdd n r)) x γ 0 0
        simp only [Fin.cons_zero, z, mul_one] at this
        exact this

/-- The sum over the common label converges absolutely if a slot is left. -/
theorem VOk.ctr_sm (h : VOk X dS V) (h' : VOk X dS W) (hF : SOk dS) (hE : FinCell dS) (hmn : 0 < m + n) (i : ι)
    (s : Fin (m + n) → S) (α : Fin (m + n) → LieIdx N) : Sm fun x : S =>
      ∑ γ, V i (Fin.cons (x, γ) fun r => (s (Fin.castAdd n r), α (Fin.castAdd n r))) *
        W i (Fin.cons (x, γ) fun r => (s (Fin.natAdd m r), α (Fin.natAdd m r))) := by
  obtain ⟨c, hc, hB⟩ := h.ctr_bound h' hF hE
  obtain ⟨B, hB0, hB⟩ := hB ⟨0, hmn⟩ (s ⟨0, hmn⟩)
  refine Sm.finset_sum _ fun γ _ => Sm.of_le
    ((summable_sites hF hE (c := c / 4) (by positivity) (dS.pos (s ⟨0, hmn⟩))).mul_left
      (B * Real.exp (-(c / 2 * enorm4 (dS.pos (s ⟨0, hmn⟩) - dS.pos (s ⟨0, hmn⟩)))))) fun x => ?_
  exact hB i s α rfl ⟨0, hmn⟩ x γ

/-- **The sum over a common label of two vertices is a vertex**, if a slot is left. -/
theorem VOk.contract (h : VOk X dS V) (h' : VOk X dS W) (hF : SOk dS) (hE : FinCell dS) (hmn : 0 < m + n) :
    VOk X dS fun i => ctr (V i) (W i) where
  cv i u s α := by
    refine ctr_tr (Equiv.ofBijective _ (hF.bij u)) (M := fun s a b => tT fun t => phT X t u (dS.pos s) a b) (fun s a b => ?_)
      (h.cv i u) (h'.cv i u) s α (h.ctr_sm h' hF hE hmn i s)
    have := congrFun (congrFun (eM_mul_transpose X u (dS.pos s)) a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    exact this
  rot i x s α := by
    have pr : ∀ {k : ℕ} (β α : Fin k → LieIdx N) (a : T3), (∏ r, Ex X x (β r) (α r)) • a =
        (∏ r, tT fun _ => Ex X x (β r) (α r)) * a := fun β α a => by
      rw [← tT_prod _ fun r => contDiff_const, tT_const, smul_one_mul_T3]
    have hV := fun (s : Fin (m + 1) → S) (α : Fin (m + 1) → LieIdx N) => (h.rot i x s α).symm
    have hW := fun (s : Fin (n + 1) → S) (α : Fin (n + 1) → LieIdx N) => (h'.rot i x s α).symm
    simp only [pr] at hV hW ⊢
    refine (ctr_tr (Equiv.refl S) (M := fun _ a b => tT fun _ => Ex X x a b) (fun s a b => ?_) hV hW s α
      (h.ctr_sm h' hF hE hmn i s)).symm
    exact tT_Ex_orth X x a b
  dec := by
    obtain ⟨c, hc, hB⟩ := h.ctr_bound h' hF hE
    refine ⟨c / 2, half_pos hc, fun r₀ s₀ => ?_⟩
    obtain ⟨B, hB0, hB⟩ := hB r₀ s₀
    have hs := summable_sites hF hE (c := c / 4) (by positivity) (dS.pos s₀)
    refine ⟨(Fintype.card (LieIdx N) : ℝ) * B * ∑' x : S, Real.exp (-(c / 4 * enorm4 (dS.pos x - dS.pos s₀))),
      fun i s α hs₀ r => ?_⟩
    have h1 := h.ctr_sm h' hF hE hmn i s α
    refine (n3_tsum_le h1).trans ?_
    have h2 : ∀ x, n3 (∑ γ, V i (Fin.cons (x, γ) fun r => (s (Fin.castAdd n r), α (Fin.castAdd n r))) *
        W i (Fin.cons (x, γ) fun r => (s (Fin.natAdd m r), α (Fin.natAdd m r)))) ≤
        (Fintype.card (LieIdx N) : ℝ) * (B * Real.exp (-(c / 2 * enorm4 (dS.pos (s r) - dS.pos s₀)))) *
          Real.exp (-(c / 4 * enorm4 (dS.pos x - dS.pos s₀))) := fun x => by
      refine (n3_sum_le _ _).trans ((Finset.sum_le_sum fun γ _ => hB i s α hs₀ r x γ).trans (le_of_eq ?_))
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    refine (Summable.tsum_le_tsum h2 h1 (hs.mul_left _)).trans (le_of_eq ?_)
    rw [tsum_mul_left]; ring

end Main

end YMFlow.Lib.Ward
