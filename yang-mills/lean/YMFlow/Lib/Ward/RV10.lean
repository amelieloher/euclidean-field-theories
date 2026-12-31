module

public import YMFlow.Lib.Ward.RV9

/-!
# YMFlow.Lib.Ward.RV10

Library subject `Ward`: the trace of a vertex against a kernel of polynomial growth, the tadpole of the joint space,
and the two cancellations by the inversion.

* `KOk X dS G`: a function of two slots, covariant, invariant under `exp(x ad_X)`, of polynomial growth; `kOk_kernel`: the kernels of a pair.
* `trc G V`: the sum of `G` times `V` over the first two labels of `V`. **`VOk.trace`**: it is a vertex, if a slot is left.
* `VOk.zero_of_inv`: a vertex with one slot vanishes at a site whose inversion is a translation (with the sign `-1`).
* `vok_tadpole_joint`, `inv_tadpole_joint`, `tadpole_joint_growth`: the tadpole of the joint space for a pair of kernels of polynomial growth.
  `tadpole_joint_coarse`: it vanishes at the coarse links; `tadpole_joint_ker`: so does its composition with a kernel from the fine to
  the coarse links.
* `cellSum0_eq_zero`: the cancellation (c) of l.twovertices by the inversion; `cellSum0_jointPhiVert`: at `Φ'''`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter YMFlow YMFlow.M3 YMFlow.M3.TwoVertices
open YMFlow.Lib.Taylor (phT)
open YMFlow.Lib.SUChart (Ex)
variable {N : ℕ}

/-! ## Kernels of polynomial growth -/

section Kernel

variable {S S' T : Type} {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} {dT : SiteData T}

/-- A function of two slots, covariant under the magnetic translations, invariant under `exp(x ad_X)`, of polynomial growth. -/
structure KOk (X : Lie N) (dS : SiteData S) (G : (Fin 2 → S × LieIdx N) → T3) : Prop where
  cv : ∀ (u : Pt ℤ) (s : Fin 2 → S) (α : Fin 2 → LieIdx N), G (fun r => (dS.shift u (s r), α r)) =
    ∑ β : Fin 2 → LieIdx N, (∏ r, tT fun t => phT X t u (dS.pos (s r)) (β r) (α r)) * G fun r => (s r, β r)
  rot : ∀ (x : ℝ) (s : Fin 2 → S) (α : Fin 2 → LieIdx N),
    ∑ β : Fin 2 → LieIdx N, (∏ r, Ex X x (β r) (α r)) • G (fun r => (s r, β r)) = G fun r => (s r, α r)
  gr : ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℕ, ∀ (s : Fin 2 → S) (α : Fin 2 → LieIdx N), n3 (G fun r => (s r, α r)) ≤
    C * ((1 + enorm4 (dS.pos (s 0))) ^ K * (1 + enorm4 (dS.pos (s 1))) ^ K)

/-- **The kernels of a pair**: magnetic translations, `ad_X`, polynomial growth. -/
theorem kOk_kernel (hT : SOk dT) {j : S → T} (hj : Function.Injective j) {j' : S' → T} (hj' : Function.Injective j')
    (pj : ∀ s, dT.pos (j s) = dS.pos s) (pj' : ∀ s, dT.pos (j' s) = dS'.pos s) (sj : ∀ u s, dT.shift u (j s) = j (dS.shift u s))
    (sj' : ∀ u s, dT.shift u (j' s) = j' (dS'.shift u s)) {F : TKer N S S'} (hM : F.CommMagnetic X dS dS') (hC : F.CommColourX X)
    (hP : F.PolyGrowth dS dS') : KOk X dT (kSlots j j' (tl F.lab)) where
  cv := kSlots_cv hT hj hj' pj pj' sj sj' hM
  rot := kSlots_rot hj hj' hC
  gr := by
    obtain ⟨K, C, hC0, h⟩ := gg_of_poly hP
    refine ⟨C, hC0, K, fun s α => ?_⟩
    have e4 := YMFlow.Lib.Misc.enorm4_nonneg
    by_cases q : (∃ x, j x = s 0) ∧ ∃ y, j' y = s 1
    · obtain ⟨⟨x, hx⟩, y, hy⟩ := q
      rw [kSlots_mk hj hj' (tl F.lab) (s := x) (s' := y) hx.symm hy.symm, ← hx, ← hy, pj, pj']
      exact h _ _
    · rw [kSlots_off _ q, n3_zero]
      have := e4 (dT.pos (s 0))
      have := e4 (dT.pos (s 1))
      positivity

/-- A kernel which commutes with the inversion, as a function of two slots. -/
theorem inv_kernel (hT : SInv dT) {j : S → T} (hj : Function.Injective j) {j' : S' → T} (hj' : Function.Injective j')
    (ij : ∀ s, dT.inv (j s) = j (dS.inv s)) (ij' : ∀ s, dT.inv (j' s) = j' (dS'.inv s)) (gj : ∀ s, dT.invSign (j s) = dS.invSign s)
    (gj' : ∀ s, dT.invSign (j' s) = dS'.invSign s) {F : TKer N S S'} (hI : F.CommInversion dS dS') :
    InvOk dT (kSlots j j' (tl F.lab)) := fun s α => by
  by_cases q : (∃ x, j x = s 0) ∧ ∃ y, j' y = s 1
  · obtain ⟨⟨x, hx⟩, y, hy⟩ := q
    rw [kSlots_mk hj hj' (tl F.lab) (s := dS.inv x) (s' := dS'.inv y) (by rw [← ij, hx]) (by rw [← ij', hy]),
      kSlots_mk hj hj' (tl F.lab) (s := x) (s' := y) hx.symm hy.symm, Fin.prod_univ_two, ← hx, ← hy, gj, gj']
    have h1 : dS.invSign x * dS.invSign x = 1 := by rw [← gj]; exact hT.sq _
    have h2 : dS'.invSign y * dS'.invSign y = 1 := by rw [← gj']; exact hT.sq _
    refine T3.ext fun n => ?_
    have h := congrFun (congrFun (hI n x y) (α 0)) (α 1)
    have h' : dS.invSign x * dS'.invSign y * F n (dS.inv x) (dS'.inv y) (α 0) (α 1) = F n x y (α 0) (α 1) := h
    show F n (dS.inv x) (dS'.inv y) (α 0) (α 1) = dS.invSign x * dS'.invSign y * F n x y (α 0) (α 1)
    rw [← h']
    linear_combination (-(dS'.invSign y * dS'.invSign y) * F n (dS.inv x) (dS'.inv y) (α 0) (α 1)) * h1 -
      F n (dS.inv x) (dS'.inv y) (α 0) (α 1) * h2
  · have q' : ¬((∃ x, j x = dT.inv (s 0)) ∧ ∃ y, j' y = dT.inv (s 1)) := fun ⟨⟨x, hx⟩, y, hy⟩ => q
      ⟨⟨dS.inv x, by rw [← ij, hx, hT.inv]⟩, dS'.inv y, by rw [← ij', hy, hT.inv]⟩
    rw [kSlots_off _ q', kSlots_off _ q, smul_zero]

end Kernel

/-! ## The trace -/

section Trace

variable {ι : Type*} {S : Type} {X : Lie N} {dS : SiteData S} {m : ℕ}

/-- **The sum of `G` times `V` over the first two labels of `V`.** -/
def trc (G : (Fin 2 → S × LieIdx N) → T3) (V : (Fin (m + 2) → S × LieIdx N) → T3) (cfg : Fin m → S × LieIdx N) : T3 :=
  ∑' p : S × S, ∑ q : LieIdx N × LieIdx N, G ![(p.1, q.1), (p.2, q.2)] * V (Fin.cons (p.1, q.1) (Fin.cons (p.2, q.2) cfg))

theorem vec_pair {A B : Type} (x y : A) (a b : B) : (![(x, a), (y, b)] : Fin 2 → A × B) = fun r => (![x, y] r, ![a, b] r) := by
  funext r; fin_cases r <;> rfl

theorem cons_pair2 {A B : Type} (x y : A) (a b : B) (s : Fin m → A) (α : Fin m → B) :
    (Fin.cons (x, a) (Fin.cons (y, b) fun r => (s r, α r)) : Fin (m + 2) → A × B) =
      fun r => ((Fin.cons x (Fin.cons y s) : Fin (m + 2) → A) r, (Fin.cons a (Fin.cons b α) : Fin (m + 2) → B) r) := by
  rw [cons_pair, cons_pair]

/-- The trace in transformed slots, for orthogonal matrices. -/
theorem trc_tr (σ : S ≃ S) {M : S → LieIdx N → LieIdx N → T3} (hM : ∀ s a b, ∑ γ, M s a γ * M s b γ = if a = b then 1 else 0)
    {G : (Fin 2 → S × LieIdx N) → T3} {V : (Fin (m + 2) → S × LieIdx N) → T3}
    (hG : ∀ (s : Fin 2 → S) (α : Fin 2 → LieIdx N), G (fun r => (σ (s r), α r)) =
      ∑ β : Fin 2 → LieIdx N, (∏ r, M (s r) (β r) (α r)) * G fun r => (s r, β r))
    (hV : ∀ (s : Fin (m + 2) → S) (α : Fin (m + 2) → LieIdx N), V (fun r => (σ (s r), α r)) =
      ∑ β : Fin (m + 2) → LieIdx N, (∏ r, M (s r) (β r) (α r)) * V fun r => (s r, β r))
    (s : Fin m → S) (α : Fin m → LieIdx N) (sm : ∀ β : Fin m → LieIdx N, Sm fun p : S × S => ∑ q : LieIdx N × LieIdx N,
      G ![(p.1, q.1), (p.2, q.2)] * V (Fin.cons (p.1, q.1) (Fin.cons (p.2, q.2) fun r => (s r, β r)))) :
    trc G V (fun r => (σ (s r), α r)) = ∑ β : Fin m → LieIdx N, (∏ r, M (s r) (β r) (α r)) * trc G V fun r => (s r, β r) := by
  have e : ∀ x y : S, ∑ q : LieIdx N × LieIdx N, G ![(σ x, q.1), (σ y, q.2)] *
      V (Fin.cons (σ x, q.1) (Fin.cons (σ y, q.2) fun r => (σ (s r), α r))) = ∑ β : Fin m → LieIdx N, (∏ r, M (s r) (β r) (α r)) *
        ∑ q : LieIdx N × LieIdx N, G ![(x, q.1), (y, q.2)] * V (Fin.cons (x, q.1) (Fin.cons (y, q.2) fun r => (s r, β r))) := fun x y => by
    have g1 : ∀ q : LieIdx N × LieIdx N, G ![(σ x, q.1), (σ y, q.2)] =
        ∑ a : LieIdx N × LieIdx N, (M x a.1 q.1 * M y a.2 q.2) * G ![(x, a.1), (y, a.2)] := fun q => by
      have h := hG ![x, y] ![q.1, q.2]
      rw [sum_fin2] at h
      rw [Fintype.sum_prod_type]
      refine Eq.trans (congrArg G ?_) (h.trans ?_)
      · funext r; fin_cases r <;> rfl
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Fin.prod_univ_two, vec_pair]
        rfl
    have g2 : ∀ q : LieIdx N × LieIdx N, V (Fin.cons (σ x, q.1) (Fin.cons (σ y, q.2) fun r => (σ (s r), α r))) =
        ∑ a : LieIdx N × LieIdx N, (M x a.1 q.1 * M y a.2 q.2) *
          ∑ β : Fin m → LieIdx N, (∏ r, M (s r) (β r) (α r)) * V (Fin.cons (x, a.1) (Fin.cons (y, a.2) fun r => (s r, β r))) := fun q => by
      have h := hV (Fin.cons x (Fin.cons y s)) (Fin.cons q.1 (Fin.cons q.2 α))
      rw [sum_cons2] at h
      rw [Fintype.sum_prod_type]
      refine Eq.trans (congrArg V ?_) (h.trans ?_)
      · exact funext fun r => Fin.cases rfl (fun r => Fin.cases rfl (fun _ => rfl) r) r
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ, cons_pair2, ← mul_assoc, ← mul_assoc]
        rfl
    have ho : ∀ a b : LieIdx N × LieIdx N, ∑ q : LieIdx N × LieIdx N, (M x a.1 q.1 * M y a.2 q.2) * (M x b.1 q.1 * M y b.2 q.2) =
        if a = b then 1 else 0 := fun a b => by
      have h : ∑ q : LieIdx N × LieIdx N, (M x a.1 q.1 * M y a.2 q.2) * (M x b.1 q.1 * M y b.2 q.2) =
          (∑ γ, M x a.1 γ * M x b.1 γ) * ∑ δ, M y a.2 δ * M y b.2 δ := by
        rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => by ring
      rw [h, hM, hM]
      by_cases h1 : a.1 = b.1 <;> by_cases h2 : a.2 = b.2 <;> simp [h1, h2, Prod.ext_iff]
    simp only [g1, g2]
    rw [sum_orth (M := fun a q : LieIdx N × LieIdx N => M x a.1 q.1 * M y a.2 q.2) ho]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun a _ => by ring
  unfold trc
  rw [← (Equiv.prodCongr σ σ).tsum_eq]
  refine (tsum_congr fun p : S × S => e p.1 p.2).trans ?_
  rw [Summable.tsum_finsetSum fun β _ => ((sm β).mul_left _).summable]
  exact Finset.sum_congr rfl fun β _ => (sm β).summable.tsum_mul_left _

/-- **The trace under the inversion.** -/
theorem InvOk.trace {G : (Fin 2 → S × LieIdx N) → T3} {V : (Fin (m + 2) → S × LieIdx N) → T3} (hG : InvOk dS G) (h : InvOk dS V)
    (hS : SInv dS) : InvOk dS (trc G V) := fun s α => by
  unfold trc
  rw [← (Equiv.prodCongr hS.bij.toPerm hS.bij.toPerm).tsum_eq, ← tsum_const_smul'']
  refine tsum_congr fun ⟨x, y⟩ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
  show G ![(dS.inv x, a), (dS.inv y, b)] * V (Fin.cons (dS.inv x, a) (Fin.cons (dS.inv y, b) fun r => (dS.inv (s r), α r))) =
    _ • (G ![(x, a), (y, b)] * V (Fin.cons (x, a) (Fin.cons (y, b) fun r => (s r, α r))))
  have g1 : G ![(dS.inv x, a), (dS.inv y, b)] = (dS.invSign x * dS.invSign y) • G ![(x, a), (y, b)] := by
    have := hG ![x, y] ![a, b]
    rw [Fin.prod_univ_two, ← vec_pair] at this
    refine Eq.trans (congrArg G ?_) this
    funext r; fin_cases r <;> rfl
  have g2 : V (Fin.cons (dS.inv x, a) (Fin.cons (dS.inv y, b) fun r => (dS.inv (s r), α r))) =
      (dS.invSign x * (dS.invSign y * ∏ r, dS.invSign (s r))) • V (Fin.cons (x, a) (Fin.cons (y, b) fun r => (s r, α r))) := by
    have := h (Fin.cons x (Fin.cons y s)) (Fin.cons a (Fin.cons b α))
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← cons_pair2] at this
    refine Eq.trans (congrArg V ?_) this
    exact funext fun r => Fin.cases rfl (fun r => Fin.cases rfl (fun _ => rfl) r) r
  rw [g1, g2, smul_mul_smul_T3]
  congr 1
  linear_combination (∏ r, dS.invSign (s r)) * (dS.invSign y * dS.invSign y) * hS.sq x + (∏ r, dS.invSign (s r)) * hS.sq y

/-- The bound of one term of the trace. -/
theorem trc_core {c M A C : ℝ} {K : ℕ} (hc : 0 < c) (hM : 0 ≤ M) (hA0 : 0 ≤ A) (hC : 0 ≤ C)
    (hA : ∀ d : ℝ, 0 ≤ d → (1 + d) ^ K ≤ A * Real.exp (c / 6 * d)) {v g : ℝ} (hv : 0 ≤ v) {p₀ x y q : Dir → ℝ}
    (hx : v ≤ M * Real.exp (-(c * enorm4 (x - p₀)))) (hy : v ≤ M * Real.exp (-(c * enorm4 (y - p₀))))
    (hq : v ≤ M * Real.exp (-(c * enorm4 (q - p₀)))) (hg : g ≤ C * ((1 + enorm4 x) ^ K * (1 + enorm4 y) ^ K)) :
    g * v ≤ C * M * (A * (1 + enorm4 p₀) ^ K) ^ 2 * Real.exp (-(c / 3 * enorm4 (q - p₀))) *
      (Real.exp (-(c / 6 * enorm4 (x - p₀))) * Real.exp (-(c / 6 * enorm4 (y - p₀)))) := by
  have e4 := YMFlow.Lib.Misc.enorm4_nonneg
  have hp := e4 p₀
  have hX : ∀ z : Dir → ℝ, (1 + enorm4 z) ^ K ≤ A * (1 + enorm4 p₀) ^ K * Real.exp (c / 6 * enorm4 (z - p₀)) := fun z => by
    have h3 := YMFlow.Lib.Taylor.enorm4_add_le (z - p₀) p₀
    rw [sub_add_cancel] at h3
    have hz := e4 z
    have hd := e4 (z - p₀)
    calc (1 + enorm4 z) ^ K ≤ ((1 + enorm4 p₀) * (1 + enorm4 (z - p₀))) ^ K := pow_le_pow_left₀ (by positivity) (by nlinarith) _
      _ = (1 + enorm4 p₀) ^ K * (1 + enorm4 (z - p₀)) ^ K := mul_pow _ _ _
      _ ≤ (1 + enorm4 p₀) ^ K * (A * Real.exp (c / 6 * enorm4 (z - p₀))) := mul_le_mul_of_nonneg_left (hA _ hd) (by positivity)
      _ = _ := by ring
  have hV : v ≤ M * Real.exp (-(c / 3 * (enorm4 (x - p₀) + enorm4 (y - p₀) + enorm4 (q - p₀)))) := by
    rcases le_total (enorm4 (x - p₀)) (enorm4 (y - p₀)) with h1 | h1
    · rcases le_total (enorm4 (y - p₀)) (enorm4 (q - p₀)) with h2 | h2
      · exact hq.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hM)
      · exact hy.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hM)
    · rcases le_total (enorm4 (x - p₀)) (enorm4 (q - p₀)) with h2 | h2
      · exact hq.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hM)
      · exact hx.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hM)
  have hx0 := e4 x
  have hy0 := e4 y
  calc g * v ≤ C * ((A * (1 + enorm4 p₀) ^ K * Real.exp (c / 6 * enorm4 (x - p₀))) * (A * (1 + enorm4 p₀) ^ K * Real.exp (c / 6 * enorm4 (y - p₀)))) *
        (M * Real.exp (-(c / 3 * (enorm4 (x - p₀) + enorm4 (y - p₀) + enorm4 (q - p₀))))) :=
        mul_le_mul (hg.trans (mul_le_mul_of_nonneg_left (mul_le_mul (hX x) (hX y) (by positivity) (by positivity)) hC)) hV hv (by positivity)
    _ = C * M * (A * (1 + enorm4 p₀) ^ K) ^ 2 * Real.exp (c / 6 * enorm4 (x - p₀) + c / 6 * enorm4 (y - p₀) +
          -(c / 3 * (enorm4 (x - p₀) + enorm4 (y - p₀) + enorm4 (q - p₀)))) := by rw [Real.exp_add, Real.exp_add]; ring
    _ = C * M * (A * (1 + enorm4 p₀) ^ K) ^ 2 * Real.exp (-(c / 3 * enorm4 (q - p₀)) +
          (-(c / 6 * enorm4 (x - p₀)) + -(c / 6 * enorm4 (y - p₀)))) := by congr 2; ring
    _ = _ := by rw [Real.exp_add, Real.exp_add]; ring

variable {V : ι → (Fin (m + 2) → S × LieIdx N) → T3} {G : (Fin 2 → S × LieIdx N) → T3}

/-- The terms of the trace. -/
theorem VOk.trc_bound (h : VOk X dS V) (hG : KOk X dS G) (hF : SOk dS) (hE : FinCell dS) : ∃ c : ℝ, 0 < c ∧
    ∀ (r₀ : Fin m) (s₀ : S), ∃ B : ℝ, 0 ≤ B ∧ ∀ i (s : Fin m → S) (α : Fin m → LieIdx N), s r₀ = s₀ → ∀ r x y a b,
      n3 (G ![(x, a), (y, b)] * V i (Fin.cons (x, a) (Fin.cons (y, b) fun r => (s r, α r)))) ≤
        B * Real.exp (-(c / 3 * enorm4 (dS.pos (s r) - dS.pos s₀))) *
          (Real.exp (-(c / 6 * enorm4 (dS.pos x - dS.pos s₀))) * Real.exp (-(c / 6 * enorm4 (dS.pos y - dS.pos s₀)))) := by
  obtain ⟨c, hc, C, hC, K, hV⟩ := h.dec_unif hF hE
  obtain ⟨C', hC', K', hG⟩ := hG.gr
  obtain ⟨A, hA0, hA⟩ := YMFlow.Lib.Series.one_add_pow_le_exp (b := c / 6) (by positivity) K'
  have e4 := YMFlow.Lib.Misc.enorm4_nonneg
  refine ⟨c, hc, fun r₀ s₀ => ⟨C' * (C * (1 + enorm4 (dS.pos s₀)) ^ K) * (A * (1 + enorm4 (dS.pos s₀)) ^ K') ^ 2,
    by have := e4 (dS.pos s₀); positivity, fun i s α hs r x y a b => ?_⟩⟩
  have hv : ∀ r', n3 (V i (Fin.cons (x, a) (Fin.cons (y, b) fun r => (s r, α r)))) ≤ C * (1 + enorm4 (dS.pos s₀)) ^ K *
      Real.exp (-(c * enorm4 (dS.pos ((Fin.cons x (Fin.cons y s) : Fin (m + 2) → S) r') - dS.pos s₀))) := fun r' => by
    rw [cons_pair2]
    have := hV i (Fin.cons x (Fin.cons y s)) (Fin.cons a (Fin.cons b α)) r₀.succ.succ r'
    simp only [Fin.cons_succ, hs] at this
    exact this
  refine (n3_mul_le _ _).trans (trc_core hc (by have := e4 (dS.pos s₀); positivity) hA0 hC' hA (n3_nonneg _) (hv 0) (hv 1) (hv r.succ.succ) ?_)
  rw [vec_pair]
  exact hG ![x, y] ![a, b]

/-- The trace converges absolutely if a slot is left. -/
theorem VOk.trc_sm (h : VOk X dS V) (hG : KOk X dS G) (hF : SOk dS) (hE : FinCell dS) (hm : 0 < m) (i : ι) (cfg : Fin m → S × LieIdx N) :
    Sm fun z : (S × S) × LieIdx N × LieIdx N => G ![(z.1.1, z.2.1), (z.1.2, z.2.2)] *
      V i (Fin.cons (z.1.1, z.2.1) (Fin.cons (z.1.2, z.2.2) cfg)) := by
  obtain ⟨c, hc, hB⟩ := h.trc_bound hG hF hE
  obtain ⟨B, hB0, hB⟩ := hB ⟨0, hm⟩ (cfg ⟨0, hm⟩).1
  have hs := summable_sites hF hE (c := c / 6) (by positivity) (dS.pos (cfg ⟨0, hm⟩).1)
  have hs2 := hs.mul_of_nonneg hs (fun _ => (Real.exp_pos _).le) fun _ => (Real.exp_pos _).le
  have hs3 := hs2.mul_of_nonneg (Summable.of_finite (f := fun _ : LieIdx N × LieIdx N => (1 : ℝ)))
    (fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) fun _ => zero_le_one
  refine Sm.of_le (hs3.mul_left (B * Real.exp (-(c / 3 * enorm4 (dS.pos (cfg ⟨0, hm⟩).1 - dS.pos (cfg ⟨0, hm⟩).1))))) fun z => ?_
  rw [mul_one]
  exact hB i (fun r => (cfg r).1) (fun r => (cfg r).2) rfl ⟨0, hm⟩ z.1.1 z.1.2 z.2.1 z.2.2

/-- The sum over the colours. -/
theorem Sm.colours {A I : Type} [Fintype I] {f : A × I → T3} (h : Sm f) : (Sm fun a => ∑ q, f (a, q)) ∧ ∑' a, ∑ q, f (a, q) = ∑' z, f z := by
  refine ⟨Sm.finset_sum _ fun q _ => h.snd q, ?_⟩
  rw [h.tsum_prod]
  exact tsum_congr fun a => (tsum_fintype _).symm

/-- **The trace of a vertex against a kernel of polynomial growth is a vertex**, if a slot is left. -/
theorem VOk.trace (h : VOk X dS V) (hG : KOk X dS G) (hF : SOk dS) (hE : FinCell dS) (hm : 0 < m) : VOk X dS fun i => trc G (V i) where
  cv i u s α := by
    refine trc_tr (Equiv.ofBijective _ (hF.bij u)) (M := fun s a b => tT fun t => phT X t u (dS.pos s) a b) (fun s a b => ?_)
      (hG.cv u) (h.cv i u) s α fun β => (h.trc_sm hG hF hE hm i fun r => (s r, β r)).colours.1
    have := congrFun (congrFun (eM_mul_transpose X u (dS.pos s)) a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    exact this
  rot i x s α := by
    have pr : ∀ {k : ℕ} (β α : Fin k → LieIdx N) (a : T3), (∏ r, Ex X x (β r) (α r)) • a =
        (∏ r, tT fun _ => Ex X x (β r) (α r)) * a := fun β α a => by
      rw [← tT_prod _ fun r => contDiff_const, tT_const, smul_one_mul_T3]
    have hV := fun (s : Fin (m + 2) → S) (α : Fin (m + 2) → LieIdx N) => (h.rot i x s α).symm
    have hG' := fun (s : Fin 2 → S) (α : Fin 2 → LieIdx N) => (hG.rot x s α).symm
    simp only [pr] at hV hG' ⊢
    refine (trc_tr (Equiv.refl S) (M := fun _ a b => tT fun _ => Ex X x a b) (fun s a b => ?_) hG' hV s α
      fun β => (h.trc_sm hG hF hE hm i fun r => (s r, β r)).colours.1).symm
    exact tT_Ex_orth X x a b
  dec := by
    obtain ⟨c, hc, hB⟩ := h.trc_bound hG hF hE
    refine ⟨c / 3, by positivity, fun r₀ s₀ => ?_⟩
    obtain ⟨B, hB0, hB⟩ := hB r₀ s₀
    have hs := summable_sites hF hE (c := c / 6) (by positivity) (dS.pos s₀)
    have hs2 := hs.mul_of_nonneg hs (fun _ => (Real.exp_pos _).le) fun _ => (Real.exp_pos _).le
    refine ⟨(Fintype.card (LieIdx N × LieIdx N) : ℝ) * B * ∑' p : S × S, Real.exp (-(c / 6 * enorm4 (dS.pos p.1 - dS.pos s₀))) *
      Real.exp (-(c / 6 * enorm4 (dS.pos p.2 - dS.pos s₀))), fun i s α hs₀ r => ?_⟩
    have h1 := (h.trc_sm hG hF hE hm i fun r => (s r, α r)).colours.1
    refine (n3_tsum_le h1).trans ?_
    refine (Summable.tsum_le_tsum (fun p : S × S => ?_) h1 (hs2.mul_left ((Fintype.card (LieIdx N × LieIdx N) : ℝ) *
      (B * Real.exp (-(c / 3 * enorm4 (dS.pos (s r) - dS.pos s₀))))))).trans (le_of_eq ?_)
    · refine (n3_sum_le _ _).trans ((Finset.sum_le_sum fun q _ => hB i s α hs₀ r p.1 p.2 q.1 q.2).trans (le_of_eq ?_))
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    · rw [tsum_mul_left]; ring

/-- The trace as a sum over the labels of the kernel. -/
theorem trc_kSlots {S₁ S₂ : Type} {j : S₁ → S} (hj : Function.Injective j) {j' : S₂ → S} (hj' : Function.Injective j')
    (D : S₁ × LieIdx N → S₂ × LieIdx N → T3) (U : (Fin (m + 2) → S × LieIdx N) → T3) (cfg : Fin m → S × LieIdx N)
    (sm : Sm fun z : (S × S) × LieIdx N × LieIdx N => kSlots j j' D ![(z.1.1, z.2.1), (z.1.2, z.2.2)] *
      U (Fin.cons (z.1.1, z.2.1) (Fin.cons (z.1.2, z.2.2) cfg))) :
    (Sm fun p : (S₁ × LieIdx N) × (S₂ × LieIdx N) => D p.1 p.2 * U (Fin.cons (j p.1.1, p.1.2) (Fin.cons (j' p.2.1, p.2.2) cfg))) ∧
      trc (kSlots j j' D) U cfg = ∑' p : (S₁ × LieIdx N) × (S₂ × LieIdx N),
        D p.1 p.2 * U (Fin.cons (j p.1.1, p.1.2) (Fin.cons (j' p.2.1, p.2.2) cfg)) := by
  let e : (S₁ × LieIdx N) × (S₂ × LieIdx N) → (S × S) × LieIdx N × LieIdx N := fun p => ((j p.1.1, j' p.2.1), p.1.2, p.2.2)
  have he : Function.Injective e := by
    rintro ⟨⟨x, a⟩, y, b⟩ ⟨⟨x', a'⟩, y', b'⟩ h
    simp only [e, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    rw [hj h1, hj' h2, h3, h4]
  have e1 : ∀ p, kSlots j j' D ![((e p).1.1, (e p).2.1), ((e p).1.2, (e p).2.2)] = D p.1 p.2 := fun p =>
    kSlots_mk hj hj' D (cfg := ![((e p).1.1, (e p).2.1), ((e p).1.2, (e p).2.2)]) (s := p.1.1) (s' := p.2.1) rfl rfl
  have h2 := sm.comp_inj he
  have e2 := he.tsum_eq (f := fun z : (S × S) × LieIdx N × LieIdx N => kSlots j j' D ![(z.1.1, z.2.1), (z.1.2, z.2.2)] *
      U (Fin.cons (z.1.1, z.2.1) (Fin.cons (z.1.2, z.2.2) cfg))) fun z hz => by
    by_contra q
    refine hz ?_
    show kSlots j j' D ![(z.1.1, z.2.1), (z.1.2, z.2.2)] * _ = 0
    rw [kSlots_off _ fun ⟨⟨x, hx⟩, y, hy⟩ => q ⟨((x, z.2.1), (y, z.2.2)), Prod.ext (Prod.ext hx hy) rfl⟩, zero_mul]
  simp only [e1] at h2 e2
  exact ⟨h2, sm.colours.2.trans e2.symm⟩

end Trace

/-! ## Vertices with one slot -/

section One

variable {ι : Type*} {S T : Type} {X : Lie N} {dS : SiteData S} {dT : SiteData T} {m : ℕ}

theorem VOk.smul {V : ι → (Fin m → S × LieIdx N) → T3} (h : VOk X dS V) (a : ℝ) : VOk X dS fun i cfg => a • V i cfg where
  cv i u s α := by
    simp only [h.cv i u s α, Finset.smul_sum]
    exact Finset.sum_congr rfl fun β _ => T3.ext3 (by simp; ring) (by simp; ring) (by simp; ring)
  rot i x s α := by
    simp only [← h.rot i x s α, Finset.smul_sum]
    exact Finset.sum_congr rfl fun β _ => smul_comm _ _ _
  dec := by
    obtain ⟨c, hc, hd⟩ := h.dec
    refine ⟨c, hc, fun r₀ s₀ => ?_⟩
    obtain ⟨C, hC⟩ := hd r₀ s₀
    refine ⟨|a| * C, fun i s α hs r => ?_⟩
    rw [n3_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC i s α hs r) (abs_nonneg a)

/-- The restriction to a part of the sites. -/
theorem VOk.restr {V : ι → (Fin m → T × LieIdx N) → T3} (h : VOk X dT V) {j : S → T} (pj : ∀ s, dT.pos (j s) = dS.pos s)
    (sj : ∀ u s, dT.shift u (j s) = j (dS.shift u s)) : VOk X dS fun i cfg => V i fun r => (j (cfg r).1, (cfg r).2) where
  cv i u s α := by
    have := h.cv i u (fun r => j (s r)) α
    simpa only [sj, pj] using this
  rot i x s α := h.rot i x (fun r => j (s r)) α
  dec := by
    obtain ⟨c, hc, hd⟩ := h.dec
    refine ⟨c, hc, fun r₀ s₀ => ?_⟩
    obtain ⟨C, hC⟩ := hd r₀ (j s₀)
    refine ⟨C, fun i s α hs r => ?_⟩
    have := hC i (fun r => j (s r)) α (congrArg j hs) r
    simpa only [pj] using this

/-- **A vertex with one slot vanishes at a site whose inversion is a translation**, with the sign `-1`: it is invariant under the
translation, as it commutes with `ad_X`, and odd under the inversion. -/
theorem VOk.zero_of_inv {V : ι → (Fin 1 → S × LieIdx N) → T3} (h : VOk X dS V) {i : ι} (hi : InvOk dS (V i)) {s : S} {u : Pt ℤ}
    (hs : dS.inv s = dS.shift u s) (hσ : dS.invSign s = -1) (α : LieIdx N) : V i (fun _ => (s, α)) = 0 := by
  have h1 : V i (fun _ => (dS.shift u s, α)) = V i fun _ => (s, α) := by
    have h2 : V i (fun _ => (dS.shift u s, α)) = _ := h.cv i u (fun _ => s) fun _ => α
    rw [h2]
    have sM : ∀ β : Fin 1 → LieIdx N, ContDiff ℝ 2 fun t => ∏ r : Fin 1, phT X t u (dS.pos s) (β r) α := fun β =>
      contDiff_prod fun r _ => contDiff_phT X u _ _ _
    have e : ∀ β : Fin 1 → LieIdx N, (∏ r : Fin 1, tT fun t => phT X t u (dS.pos s) (β r) α) * V i (fun r => (s, β r)) =
        tT fun t => (∏ r : Fin 1, phT X t u (dS.pos s) (β r) α) * polT (V i fun r => (s, β r)) t := fun β => by
      rw [tT_mul (sM β).contDiffAt (contDiff_polT _).contDiffAt, tT_polT, tT_prod _ fun r => contDiff_phT X u _ _ _]
    rw [Finset.sum_congr rfl fun β _ => e β, ← tT_sum _ _ fun β => ((sM β).mul (contDiff_polT _)).contDiffAt]
    refine Eq.trans (congrArg tT (funext fun t => ?_)) (tT_polT (V i fun _ => (s, α)))
    have h3 : ∑ β : Fin 1 → LieIdx N, (∏ r : Fin 1, Ex X (t * ((u 0 : ℝ) * dS.pos s 1)) (β r) α) • V i (fun r => (s, β r)) =
        V i fun _ => (s, α) := h.rot i _ (fun _ => s) fun _ => α
    exact (polT_sum _ _ _ t).symm.trans (congrArg (fun a => polT a t) h3)
  have h2 : V i (fun _ => (dS.inv s, α)) = (∏ _r : Fin 1, dS.invSign s) • V i fun _ => (s, α) := hi (fun _ => s) fun _ => α
  rw [hs, h1, Fin.prod_univ_one, hσ] at h2
  refine T3.ext fun n => ?_
  have h3 : V i (fun _ => (s, α)) n = -1 * V i (fun _ => (s, α)) n := congrArg (fun a : T3 => a n) h2
  show V i (fun _ => (s, α)) n = 0
  linarith

/-- The growth of a vertex in the position of one of its slots. -/
theorem VOk.growth {V : ι → (Fin m → S × LieIdx N) → T3} (h : VOk X dS V) (hF : SOk dS) (hE : FinCell dS) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℕ, ∀ i (cfg : Fin m → S × LieIdx N) (r : Fin m), n3 (V i cfg) ≤ C * (1 + enorm4 (dS.pos (cfg r).1)) ^ K := by
  obtain ⟨c, _, C, hC, K, hV⟩ := h.dec_unif hF hE
  refine ⟨C, hC, K, fun i cfg r => ?_⟩
  have := hV i (fun r => (cfg r).1) (fun r => (cfg r).2) r r
  rwa [sub_self, YMFlow.Lib.Misc.enorm4_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] at this

end One

/-! ## The tadpole of the joint space -/

/-- The inversion of a coarse link is a translate of the link. -/
theorem inv_coarse (b : ℕ) (f : Link ℤ) :
    (jointLinkSites b).inv (.inr f) = (jointLinkSites b).shift (-(2 : ℤ) • f.1 - unit f.2) (.inr f) := by
  refine congrArg (fun y => Sum.inr (y, f.2)) (show -f.1 - unit f.2 = f.1 + (-(2 : ℤ) • f.1 - unit f.2) from ?_)
  module

section Tadpole

variable {ε : ℝ} (K : Construction N ε) (X : Lie N) {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀) (W1 : LocalAction N c₁ Cj₁)
  (H : HaarChart N)

/-- `Φ'''_{ikj}` as a function of the slots `j, k, i`. -/
def phiT (cfg : Fin 3 → JSlot N) : T3 :=
  extS (T := JSite) Sum.inl (fun c : Fin 3 → JLab N => T3.mk (jointPhiVert K W0 X c)) fun r => cfg (Equiv.swap 0 2 r)

/-- `𝒟_i` as a function of the slots gauge parameter, value, derivative. -/
def dkerT (cfg : Fin 3 → JSlot N) : T3 := T3.mk (jointDVert K.b X (l := 1) fun r => cfg (Equiv.swap 0 1 r))

theorem phiT_cons (i p q : JLab N) : phiT K X W0 (Fin.cons (.inl p.1, p.2) (Fin.cons (.inl q.1, q.2) fun _ => (.inl i.1, i.2))) =
    T3.mk (jointPhiVert K W0 X ![i, q, p]) := by
  unfold phiT
  have e : (fun r : Fin 3 => (Fin.cons (.inl p.1, p.2) (Fin.cons (.inl q.1, q.2) fun _ => (.inl i.1, i.2)) : Fin 3 → JSlot N)
      (Equiv.swap 0 2 r)) = fun r => (Sum.inl ((![i, q, p] : Fin 3 → JLab N) r).1, ((![i, q, p] : Fin 3 → JLab N) r).2) := by
    funext r; fin_cases r <;> rfl
  rw [e, extS_apply Sum.inl_injective]

theorem dkerT_cons (i q : JLab N) (φ : GLab N) : dkerT K X (Fin.cons (.inr φ.1, φ.2) (Fin.cons (.inl q.1, q.2) fun _ => (.inl i.1, i.2))) =
    T3.mk fun n => jointDker K.b X ![i] n q.1 φ.1 q.2 φ.2 := by
  unfold dkerT
  have e : (fun r : Fin 3 => (Fin.cons (.inr φ.1, φ.2) (Fin.cons (.inl q.1, q.2) fun _ => (.inl i.1, i.2)) : Fin 3 → JSlot N)
      (Equiv.swap 0 1 r)) = Fin.cons (.inl q.1, q.2) (Fin.cons (.inr φ.1, φ.2) fun r => (.inl ((![i] : Fin 1 → JLab N) r).1, (![i] r).2)) := by
    funext r; fin_cases r <;> rfl
  rw [e]
  exact T3.ext fun n => jointDVert_cons X q.1 φ.1 q.2 φ.2 ![i] n

theorem vok_phiT : VOk X (jointSiteSites K.b) fun (_ : Unit) => phiT K X W0 :=
  ((vok_jointPhiVert K X W0 2).ext (sok_jointSite (YMFlow.Lib.Misc.K_b_pos K)) Sum.inl_injective (fun _ => rfl) fun _ _ => rfl).perm
    (Equiv.swap 0 2)

theorem vok_dkerT : VOk X (jointSiteSites K.b) fun (_ : Unit) => dkerT (N := N) K X :=
  (vok_jointDVert (YMFlow.Lib.Misc.K_b_pos K) X 1).perm (Equiv.swap 0 1)

theorem inv_phiT : InvOk (jointSiteSites K.b) (phiT K X W0) :=
  ((inv_jointPhiVert K X W0 2).ext (sInv_jointSite K.b) Sum.inl_injective (fun _ => rfl) fun _ => rfl).perm (Equiv.swap 0 2)

theorem inv_dkerT : InvOk (jointSiteSites K.b) (dkerT (N := N) K X) :=
  (inv_jointDVert (YMFlow.Lib.Misc.K_b_pos K) X 1).perm (Equiv.swap 0 1)

variable {G : TKer N JLink JLink} {Nk : TKer N (Pt ℤ) JLink}

theorem kOk_G (hG : G.CommMagnetic X (jointLinkSites K.b) (jointLinkSites K.b)) (hGc : G.CommColourX X)
    (hGp : G.PolyGrowth (jointLinkSites K.b) (jointLinkSites K.b)) :
    KOk X (jointSiteSites K.b) (kSlots (T := JSite) Sum.inl Sum.inl (tl G.lab)) :=
  kOk_kernel (sok_jointSite (YMFlow.Lib.Misc.K_b_pos K)) Sum.inl_injective Sum.inl_injective (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) hG hGc hGp

theorem kOk_N (hN : Nk.CommMagnetic X (finePtSites K.b) (jointLinkSites K.b)) (hNc : Nk.CommColourX X)
    (hNp : Nk.PolyGrowth (finePtSites K.b) (jointLinkSites K.b)) :
    KOk X (jointSiteSites K.b) (kSlots (T := JSite) Sum.inr Sum.inl (tl Nk.lab)) :=
  kOk_kernel (sok_jointSite (YMFlow.Lib.Misc.K_b_pos K)) Sum.inr_injective Sum.inl_injective (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) hN hNc hNp

/-- The three terms of the tadpole as functions of one slot. -/
def tadT (G : TKer N JLink JLink) (Nk : TKer N (Pt ℤ) JLink) (cfg : Fin 1 → JLab N) : T3 :=
  T3.mk (jointWVert K W1 H X cfg) +
    ((1 / 2 : ℝ) • trc (kSlots (T := JSite) Sum.inl Sum.inl (tl G.lab)) (phiT K X W0) (fun r => (.inl (cfg r).1, (cfg r).2)) +
      (-1 : ℝ) • trc (kSlots (T := JSite) Sum.inr Sum.inl (tl Nk.lab)) (dkerT K X) fun r => (.inl (cfg r).1, (cfg r).2))

variable (hG : G.CommMagnetic X (jointLinkSites K.b) (jointLinkSites K.b)) (hGc : G.CommColourX X)
  (hGp : G.PolyGrowth (jointLinkSites K.b) (jointLinkSites K.b)) (hN : Nk.CommMagnetic X (finePtSites K.b) (jointLinkSites K.b))
  (hNc : Nk.CommColourX X) (hNp : Nk.PolyGrowth (finePtSites K.b) (jointLinkSites K.b))

include hG hGc hGp hN hNc hNp

/-- The tadpole of the joint space is the sum of the three terms; its two traces converge absolutely. -/
theorem tadpole_joint_eq (i : JLab N) :
    T3.mk (fun n => (jointSpace K W0 X W1 H).tadpole G.lab Nk.lab i n) = tadT K X W0 W1 H G Nk fun _ => i := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  obtain ⟨s1, t1⟩ := trc_kSlots (m := 1) Sum.inl_injective Sum.inl_injective (tl G.lab) (phiT K X W0) (fun _ => (.inl i.1, i.2))
    ((vok_phiT K X W0).trc_sm (kOk_G K X hG hGc hGp) (sok_jointSite hb) (finCell_jointSite hb) one_pos () _)
  obtain ⟨s2, t2⟩ := trc_kSlots (m := 1) Sum.inr_injective Sum.inl_injective (tl Nk.lab) (dkerT K X) (fun _ => (.inl i.1, i.2))
    ((vok_dkerT K X).trc_sm (kOk_N K X hN hNc hNp) (sok_jointSite hb) (finCell_jointSite hb) one_pos () _)
  simp only [phiT_cons] at s1 t1
  simp only [dkerT_cons] at s2 t2
  refine T3.ext fun n => ?_
  have a1 : ∑' p : JLab N × JLab N, coefProd ![fun m => G.lab m p.1 p.2, (jointSpace K W0 X W1 H).phiV 3 ![i, p.2, p.1]] n = _ :=
    tsum_of_sm (n := n) s1 fun p => T3.coefProd_two _ _ n
  have a2 : ∑' p : GLab N × JLab N, coefProd ![fun m => Nk.lab m p.1 p.2, (jointSpace K W0 X W1 H).dV 1 ![i] p.2 p.1] n = _ :=
    tsum_of_sm (n := n) s2 fun p => T3.coefProd_two _ _ n
  have e1 : (fun _ : Fin 1 => i) = ![i] := by funext r; fin_cases r; rfl
  show jointWVert K W1 H X ![i] n + 1 / 2 * _ - _ = _
  unfold tadT
  rw [a1, a2, ← t1, ← t2, ← e1]
  simp only [T3.add_apply, T3.smul_apply, T3.mk_apply]
  ring

/-- **The tadpole of the joint space** for kernels of polynomial growth which commute with the magnetic translations of the coarse lattice
and with `ad_X`: covariant, invariant under `exp(x ad_X)`. -/
theorem vok_tadpole_joint : VOk X (jointLinkSites K.b)
    fun (_ : Unit) (cfg : Fin 1 → JLab N) => T3.mk fun n => (jointSpace K W0 X W1 H).tadpole G.lab Nk.lab (cfg 0) n := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have e : (fun (_ : Unit) (cfg : Fin 1 → JLab N) => T3.mk fun n => (jointSpace K W0 X W1 H).tadpole G.lab Nk.lab (cfg 0) n) =
      fun _ => tadT K X W0 W1 H G Nk := funext fun _ => funext fun cfg => by
    rw [tadpole_joint_eq K X W0 W1 H hG hGc hGp hN hNc hNp]
    exact congrArg _ (funext fun r => by rw [Subsingleton.elim r 0])
  rw [e]
  exact (vok_jointWVert X H K W1 0).add ((((vok_phiT K X W0).trace (kOk_G K X hG hGc hGp) (sok_jointSite hb) (finCell_jointSite hb)
    one_pos).restr (dS := jointLinkSites K.b) (j := Sum.inl)
    (fun _ => rfl) fun _ _ => rfl).smul (1 / 2) |>.add ((((vok_dkerT K X).trace (kOk_N K X hN hNc hNp) (sok_jointSite hb)
      (finCell_jointSite hb) one_pos).restr (dS := jointLinkSites K.b) (j := Sum.inl) (fun _ => rfl) fun _ _ => rfl).smul (-1)))

/-- **The tadpole of the joint space is odd under the inversion**, for kernels which commute with the inversion. -/
theorem inv_tadpole_joint (hGi : G.CommInversion (jointLinkSites K.b) (jointLinkSites K.b))
    (hNi : Nk.CommInversion (finePtSites K.b) (jointLinkSites K.b)) : InvOk (jointLinkSites K.b)
      fun cfg : Fin 1 → JLab N => T3.mk fun n => (jointSpace K W0 X W1 H).tadpole G.lab Nk.lab (cfg 0) n := by
  have e : (fun cfg : Fin 1 → JLab N => T3.mk fun n => (jointSpace K W0 X W1 H).tadpole G.lab Nk.lab (cfg 0) n) =
      tadT K X W0 W1 H G Nk := funext fun cfg => by
    rw [tadpole_joint_eq K X W0 W1 H hG hGc hGp hN hNc hNp]
    exact congrArg _ (funext fun r => by rw [Subsingleton.elim r 0])
  have iG := inv_kernel (sInv_jointSite K.b) (j := Sum.inl) (j' := Sum.inl) Sum.inl_injective Sum.inl_injective (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) hGi
  have iN := inv_kernel (sInv_jointSite K.b) (j := Sum.inr) (j' := Sum.inl) Sum.inr_injective Sum.inl_injective (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) hNi
  rw [e]
  exact (inv_jointWVert H X K W1 0).add ((((iG.trace (inv_phiT K X W0) (sInv_jointSite K.b)).restr (dS := jointLinkSites K.b) (j := Sum.inl)
    (fun _ => rfl) fun _ => rfl).smul (1 / 2)).add
    (((iN.trace (inv_dkerT K X) (sInv_jointSite K.b)).restr (dS := jointLinkSites K.b) (j := Sum.inl) (fun _ => rfl) fun _ => rfl).smul (-1)))

/-- **The tadpole of the joint space grows at most polynomially.** -/
theorem tadpole_joint_growth : ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ (i : JLab N) (n : Fin 3),
    |(jointSpace K W0 X W1 H).tadpole G.lab Nk.lab i n| ≤ C * (1 + enorm4 ((jointLinkSites K.b).pos i.1)) ^ k := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  obtain ⟨C, hC, k, h⟩ := (vok_tadpole_joint K X W0 W1 H hG hGc hGp hN hNc hNp).growth (sok_jointLink hb) (finCell_jointLink hb)
  exact ⟨C, hC, k, fun i n => (abs_le_n3 _ n).trans (h () (fun _ => i) 0)⟩

/-- **The tadpole of the joint space vanishes at the coarse links.** -/
theorem tadpole_joint_coarse (hGi : G.CommInversion (jointLinkSites K.b) (jointLinkSites K.b))
    (hNi : Nk.CommInversion (finePtSites K.b) (jointLinkSites K.b)) (f : Link ℤ) (α : LieIdx N) (n : Fin 3) :
    (jointSpace K W0 X W1 H).tadpole G.lab Nk.lab (.inr f, α) n = 0 :=
  congrArg (fun a : T3 => a n) ((vok_tadpole_joint K X W0 W1 H hG hGc hGp hN hNc hNp).zero_of_inv (i := ())
    (inv_tadpole_joint K X W0 W1 H hG hGc hGp hN hNc hNp hGi hNi) (s := .inr f) (u := -(2 : ℤ) • f.1 - unit f.2) (inv_coarse K.b f) rfl α)

/-- **The composition of the tadpole with a kernel from the fine to the coarse links vanishes** (`Ĩ*𝔭_f = 0`): together with
`tadpole_joint_coarse` the component of the tadpole along the coarse field vanishes in adapted coordinates. -/
theorem tadpole_joint_ker (hGi : G.CommInversion (jointLinkSites K.b) (jointLinkSites K.b))
    (hNi : Nk.CommInversion (finePtSites K.b) (jointLinkSites K.b)) {F : TKer N (Link ℤ) (Link ℤ)}
    (hF : F.CommMagnetic X (fineLinkSites K.b) linkSites) (hFc : F.CommColourX X) (hFi : F.CommInversion (fineLinkSites K.b) linkSites)
    (hFd : F.ExpDecay X (fineLinkSites K.b) linkSites) (f : Link ℤ) (β : LieIdx N) :
    ∑' e : Link ℤ, ∑ α, T3.mk (fun n => (jointSpace K W0 X W1 H).tadpole G.lab Nk.lab (.inl e, α) n) * tl F.lab (e, α) (f, β) = 0 := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have vF : VOk X (jointLinkSites K.b) fun (_ : Unit) => kSlots (T := JLink) Sum.inl Sum.inr (tl F.lab) :=
    vok_kernel (F := fun _ : Unit => F) (sok_jointLink hb) Sum.inl_injective Sum.inr_injective (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ => hF) (fun _ => hFc) (hFd.imp fun C h => h.imp fun c h => ⟨h.1, fun _ => h.2⟩)
  have iF : InvOk (jointLinkSites K.b) (kSlots (T := JLink) Sum.inl Sum.inr (tl F.lab)) :=
    inv_kernel (sInv_jointLink K.b) Sum.inl_injective Sum.inr_injective (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hFi
  have v := (vok_tadpole_joint K X W0 W1 H hG hGc hGp hN hNc hNp).contract (m := 0) (n := 1) vF (sok_jointLink hb) (finCell_jointLink hb)
    Nat.one_pos
  have i := (inv_tadpole_joint K X W0 W1 H hG hGc hGp hN hNc hNp hGi hNi).contract (m := 0) (n := 1) iF (sInv_jointLink K.b)
  have z := v.zero_of_inv (i := ()) i (s := .inr f) (u := -(2 : ℤ) • f.1 - unit f.2) (inv_coarse K.b f) rfl β
  exact (ctr_kSlots (m := 0) Sum.inl_injective Sum.inr_injective _ (tl F.lab) (fun _ => (.inr f, β)) rfl).symm.trans z

end Tadpole

/-! ## The cancellation at `t = 0` -/

section Cell

variable {b : ℕ} {X : Lie N} {k : ℕ}

theorem T3.prod_zero {ι : Type*} (s : Finset ι) (f : ι → T3) : (∏ i ∈ s, f i) 0 = ∏ i ∈ s, f i 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.prod_insert hj, T3.mul_apply0, ih]

/-- At `t = 0` a vertex is invariant under the translations. -/
theorem VOk.shift_zero {ι : Type*} {S : Type} {dS : SiteData S} {m : ℕ} {V : ι → (Fin m → S × LieIdx N) → T3} (h : VOk X dS V) (i : ι)
    (u : Pt ℤ) (s : Fin m → S) (α : Fin m → LieIdx N) : V i (fun r => (dS.shift u (s r), α r)) 0 = V i (fun r => (s r, α r)) 0 := by
  rw [h.cv, T3.finset_sum_apply, Finset.sum_eq_single α]
  · rw [T3.mul_apply0, T3.prod_zero, Finset.prod_eq_one, one_mul]
    exact fun r _ => (eM_zero X u _ _ _).trans (if_pos rfl)
  · intro β _ hβ
    obtain ⟨r, hr⟩ := Function.ne_iff.1 hβ
    rw [T3.mul_apply0, T3.prod_zero, Finset.prod_eq_zero (Finset.mem_univ r), zero_mul]
    exact (eM_zero X u _ _ _).trans (if_neg hr)
  · exact fun q => absurd (Finset.mem_univ _) q

/-- The image of a configuration under the inversion. -/
def invCfg (b : ℕ) {k : ℕ} (c : Fin k → JSlot N) : Fin k → JSlot N := fun r => ((jointSiteSites b).inv (c r).1, (c r).2)

/-- The inversion and the translations. -/
theorem inv_shift (b : ℕ) (u : Pt ℤ) (s : JSite) :
    (jointSiteSites b).inv ((jointSiteSites b).shift u s) = (jointSiteSites b).shift (-u) ((jointSiteSites b).inv s) := by
  have hc : ∀ u : Pt ℤ, coarseZ b (-u) = -coarseZ b u := fun u => by funext k; simp [coarseZ]
  rcases s with (e | e) | x
  · refine congrArg (fun y => Sum.inl (Sum.inl (y, e.2))) ?_
    show -(e.1 + coarseZ b u) - unit e.2 = -e.1 - unit e.2 + coarseZ b (-u)
    rw [hc]; abel
  · refine congrArg (fun y => Sum.inl (Sum.inr (y, e.2))) ?_
    show -(e.1 + u) - unit e.2 = -e.1 - unit e.2 + -u
    abel
  · refine congrArg Sum.inr ?_
    show -(x + coarseZ b u) = -x + coarseZ b (-u)
    rw [hc]; abel

/-- **The cancellation (c) of l.twovertices by the inversion**: `cellSum0` vanishes for a vertex which is odd under the inversion at
`t = 0`, and a factor `p` invariant under the coarse translations and the inversion. -/
theorem cellSum0_eq_zero (hb : 0 < b) {V : (Fin (k + 3) → JSlot N) → Fin 3 → ℝ}
    (h : VOk X (jointSiteSites b) fun (_ : Unit) cfg => T3.mk (V cfg)) (hi : InvOk (jointSiteSites b) fun cfg => T3.mk (V cfg))
    (hodd : ∀ cfg, V cfg 0 ≠ 0 → ∏ r, (jointSiteSites b).invSign (cfg r).1 = -1) {p : (Fin (k + 3) → JSlot N) → ℝ} (hp : ShiftInv b p)
    (hpi : ∀ cfg, p (invCfg b cfg) = p cfg) (c : Fin 3 → Option Dir → Lie N) : cellSum0 b V p c = 0 := by
  classical
  let w : (Fin (k + 3) → JSlot N) → Pt ℤ := fun cfg => sCellPt b (cfg 0).1
  let ρ : (Fin (k + 3) → JSlot N) → Fin (k + 3) → JSlot N := fun cfg => shiftCfg b (-w (invCfg b cfg)) (invCfg b cfg)
  have hw : ∀ u cfg, w (shiftCfg b u cfg) = w cfg + u := fun u cfg => sCellPt_tr hb u _
  have hρ0 : ∀ cfg, w (ρ cfg) = 0 := fun cfg => by show w (shiftCfg b _ _) = 0; rw [hw, add_neg_cancel]
  have his : ∀ u (cfg : Fin (k + 3) → JSlot N), invCfg b (shiftCfg b u cfg) = shiftCfg b (-u) (invCfg b cfg) := fun u cfg =>
    funext fun r => Prod.ext (inv_shift b u _) rfl
  have hii : ∀ cfg : Fin (k + 3) → JSlot N, invCfg b (invCfg b cfg) = cfg := fun cfg =>
    funext fun r => Prod.ext ((sInv_jointSite b).inv _) rfl
  have hρρ : ∀ cfg, w cfg = 0 → ρ (ρ cfg) = cfg := fun cfg h0 => by
    have e1 : invCfg b (ρ cfg) = shiftCfg b (- -w (invCfg b cfg)) cfg := by show invCfg b (shiftCfg b _ _) = _; rw [his, hii]
    show shiftCfg b (-w (invCfg b (ρ cfg))) (invCfg b (ρ cfg)) = cfg
    rw [e1, hw, h0, zero_add]
    have := shiftCfg_inv hb (- - -w (invCfg b cfg)) cfg
    rwa [neg_neg (- -w (invCfg b cfg))] at this
  let T : (Fin (k + 3) → JSlot N) → Fin (k + 3) → JSlot N := fun cfg => if w cfg = 0 then ρ cfg else cfg
  have hT : Function.Involutive T := fun cfg => by
    by_cases h0 : w cfg = 0
    · simp only [T, if_pos h0, if_pos (hρ0 cfg), hρρ cfg h0]
    · simp only [T, if_neg h0]
  have hV : ∀ cfg, V (ρ cfg) 0 = -V cfg 0 := fun cfg => by
    have h1 : V (ρ cfg) 0 = V (invCfg b cfg) 0 := h.shift_zero () _ (fun r => (invCfg b cfg r).1) fun r => (invCfg b cfg r).2
    have h2 : V (invCfg b cfg) 0 = (∏ r, (jointSiteSites b).invSign (cfg r).1) * V cfg 0 :=
      congrArg (fun a : T3 => a 0) (hi (fun r => (cfg r).1) fun r => (cfg r).2)
    rw [h1, h2]
    by_cases h3 : V cfg 0 = 0
    · rw [h3, mul_zero, neg_zero]
    · rw [hodd cfg h3, neg_one_mul]
  have hl : ∀ (u : Pt ℤ) (s : JSite), sLen b ((jointSiteSites b).shift u ((jointSiteSites b).inv s)) = sLen b s := fun u s => by
    rcases s with (e | e) | x <;> rfl
  have hd : ∀ (u : Pt ℤ) (s : JSite), sDir ((jointSiteSites b).shift u ((jointSiteSites b).inv s)) = sDir s := fun u s => by
    rcases s with (e | e) | x <;> rfl
  have hS : ∀ cfg, cellSum0Summand b V p c (T cfg) = -cellSum0Summand b V p c cfg := fun cfg => by
    unfold cellSum0Summand
    by_cases h0 : w cfg = 0
    · have h1 : sCellPt b (T cfg 0).1 = 0 := by simp only [T, if_pos h0]; exact hρ0 cfg
      rw [if_pos h1, if_pos (show sCellPt b (cfg 0).1 = 0 from h0)]
      have e1 : T cfg = ρ cfg := if_pos h0
      have e2 : p (ρ cfg) = p cfg := (hp _ _).trans (hpi cfg)
      rw [e1, e2, hV]
      have e3 : ∀ r, sLen b (ρ cfg r).1 = sLen b (cfg r).1 := fun r => hl _ _
      have e4 : ∀ r, sDir (ρ cfg r).1 = sDir (cfg r).1 := fun r => hd _ _
      have e5 : ∀ r, (ρ cfg r).2 = (cfg r).2 := fun r => rfl
      simp only [e3, e4, e5]
      ring
    · have e1 : T cfg = cfg := if_neg h0
      rw [e1, if_neg (show ¬sCellPt b (cfg 0).1 = 0 from h0), neg_zero]
  have key : cellSum0 b V p c = -cellSum0 b V p c := by
    unfold cellSum0
    rw [← tsum_neg, ← hT.toPerm.tsum_eq]
    exact tsum_congr hS
  linarith

/-- **(c) at `Φ'''`** (every odd order `≥ 3`), for a factor invariant under the coarse translations and the inversion. -/
theorem cellSum0_jointPhiVert {ε : ℝ} (K : Construction N ε) (X : Lie N) {c₀ : ℝ} {Cj₀ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀)
    (hk : Odd (k + 3)) {p : (Fin (k + 3) → JSlot N) → ℝ} (hp : ShiftInv K.b p) (hpi : ∀ cfg, p (invCfg K.b cfg) = p cfg)
    (c : Fin 3 → Option Dir → Lie N) :
    cellSum0 K.b (extS (T := JSite) Sum.inl (jointPhiVert K W0 X (l := k + 3))) p c = 0 := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have e : (fun cfg : Fin (k + 3) → JSlot N => T3.mk (extS (T := JSite) Sum.inl (jointPhiVert K W0 X (l := k + 3)) cfg)) =
      extS Sum.inl fun c => T3.mk (jointPhiVert K W0 X c) := by
    funext cfg
    unfold extS
    split_ifs <;> rfl
  refine cellSum0_eq_zero hb ((vok_jointPhiVert K X W0 (k + 2)).ofLinks X hb) ?_ (fun cfg h0 => ?_) hp hpi c
  · rw [e]
    exact (inv_jointPhiVert K X W0 (k + 2)).ext (sInv_jointSite K.b) Sum.inl_injective (fun _ => rfl) fun _ => rfl
  · have q : ∃ s : Fin (k + 3) → JLink, ∀ r, Sum.inl (s r) = (cfg r).1 := by
      by_contra q
      exact h0 (by rw [extS_off _ q]; rfl)
    obtain ⟨s, hs⟩ := q
    have : ∀ r, (jointSiteSites K.b).invSign (cfg r).1 = -1 := fun r => by rw [← hs r]; rfl
    simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact hk.neg_one_pow

end Cell

end YMFlow.Lib.Ward
