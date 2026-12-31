module

public import YMFlow.M3.Proofs.Retained.OnS
public import YMFlow.M3.Proofs.Retained.Blk
public import YMFlow.M3.Proofs.Retained.KerV

/-!
# x.retained, stage L8: the limit of the propagators

`KerL.row`, `KerL.col`: rows and columns of a limit of kernels are limits of vectors. `inv_lim`: the limit `C'` of the propagators `CJt` inverts
`V2Z` on the free labels. `prop_eq`: `C'` is the rotated inverse in the tree gauge, extended by zero.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open YMFlow.Lib.Laplace
open YMFlow.Lib.Taylor hiding D3
open YMFlow.Lib.Ward hiding Lg_near
open YMFlow.Lib.Critical hiding hJ rJ
open YMFlow.Lib.Graphs (mGT mL CV)
open YMFlow.M3.Retained (fl)
open scoped Classical

namespace YMFlow.M3.Proofs.Retained

open VX

section Gen

variable {L : ℕ → ℕ+} {I : Type} {J : ℕ → Type} {S : Sys L I J} {A : ∀ m, J m → J m → T3} {A' : I → I → T3}

theorem mv_single {J : Type} (A : J → J → T3) (b : J) : (mv A fun i => if i = b then 1 else 0) = fun a => A a b := funext fun a =>
  (tsum_eq_single b fun c hc => by beta_reduce; rw [if_neg hc, mul_zero]).trans (by beta_reduce; rw [if_pos rfl, mul_one])

theorem KerL.col (hA : KerL S A A') (b : I) : VecL S (fun m a => A m a (S.pr m b)) fun a => A' a b := by
  have h := hA.mv (VecL.delta (S := S) b)
  simpa only [mv_single] using h

theorem KerL.row (hA : KerL S A A') (a : I) : VecL S (fun m c => A m (S.pr m a) c) (A' a) where
  bd := by
    obtain ⟨κ, hκ, h1⟩ := hA.bd
    obtain ⟨C, hC, h1⟩ := h1 κ hκ
    refine ⟨κ, hκ, C * Real.exp (2 * κ * (pdist (S.pos a) 0 : ℝ)), by positivity, ?_⟩
    filter_upwards [h1, S.lf_ev a] with m h1 h2 c
    have e : S.nT m (S.pr m a) = (pdist (S.pos a) 0 : ℝ) := by rw [← S.nT_lf, h2]
    refine (h1 (S.pr m a) c).trans ?_
    rw [mul_assoc, ← Real.exp_add, ← e]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
    have h3 := mul_le_mul_of_nonneg_left (nT_tri S m (S.pr m a) c) hκ.le
    linarith
  lim c := hA.lim a c

end Gen

/-! ## The equations of the limit -/

/-- A free fine label. -/
def Fr {N : ℕ} (b : ℕ) (a : JLab N) : Prop := ∃ g : FLab N, ¬ inTree b g.1 ∧ fl g = a

theorem fr_not {N b : ℕ} {a : JLab N} (h : ¬ Fr b a) : onT b a ∨ ∃ f α, a = (.inr f, α) := by
  obtain ⟨e | f, α⟩ := a
  · by_contra q
    exact h ⟨(e, α), fun t => q (.inl ⟨e, α, rfl, t⟩), rfl⟩
  · exact .inr ⟨f, α, rfl⟩

theorem fr_off {N b : ℕ} {a : JLab N} (h : Fr b a) : ¬ onT b a := by
  rintro ⟨e, α, rfl, t⟩
  obtain ⟨g, hg, q⟩ := h
  exact hg (by rw [Sum.inl_injective (Prod.mk.inj q).1]; exact t)

theorem fr_col {N b : ℕ} {a : JLab N} (h : Fr b a) (γ : LieIdx N) : Fr b ((a.1, γ) : JLab N) := by
  obtain ⟨g, hg, rfl⟩ := h; exact ⟨(g.1, γ), hg, rfl⟩

section Lim

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {K : Construction N ε} {W : Fin 3 → LocalAction N c Cj} {Lc : ℕ → ℕ+} {H : HaarChart N}
  {cc : ∀ m, Field (Torus (Lc m)) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide (Lc m)) × LieIdx N)}
  {θ : ℕ → ContDiffBump (0 : Lie N)} {R Kc : ∀ m, Set (EuclideanSpace ℝ (FreeT K.b (K.fineSide (Lc m)) × LieIdx N))} {r₀ r₁ ρ₀ lam ρ : ℕ → ℝ}
  {A : ∀ m, Field (Torus (Lc m)) (Lie N)} {hL : Tendsto (fun m => (Lc m : ℕ)) atTop atTop}
  {C' V2' : JLab N → JLab N → T3}

theorem fr_range {a : JLab N} (h : ¬ Fr K.b a) (m : ℕ) : (jSys K hL).pr m a ∉ Set.range (jF K (Lc m)) := by
  rintro ⟨⟨⟨e, he⟩, α⟩, q⟩
  rcases fr_not h with ⟨e', α', rfl, t⟩ | ⟨f, α', rfl⟩
  · exact he (by rw [show e = projLink (fS K Lc m) e' from Sum.inl_injective (Prod.mk.inj q).1]; exact (tree_pr m e').2 t)
  · exact Sum.inl_ne_inr (Prod.mk.inj q).1

theorem C_l (hC : KerL (jSys K hL) (fun m => CJt K (W 0) (cc m) (A m)) C') {a : JLab N} (h : ¬ Fr K.b a) (b : JLab N) : C' a b = 0 :=
  tendsto_nhds_unique (hC.lim a b) ((tendsto_congr fun m => emb_l _ (fr_range h m) _).2 tendsto_const_nhds)

theorem C_r (hC : KerL (jSys K hL) (fun m => CJt K (W 0) (cc m) (A m)) C') (a : JLab N) {b : JLab N} (h : ¬ Fr K.b b) : C' a b = 0 :=
  tendsto_nhds_unique (hC.lim a b) ((tendsto_congr fun m => emb_r _ _ (fr_range h m)).2 tendsto_const_nhds)

/-- **The limit of the propagators inverts the second derivatives.** -/
theorem inv_lim (T : ∀ m, TorL H K W (θ m) (cc m) (R m) (Kc m) (r₀ m) (r₁ m) (ρ₀ m) (lam m) (ρ m))
    (hC : KerL (jSys K hL) (fun m => CJt K (W 0) (cc m) (A m)) C') (hV : KerL (jSys K hL) (fun m => V2t K (W 0) (cc m) (A m)) V2')
    {a b : JLab N} (ha : Fr K.b a) (hb : Fr K.b b) : ∑' c, C' a c * V2' c b = if a = b then 1 else 0 := by
  have h := (hC.row a).pr (hV.col b)
  refine tendsto_nhds_unique h ?_
  obtain ⟨g, hg, rfl⟩ := ha
  obtain ⟨g', hg', rfl⟩ := hb
  let i : ∀ m, FreeT K.b (K.fineSide (Lc m)) × LieIdx N := fun m => (⟨projLink (fS K Lc m) g.1, fun t => hg ((tree_pr m g.1).1 t)⟩, g.2)
  let k : ∀ m, FreeT K.b (K.fineSide (Lc m)) × LieIdx N := fun m => (⟨projLink (fS K Lc m) g'.1, fun t => hg' ((tree_pr m g'.1).1 t)⟩, g'.2)
  have e : ∀ m, pr (fun c => CJt K (W 0) (cc m) (A m) ((jSys K hL).pr m (fl g)) c) (fun c => V2t K (W 0) (cc m) (A m) c ((jSys K hL).pr m (fl g'))) =
      if i m = k m then 1 else 0 := fun m => ((T m).line_inv (A m) (i m) (k m)).trans (by congr)
  simp only [e]
  by_cases q : g = g'
  · subst q
    rw [if_pos rfl]
    exact (tendsto_const_nhds (x := (1 : T3))).congr fun m => (if_pos rfl).symm
  · rw [if_neg fun r => q (fl_inj' r)]
    have ev : ∀ᶠ m in atTop, (jSys K hL).pr m (fl g) ≠ (jSys K hL).pr m (fl g') := pr_ne_ev (S := jSys K hL) fun r => q (fl_inj' r)
    refine (tendsto_const_nhds (x := (0 : T3))).congr' (ev.mono fun m hm => ?_)
    refine (if_neg fun r => hm ?_).symm
    obtain ⟨r1, r2⟩ := Prod.mk.inj r
    exact Prod.ext (congrArg Sum.inl (congrArg Subtype.val r1)) r2

end Lim

/-! ## The rotated inverse in the tree gauge -/

section Rot

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} {W0 : LocalAction N c₀ Cj₀} {W1 : LocalAction N c₁ Cj₁}
  {H : HaarChart N} {X : Lie N} {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ} (j : JB K W0 W1 H X)

/-- The inverse in the tree gauge. -/
def tG (h0 : IsTreeInv0 K W0 X G0) : FLab N → FLab N → T3 := fun a b => (mGT h0).m a b

theorem tG_sym (h0 : IsTreeInv0 K W0 X G0) (a b : FLab N) : tG h0 a b = tG h0 b a := gT_sym h0 a b

theorem tG_l (h0 : IsTreeInv0 K W0 X G0) {a : FLab N} (ha : inTree K.b a.1) (b : FLab N) : tG h0 a b = 0 := gT_l h0 ha b

/-- The inverse of `𝒟` on the tree. -/
def tM (K : Construction N ε) (X : Lie N) [Nontrivial (CV N)] : {ψ : GLab N // inn K.b ψ} → FLab N → T3 := fun ψ a => (mL (N := N) (Lib.Misc.K_b_pos K) X).m ψ.1 a

theorem tM_r [Nontrivial (CV N)] (ψ : {ψ : GLab N // inn K.b ψ}) {a : FLab N} (ha : ¬ inTree K.b a.1) : tM K X ψ a = 0 := mL_r ψ.1 ha

theorem lp0 [Nontrivial (CV N)] (j : JB K W0 W1 H X) (h0 : IsTreeInv0 K W0 X G0) : LP (vJS K W0 W1 H X) fl (inn K.b) (tG h0) (tM K X) := lpT j h0

/-- The inverse in the tree gauge on the joint labels. -/
def tT0 (h0 : IsTreeInv0 K W0 X G0) : JLab N → JLab N → T3 := em fl fl (tG h0)

theorem tT0_l (h0 : IsTreeInv0 K W0 X G0) {a : JLab N} (h : ¬ Fr K.b a) (b : JLab N) : tT0 h0 a b = 0 := by
  by_cases q : ∃ g g', fl g = a ∧ fl g' = b
  · obtain ⟨g, g', rfl, rfl⟩ := q
    unfold tT0
    rw [em_at fl_inj' fl_inj']
    exact tG_l h0 (not_not.1 fun t => h ⟨g, t, rfl⟩) g'
  · refine em_off _ ?_
    by_contra r
    push Not at r
    obtain ⟨⟨g, hg⟩, g', hg'⟩ := r
    exact q ⟨g, g', hg, hg'⟩

theorem tT0_sym (h0 : IsTreeInv0 K W0 X G0) (a b : JLab N) : tT0 h0 a b = tT0 h0 b a := by
  have e := em_tp (Ω := JLab N) fl_inj' fl_inj' (tG h0)
  have e1 : tp (tG h0) = (tG h0) := funext fun a => funext fun b => tG_sym h0 b a
  rw [e1] at e
  exact (congrFun (congrFun e b) a)

theorem rm0_l (h0 : IsTreeInv0 K W0 X G0) {a : JLab N} (h : ¬ Fr K.b a) (b : JLab N) : rm K X (tT0 h0) a b = 0 := by
  rw [rm_ap]
  refine Finset.sum_eq_zero fun α _ => ?_
  rw [Finset.sum_eq_zero fun β _ => by rw [tT0_l h0 (fun q => h (fr_col (a := (a.1, α)) q a.2)), zero_mul], mul_zero]

theorem rm0_sym (h0 : IsTreeInv0 K W0 X G0) (a b : JLab N) : rm K X (tT0 h0) a b = rm K X (tT0 h0) b a := rm_symm K X (tT0_sym h0) a b

include j

theorem V2_gg : GG (wS (jointLinkSites K.b)) (wS (jointLinkSites K.b)) (V2Z K X W0) := by
  obtain ⟨m, C, hC, h⟩ := pg_tr (pg_mk2 j)
  refine ⟨m, C, hC, fun a b => ?_⟩
  rw [V2Z_eq]
  have h1 := h ![b, a]
  rw [Fin.prod_univ_two] at h1
  unfold phF
  split_ifs
  · rw [n3_zero]
    exact mul_nonneg hC (mul_nonneg ((wt_jl K).pow_pos _ _).le ((wt_jl K).pow_pos _ _).le)
  · rw [mul_comm (wS (jointLinkSites K.b) a ^ m)]; exact h1

variable [Nontrivial (CV N)] (h0 : IsTreeInv0 K W0 X G0)

theorem tT0_ll : LL (wS (jointLinkSites K.b)) (wS (jointLinkSites K.b)) (tT0 h0) := em_ll fl_inj' fl_inj' (wt_jl K) (lp0 j h0).G_ll

/-- `𝒦` is inverted on the free labels. -/
theorem KT_free {a : JLab N} (ha : Fr K.b a) (x : JLab N) : mm (vJS K W0 W1 H X).K (tT0 h0) a x = if x = a then 1 else 0 := by
  obtain ⟨g, hg, rfl⟩ := ha
  by_cases hx : ∃ g', fl g' = x
  · obtain ⟨g', rfl⟩ := hx
    have p := (lp0 j h0).GK g' g
    have e1 : mm (rH fl (inn K.b) (vJS K W0 W1 H X).D) (tM K X) g' g = 0 :=
      (tsum_congr fun ψ => by rw [tM_r _ hg, mul_zero]).trans tsum_zero
    rw [e1, add_zero, J1_eq] at p
    have e2 : mm (vJS K W0 W1 H X).K (tT0 h0) (fl g) (fl g') = mm (tG h0) (rF fl (vJS K W0 W1 H X).K) g' g := by
      refine (res_sum fl_inj' (u := fun k => (vJS K W0 W1 H X).K (fl g) k * tT0 h0 k (fl g')) fun k hk => ?_).symm.trans (tsum_congr fun k => ?_)
      · show _ * em fl fl (tG h0) k (fl g') = 0
        rw [em_off _ (.inl hk), mul_zero]
      · show _ * em fl fl (tG h0) (fl k) (fl g') = _
        rw [em_at fl_inj' fl_inj', j.loc.ok.K_symm, tG_sym h0, mul_comm]; rfl
    rw [e2, p]
    unfold I3
    by_cases q : g' = g
    · rw [if_pos q, if_pos (by rw [q])]
    · rw [if_neg q, if_neg fun r => q (fl_inj' r)]
  · rw [if_neg fun r => hx ⟨g, r.symm⟩]
    refine (tsum_congr fun k => ?_).trans tsum_zero
    show _ * em fl fl (tG h0) k x = 0
    rw [em_off _ (.inr fun y hy => hx ⟨y, hy⟩), mul_zero]

/-- The columns of the rotated inverse solve the equations at `(Ũ^{(t)}, U^{(t)})`. -/
theorem V2_rm {a b : JLab N} (ha : Fr K.b a) : mv (V2Z K X W0) (fun e => rm K X (tT0 h0) e b) a = if a = b then 1 else 0 := by
  have hw := wt_jl K (N := N)
  have lT := tT0_ll j h0
  have vd := (rm_ll K X lT).col hw b
  have vw := rv_vd K X (dl_vd K b)
  have zd : Zt K.b fun e => rm K X (tT0 h0) e b := fun e he => rm0_l h0 (fun q => fr_off q he) b
  rw [ph_K j vd zd (fr_off ha), ← mv_dl (rm K X (tT0 h0)) b, mv_rm K X lT (dl_vd K b), rv_inv,
    ← mv_mm hw hw hw j.loc.ok.K_ll lT vw.vg]
  obtain ⟨s, α⟩ := a
  refine (rv_congr (y := rv (rT K X) fun i => if i = b then 1 else 0) (fun β => ?_) α).trans (congrFun (rv_inv' K X _) (s, α))
  refine (tsum_congr fun x => by rw [KT_free j h0 (fr_col ha β)]).trans ?_
  exact (tsum_eq_single (s, β) fun c hc => by rw [if_neg hc, zero_mul]).trans (by rw [if_pos rfl, one_mul])

/-- **The limit of the propagators.** -/
theorem prop_eq {C' : JLab N → JLab N → T3} (vC : ∀ a, Vd (wS (jointLinkSites K.b)) (C' a)) (l : ∀ a, ¬ Fr K.b a → ∀ b, C' a b = 0)
    (r : ∀ a b, ¬ Fr K.b b → C' a b = 0)
    (i : ∀ a b, Fr K.b a → Fr K.b b → ∑' c, C' a c * V2Z K X W0 c b = if a = b then 1 else 0) : C' = rm K X (tT0 h0) := by
  have hw := wt_jl K (N := N)
  funext a b
  by_cases ha : Fr K.b a
  swap
  · rw [l a ha, rm0_l h0 ha]
  by_cases hb : Fr K.b b
  swap
  · rw [r a b hb, rm0_sym h0, rm0_l h0 hb]
  have vd := (rm_ll K X (tT0_ll j h0)).col hw b
  have e := pr_mv hw hw (vC a) (V2_gg j) vd
  have e1 : pr (C' a) (mv (V2Z K X W0) fun e => rm K X (tT0 h0) e b) = C' a b := by
    refine (tsum_congr (g := fun x => C' a x * if x = b then 1 else 0) fun x => ?_).trans ((tsum_eq_single b fun x hx => ?_).trans
      (by rw [if_pos rfl, mul_one]))
    · by_cases hx : Fr K.b x
      · rw [V2_rm j h0 hx]
      · rw [r a x hx, zero_mul, zero_mul]
    · rw [if_neg hx, mul_zero]
  have e2 : pr (mv (tp (V2Z K X W0)) (C' a)) (fun e => rm K X (tT0 h0) e b) = rm K X (tT0 h0) a b := by
    refine (tsum_congr (g := fun x => (if a = x then 1 else 0) * rm K X (tT0 h0) x b) fun x => ?_).trans ((tsum_eq_single a fun x hx => ?_).trans
      (by rw [if_pos rfl, one_mul]))
    · by_cases hx : Fr K.b x
      · rw [← i a x ha hx]
        exact congrArg (· * _) (tsum_congr fun c => mul_comm _ _)
      · show _ * rm K X (tT0 h0) x b = _
        rw [rm0_l h0 hx, mul_zero, mul_zero]
    · rw [if_neg (Ne.symm hx), zero_mul]
  rw [← e1, e, e2]

end Rot

end YMFlow.M3.Proofs.Retained
