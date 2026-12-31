module

public import YMFlow.Paper.Defs.S11Crit
public import YMFlow.Lib.Misc.Misc17
public import YMFlow.Lib.Critical.Critical11
public import YMFlow.Lib.LatticeSym.LatticeSym01

/-!
# l.fixedfield (i), helper: moving the free coordinates

A bijection `σ` of the links which preserves the tree and the distances, together with an orthogonal matrix
`O_e` on the colour index of every link (`Xf`), acts on matrices indexed by the free coordinates:
`(TH)(p,p') = Σ_{β,β'} O_{e}(α,β) H((σe,β),(σe',β')) O_{e'}(α',β')` (`Xf.tr`). For kernels with exponential decay
the action is multiplicative (`Xf.tr_mul`), so inverses with decaying kernels move (`isInvExpZ_tr`), and so does
the logarithm by the holomorphic calculus (`logPart_tr`). The coarse translations (`O = 1`) and the gauge
rotations (`σ = id`, `O_e = Ad γ̄`) are the two instances.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Complex

namespace YMFlow.M2.Proofs.FixedField.P1

open YMFlow

variable {N b : ℕ}

/-- The free links. -/
abbrev FreeL (b : ℕ) : Type := {e : Link ℤ // ¬ inTree b e}

/-- The free coordinate at a free link and a colour. -/
def ptL (e : FreeL b) (α : LieIdx N) : FreeLinkZ b N := ⟨(e.1, α), e.2⟩

/-- Free coordinates as pairs. -/
def splitE : FreeLinkZ b N ≃ FreeL b × LieIdx N where
  toFun p := (⟨p.1.1, p.2⟩, p.1.2)
  invFun x := ptL x.1 x.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- A reindexing of the links with a rotation of the colours. -/
structure Xf (b N : ℕ) where
  σ : Link ℤ ≃ Link ℤ
  tree : ∀ e, inTree b (σ e) ↔ inTree b e
  dist : ∀ e e', pdist (σ e).1 (σ e').1 = pdist e.1 e'.1
  O : Link ℤ → Matrix (LieIdx N) (LieIdx N) ℝ
  orth : ∀ e, (O e).transpose * O e = 1
  orth' : ∀ e, O e * (O e).transpose = 1

namespace Xf

variable (T : Xf b N)

/-- `σ` on the free links. -/
def σF : FreeL b ≃ FreeL b where
  toFun e := ⟨T.σ e.1, fun h => e.2 ((T.tree _).1 h)⟩
  invFun e := ⟨T.σ.symm e.1, fun h => e.2 (by have := (T.tree (T.σ.symm e.1)).2 h; rwa [Equiv.apply_symm_apply] at this)⟩
  left_inv e := Subtype.ext (by simp)
  right_inv e := Subtype.ext (by simp)

/-- The moved coordinate. -/
def mv (p : FreeLinkZ b N) (β : LieIdx N) : FreeLinkZ b N := ptL (T.σF ⟨p.1.1, p.2⟩) β

theorem orth_sum (e : Link ℤ) (β γ : LieIdx N) :
    ∑ α, T.O e α β * T.O e α γ = if β = γ then 1 else 0 := by
  have h := congrFun (congrFun (T.orth e) β) γ
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simpa [Matrix.transpose_apply] using h

theorem orth_sum' (e : Link ℤ) (α α' : LieIdx N) :
    ∑ β, T.O e α β * T.O e α' β = if α = α' then 1 else 0 := by
  have h := congrFun (congrFun (T.orth' e) α) α'
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simpa [Matrix.transpose_apply] using h

theorem abs_O_le (e : Link ℤ) (α β : LieIdx N) : |T.O e α β| ≤ 1 := by
  have h := T.orth_sum e β β
  rw [if_pos rfl] at h
  have h1 : T.O e α β * T.O e α β ≤ ∑ α', T.O e α' β * T.O e α' β :=
    Finset.single_le_sum (f := fun α' => T.O e α' β * T.O e α' β) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ α)
  rw [h] at h1
  have h2 : |T.O e α β| ^ 2 ≤ 1 := by rw [sq_abs, sq]; exact h1
  nlinarith [abs_nonneg (T.O e α β)]

/-- The action on complex matrices of the free coordinates. -/
def tr (H : FreeLinkZ b N → FreeLinkZ b N → ℂ) (p p' : FreeLinkZ b N) : ℂ :=
  ∑ β, ∑ β', (T.O p.1.1 p.1.2 β : ℂ) * H (T.mv p β) (T.mv p' β') * (T.O p'.1.1 p'.1.2 β' : ℂ)

/-- The action on real matrices. -/
def trR (H : FreeLinkZ b N → FreeLinkZ b N → ℝ) (p p' : FreeLinkZ b N) : ℝ :=
  ∑ β, ∑ β', T.O p.1.1 p.1.2 β * H (T.mv p β) (T.mv p' β') * T.O p'.1.1 p'.1.2 β'

theorem ofReal_trR (H : FreeLinkZ b N → FreeLinkZ b N → ℝ) (p p' : FreeLinkZ b N) :
    ((T.trR H p p' : ℝ) : ℂ) = T.tr (fun q q' => (H q q' : ℂ)) p p' := by
  simp only [trR, tr]
  push_cast
  rfl

theorem mv_eq_iff (p p' : FreeLinkZ b N) (β β' : LieIdx N) :
    T.mv p β = T.mv p' β' ↔ p.1.1 = p'.1.1 ∧ β = β' := by
  constructor
  · intro h
    have h1 := congrArg (fun q : FreeLinkZ b N => q.1) h
    simp only [mv, ptL, σF, Equiv.coe_fn_mk, Prod.mk.injEq] at h1
    exact ⟨T.σ.injective h1.1, h1.2⟩
  · rintro ⟨h1, rfl⟩
    simp only [mv, ptL, σF, Equiv.coe_fn_mk, h1]

theorem tr_delta (z : ℂ) :
    T.tr (fun q q' => if q = q' then z else 0) = fun p p' => if p = p' then z else 0 := by
  funext p p'
  simp only [tr, T.mv_eq_iff]
  by_cases hl : p.1.1 = p'.1.1
  · have h2 : ∀ β, ∑ β', (T.O p.1.1 p.1.2 β : ℂ) * (if p.1.1 = p'.1.1 ∧ β = β' then z else 0) *
        (T.O p'.1.1 p'.1.2 β' : ℂ) = (T.O p.1.1 p.1.2 β : ℂ) * z * (T.O p.1.1 p'.1.2 β : ℂ) := by
      intro β
      rw [Finset.sum_eq_single β (fun β' _ hb => by simp [Ne.symm hb]) (by simp)]
      simp [hl]
    simp_rw [h2]
    have h3 : ∑ β, (T.O p.1.1 p.1.2 β : ℂ) * z * (T.O p.1.1 p'.1.2 β : ℂ) =
        z * ((∑ β, T.O p.1.1 p.1.2 β * T.O p.1.1 p'.1.2 β : ℝ) : ℂ) := by
      push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ => by ring
    rw [h3, T.orth_sum']
    by_cases ha : p.1.2 = p'.1.2
    · have hp : p = p' := Subtype.ext (Prod.ext hl ha)
      simp [hp]
    · have hp : p ≠ p' := fun h => ha (by rw [h])
      simp [ha, hp]
  · have hp : p ≠ p' := fun h => hl (by rw [h])
    simp [hl, hp]

theorem tr_sub (H H' : FreeLinkZ b N → FreeLinkZ b N → ℂ) :
    T.tr (fun q q' => H q q' - H' q q') = fun p p' => T.tr H p p' - T.tr H' p p' := by
  funext p p'
  simp only [tr, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun β' _ => ?_
  ring

/-! ## Decay -/

/-- Exponential decay of a matrix of the free coordinates. -/
def DecM (H : FreeLinkZ b N → FreeLinkZ b N → ℂ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ p p', ‖H p p'‖ ≤ C * Real.exp (-(c * pdist p.1.1.1 p'.1.1.1))

theorem decM_tr {H : FreeLinkZ b N → FreeLinkZ b N → ℂ} (hH : DecM H) : DecM (T.tr H) := by
  obtain ⟨c, C, hc, hC⟩ := hH
  refine ⟨c, ∑ _β : LieIdx N, ∑ _β' : LieIdx N, |C|, hc, fun p p' => ?_⟩
  unfold tr
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β' _ => ?_)
  have hd : pdist (T.mv p β).1.1.1 (T.mv p' β').1.1.1 = pdist p.1.1.1 p'.1.1.1 := T.dist _ _
  have h1 := hC (T.mv p β) (T.mv p' β')
  rw [hd] at h1
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hO := T.abs_O_le p.1.1 p.1.2 β
  have hO' := T.abs_O_le p'.1.1 p'.1.2 β'
  have hE := Real.exp_pos (-(c * pdist p.1.1.1 p'.1.1.1))
  calc |T.O p.1.1 p.1.2 β| * ‖H (T.mv p β) (T.mv p' β')‖ * |T.O p'.1.1 p'.1.2 β'|
      ≤ 1 * (|C| * Real.exp (-(c * pdist p.1.1.1 p'.1.1.1))) * 1 := by
        gcongr
        exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hE.le)
    _ = |C| * Real.exp (-(c * pdist p.1.1.1 p'.1.1.1)) := by ring

theorem summable_free_exp {c : ℝ} (hc : 0 < c) (y : Pt ℤ) :
    Summable fun e : FreeL b => Real.exp (-(c * pdist e.1.1 y)) :=
  (YMFlow.Lib.Critical.summable_exp_link hc y).comp_injective Subtype.val_injective

/-- The products of two decaying kernels along a free link converge absolutely. -/
theorem summable_cross {F G : FreeLinkZ b N → FreeLinkZ b N → ℂ} (hF : DecM F) (hG : DecM G)
    (q q'' : FreeLinkZ b N) (β β' : LieIdx N) :
    Summable fun e : FreeL b => ‖F q (ptL e β)‖ * ‖G (ptL e β') q''‖ := by
  obtain ⟨c, C, hc, hC⟩ := hF
  obtain ⟨c', C', hc', hC'⟩ := hG
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun e => ?_)
    ((summable_free_exp (b := b) hc q.1.1.1).mul_left (|C| * |C'|))
  have h1 := hC q (ptL e β)
  have h2 := hC' (ptL e β') q''
  have hE1 : ‖F q (ptL e β)‖ ≤ |C| * Real.exp (-(c * pdist e.1.1 q.1.1.1)) := by
    refine h1.trans ?_
    have : pdist q.1.1.1 (ptL (N := N) e β).1.1.1 = pdist e.1.1 q.1.1.1 := by
      simp only [ptL]; exact YMFlow.Lib.LatticeSym.pdist_comm' _ _
    rw [this]; exact mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
  have hE2 : ‖G (ptL e β') q''‖ ≤ |C'| := by
    refine h2.trans ?_
    calc C' * Real.exp (-(c' * pdist (ptL (N := N) e β').1.1.1 q''.1.1.1)) ≤ |C'| * 1 := by
          refine mul_le_mul (le_abs_self C') ?_ (Real.exp_pos _).le (abs_nonneg _)
          rw [Real.exp_le_one_iff]
          have : (0 : ℝ) ≤ pdist (ptL (N := N) e β').1.1.1 q''.1.1.1 := Nat.cast_nonneg _
          nlinarith
      _ = |C'| := mul_one _
  calc ‖F q (ptL e β)‖ * ‖G (ptL e β') q''‖ ≤ (|C| * Real.exp (-(c * pdist e.1.1 q.1.1.1))) * |C'| :=
        mul_le_mul hE1 hE2 (norm_nonneg _) (by positivity)
    _ = |C| * |C'| * Real.exp (-(c * pdist e.1.1 q.1.1.1)) := by ring

/-! ## Products -/

theorem summable_split {f : FreeLinkZ b N → ℂ} (g : FreeL b → ℝ) (hg : Summable g) (hg0 : ∀ e, 0 ≤ g e)
    (hfg : ∀ e α, ‖f (ptL e α)‖ ≤ g e) : Summable f := by
  rw [← (splitE (b := b) (N := N)).symm.summable_iff]
  have hS := Summable.mul_of_nonneg hg (Summable.of_finite (f := fun _ : LieIdx N => (1 : ℝ)))
    hg0 (fun _ => zero_le_one)
  exact Summable.of_norm_bounded hS fun x => by rw [mul_one]; exact hfg x.1 x.2

theorem tsum_split {f : FreeLinkZ b N → ℂ} (hf : Summable f) :
    ∑' p, f p = ∑' e : FreeL b, ∑ α, f (ptL e α) := by
  rw [← (splitE (b := b) (N := N)).symm.tsum_eq]
  have hf' : Summable fun x : FreeL b × LieIdx N => f (splitE.symm x) :=
    (splitE (b := b) (N := N)).symm.summable_iff.2 hf
  rw [hf'.tsum_prod' fun e => hf'.comp_injective (Prod.mk_right_injective e)]
  refine tsum_congr fun e => ?_
  rw [tsum_fintype]
  rfl

theorem orth_pair (e : Link ℤ) (x y : LieIdx N → ℂ) :
    ∑ α', (∑ β', x β' * (T.O e α' β' : ℂ)) * (∑ γ, (T.O e α' γ : ℂ) * y γ) = ∑ β', x β' * y β' := by
  have h : ∀ β' γ, ∑ α', (T.O e α' β' : ℂ) * (T.O e α' γ : ℂ) = if β' = γ then 1 else 0 := by
    intro β' γ
    have := congrArg (fun r : ℝ => (r : ℂ)) (T.orth_sum e β' γ)
    push_cast at this
    rw [this]; split_ifs <;> simp
  calc ∑ α', (∑ β', x β' * (T.O e α' β' : ℂ)) * (∑ γ, (T.O e α' γ : ℂ) * y γ)
      = ∑ β', ∑ γ, x β' * y γ * ∑ α', (T.O e α' β' : ℂ) * (T.O e α' γ : ℂ) := by
        simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun α' _ => ?_
        ring
    _ = ∑ β', x β' * y β' := by
        refine Finset.sum_congr rfl fun β' _ => ?_
        simp_rw [h]
        simp

theorem mv_ptL (e : FreeL b) (α β : LieIdx N) : T.mv (ptL e α) β = ptL (T.σF e) β := rfl

theorem summable_row {F G : FreeLinkZ b N → FreeLinkZ b N → ℂ} (hF : DecM F) (hG : DecM G)
    (q q'' : FreeLinkZ b N) : Summable fun q' => F q q' * G q' q'' := by
  refine summable_split (fun e => ∑ β, ‖F q (ptL e β)‖ * ‖G (ptL e β) q''‖)
    (summable_sum fun β _ => summable_cross hF hG q q'' β β) (fun _ => by positivity) (fun e α => ?_)
  rw [norm_mul]
  exact Finset.single_le_sum (f := fun β => ‖F q (ptL e β)‖ * ‖G (ptL e β) q''‖) (fun _ _ => by positivity)
    (Finset.mem_univ α)

/-- **The action is multiplicative** on decaying kernels. -/
theorem tr_mul {F G : FreeLinkZ b N → FreeLinkZ b N → ℂ} (hF : DecM F) (hG : DecM G) (p p'' : FreeLinkZ b N) :
    Summable (fun p' => T.tr F p p' * T.tr G p' p'') ∧
      ∑' p', T.tr F p p' * T.tr G p' p'' = T.tr (fun q q'' => ∑' q', F q q' * G q' q'') p p'' := by
  let A : LieIdx N → LieIdx N → FreeL b → ℂ := fun β β' e => F (T.mv p β) (ptL (T.σF e) β')
  let B : LieIdx N → LieIdx N → FreeL b → ℂ := fun γ γ'' e => G (ptL (T.σF e) γ) (T.mv p'' γ'')
  have hterm : ∀ e α', T.tr F p (ptL e α') * T.tr G (ptL e α') p'' =
      (∑ β', (∑ β, (T.O p.1.1 p.1.2 β : ℂ) * A β β' e) * (T.O e.1 α' β' : ℂ)) *
        (∑ γ, (T.O e.1 α' γ : ℂ) * ∑ γ'', B γ γ'' e * (T.O p''.1.1 p''.1.2 γ'' : ℂ)) := by
    intro e α'
    simp only [tr, mv_ptL, A, B]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β' _ => ?_
      rw [Finset.sum_mul]
      rfl
    · refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ'' _ => ?_
      simp only [ptL]
      ring
  have hO : ∀ e a c, ‖(T.O e a c : ℂ)‖ ≤ 1 := fun e a c => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact T.abs_O_le e a c
  have hgs : Summable fun e : FreeL b => ∑ γ, ∑ γ'', ∑ β, ∑ β', ‖A β β' e‖ * ‖B γ γ'' e‖ := by
    refine summable_sum fun γ _ => summable_sum fun γ'' _ => summable_sum fun β _ => summable_sum fun β' _ => ?_
    have h := (summable_cross hF hG (T.mv p β) (T.mv p'' γ'') β' γ).comp_injective (T.σF).injective
    exact h
  have hbound : ∀ e α', ‖T.tr F p (ptL e α') * T.tr G (ptL e α') p''‖ ≤
      ∑ γ, ∑ γ'', ∑ β, ∑ β', ‖A β β' e‖ * ‖B γ γ'' e‖ := by
    intro e α'
    have h1 : ‖T.tr F p (ptL e α')‖ ≤ ∑ β, ∑ β', ‖A β β' e‖ := by
      simp only [tr, mv_ptL]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun β' _ => ?_))
      rw [norm_mul, norm_mul]
      calc ‖(T.O p.1.1 p.1.2 β : ℂ)‖ * ‖F (T.mv p β) (ptL (T.σF e) β')‖ * ‖(T.O (ptL e α').1.1 α' β' : ℂ)‖
          ≤ 1 * ‖A β β' e‖ * 1 := by gcongr <;> exact hO _ _ _
        _ = ‖A β β' e‖ := by ring
    have h2 : ‖T.tr G (ptL e α') p''‖ ≤ ∑ γ, ∑ γ'', ‖B γ γ'' e‖ := by
      simp only [tr, mv_ptL]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun γ'' _ => ?_))
      rw [norm_mul, norm_mul]
      calc ‖(T.O (ptL e α').1.1 α' γ : ℂ)‖ * ‖G (ptL (T.σF e) γ) (T.mv p'' γ'')‖ * ‖(T.O p''.1.1 p''.1.2 γ'' : ℂ)‖
          ≤ 1 * ‖B γ γ'' e‖ * 1 := by gcongr <;> exact hO _ _ _
        _ = ‖B γ γ'' e‖ := by ring
    rw [norm_mul]
    refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq ?_
    simp only [Finset.sum_mul, Finset.mul_sum]
  have hsum : Summable fun p' => T.tr F p p' * T.tr G p' p'' :=
    summable_split _ hgs (fun _ => by positivity) hbound
  refine ⟨hsum, ?_⟩
  rw [tsum_split hsum]
  simp_rw [hterm, T.orth_pair]
  -- the sum over the moved links
  have hc : ∀ e : FreeL b, ∑ β', (∑ β, (T.O p.1.1 p.1.2 β : ℂ) * A β β' e) * ∑ γ'', B β' γ'' e * (T.O p''.1.1 p''.1.2 γ'' : ℂ) =
      ∑ β, ∑ γ'', (T.O p.1.1 p.1.2 β : ℂ) * (T.O p''.1.1 p''.1.2 γ'' : ℂ) * ∑ β', A β β' e * B β' γ'' e := by
    intro e
    simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ'' _ => Finset.sum_congr rfl fun β' _ => ?_
    ring
  simp_rw [hc]
  have hs1 : ∀ β γ'', Summable fun e : FreeL b => ∑ β', A β β' e * B β' γ'' e := fun β γ'' =>
    summable_sum fun β' _ => Summable.of_norm_bounded
      (g := fun e => ‖F (T.mv p β) (ptL (T.σF e) β')‖ * ‖G (ptL (T.σF e) β') (T.mv p'' γ'')‖)
      ((summable_cross hF hG (T.mv p β) (T.mv p'' γ'') β' β').comp_injective (T.σF).injective)
      (fun e => (norm_mul _ _).le)
  rw [Summable.tsum_finsetSum fun β _ => summable_sum fun γ'' _ => (hs1 β γ'').mul_left _]
  unfold tr
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Summable.tsum_finsetSum fun γ'' _ => (hs1 β γ'').mul_left _]
  refine Finset.sum_congr rfl fun γ'' _ => ?_
  rw [tsum_mul_left]
  show _ = _ * (∑' q', F (T.mv p β) q' * G q' (T.mv p'' γ'')) * _
  rw [tsum_split (summable_row hF hG _ _)]
  have : ∑' e : FreeL b, ∑ β', A β β' e * B β' γ'' e =
      ∑' e : FreeL b, ∑ β', F (T.mv p β) (ptL e β') * G (ptL e β') (T.mv p'' γ'') :=
    (T.σF).tsum_eq (fun e => ∑ β', F (T.mv p β) (ptL e β') * G (ptL e β') (T.mv p'' γ''))
  rw [this]
  ring

/-- **Inverses with decaying kernels move.** -/
theorem isInvExpZ_tr {H C : FreeLinkZ b N → FreeLinkZ b N → ℂ} (hH : DecM H) (h : IsInvExpZ H C) :
    IsInvExpZ (T.tr H) (T.tr C) := by
  obtain ⟨hC, -, -, h1, h2⟩ := h
  have hCd : DecM C := hC
  refine ⟨T.decM_tr hCd, fun p p'' => (T.tr_mul hH hCd p p'').1, fun p p'' => (T.tr_mul hCd hH p p'').1,
    fun p p'' => ?_, fun p p'' => ?_⟩
  · rw [(T.tr_mul hH hCd p p'').2]
    have e : (fun q q'' => ∑' q', H q q' * C q' q'') = fun q q'' => if q = q'' then (1 : ℂ) else 0 :=
      funext₂ h1
    rw [e, T.tr_delta]
  · rw [(T.tr_mul hCd hH p p'').2]
    have e : (fun q q'' => ∑' q', C q q' * H q' q'') = fun q q'' => if q = q'' then (1 : ℂ) else 0 :=
      funext₂ h2
    rw [e, T.tr_delta]

/-- The logarithm part of `IsLogCfieldZ`. -/
def LogPart (H L : FreeLinkZ b N → FreeLinkZ b N → ℝ) : Prop :=
  ∃ (c₁ r : ℝ) (Res : ℂ → FreeLinkZ b N → FreeLinkZ b N → ℂ), 0 < r ∧ r < c₁ ∧
    (∀ z : ℂ, r ≤ ‖z - c₁‖ → IsInvExpZ (fun p p' => (if p = p' then z else 0) - (H p p' : ℂ)) (Res z)) ∧
    (∀ p p', CircleIntegrable (fun z => Complex.log z * Res z p p') (c₁ : ℂ) r) ∧
    ∀ p p', L p p' = -((2 * Real.pi * Complex.I)⁻¹ * ∮ z in C((c₁ : ℂ), r), Complex.log z * Res z p p').re

theorem decM_shift {H : FreeLinkZ b N → FreeLinkZ b N → ℝ} (hH : DecM fun p p' => (H p p' : ℂ)) (z : ℂ) :
    DecM fun p p' => (if p = p' then z else 0) - (H p p' : ℂ) := by
  obtain ⟨c, C, hc, hC⟩ := hH
  refine ⟨c, ‖z‖ + C, hc, fun p p' => ?_⟩
  have h1 : ‖(if p = p' then z else 0 : ℂ)‖ ≤ ‖z‖ * Real.exp (-(c * pdist p.1.1.1 p'.1.1.1)) := by
    by_cases h : p = p'
    · subst h; simp [YMFlow.Lib.LatticeSym.pdist_self']
    · simp only [h, if_false, norm_zero]; positivity
  calc ‖(if p = p' then z else 0) - (H p p' : ℂ)‖ ≤ ‖(if p = p' then z else 0 : ℂ)‖ + ‖(H p p' : ℂ)‖ :=
        norm_sub_le _ _
    _ ≤ ‖z‖ * Real.exp (-(c * pdist p.1.1.1 p'.1.1.1)) + C * Real.exp (-(c * pdist p.1.1.1 p'.1.1.1)) :=
        add_le_add h1 (hC p p')
    _ = (‖z‖ + C) * Real.exp (-(c * pdist p.1.1.1 p'.1.1.1)) := by ring

theorem tr_log_eq (Res : FreeLinkZ b N → FreeLinkZ b N → ℂ) (w : ℂ) (p p' : FreeLinkZ b N) :
    w * T.tr Res p p' = ∑ β, ∑ β', ((T.O p.1.1 p.1.2 β : ℂ) * (T.O p'.1.1 p'.1.2 β' : ℂ)) •
      (w * Res (T.mv p β) (T.mv p' β')) := by
  simp only [tr, Finset.mul_sum, smul_eq_mul]
  exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun β' _ => by ring

/-- **The logarithm moves.** -/
theorem logPart_tr {H L : FreeLinkZ b N → FreeLinkZ b N → ℝ} (hH : DecM fun p p' => (H p p' : ℂ))
    (h : LogPart H L) : LogPart (T.trR H) (T.trR L) := by
  obtain ⟨c₁, r, Res, hr, hrc, hRes, hint, hL⟩ := h
  have hint' : ∀ p p', CircleIntegrable (fun z => Complex.log z * T.tr (Res z) p p') (c₁ : ℂ) r := by
    intro p p'
    simp_rw [T.tr_log_eq]
    exact CircleIntegrable.fun_sum _ fun β _ => CircleIntegrable.fun_sum _ fun β' _ =>
      (hint _ _).const_fun_smul
  refine ⟨c₁, r, fun z => T.tr (Res z), hr, hrc, fun z hz => ?_, hint', fun p p' => ?_⟩
  · have e1 : (fun p p' => (if p = p' then z else 0) - ((T.trR H p p' : ℝ) : ℂ)) =
        T.tr (fun q q' => (if q = q' then z else 0) - (H q q' : ℂ)) := by
      rw [T.tr_sub, T.tr_delta]
      funext p p'
      rw [T.ofReal_trR]
    rw [e1]
    exact T.isInvExpZ_tr (decM_shift hH z) (hRes z hz)
  · simp_rw [T.tr_log_eq]
    rw [YMFlow.Lib.Misc.circ_finset_sum _ fun β _ => CircleIntegrable.fun_sum _ fun β' _ =>
      (hint _ _).const_fun_smul]
    simp_rw [YMFlow.Lib.Misc.circ_finset_sum _ fun β' _ => (hint _ _).const_fun_smul, circleIntegral.integral_smul]
    simp only [trR, hL, Finset.mul_sum, Complex.re_sum, smul_eq_mul]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β' _ => ?_
    have e2 : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (((T.O p.1.1 p.1.2 β : ℂ) * (T.O p'.1.1 p'.1.2 β' : ℂ)) *
        ∮ z in C((c₁ : ℂ), r), Complex.log z * Res z (T.mv p β) (T.mv p' β')) =
        ((T.O p.1.1 p.1.2 β * T.O p'.1.1 p'.1.2 β' : ℝ) : ℂ) * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∮ z in C((c₁ : ℂ), r), Complex.log z * Res z (T.mv p β) (T.mv p' β')) := by
      push_cast; ring
    rw [e2, Complex.re_ofReal_mul]
    ring

end Xf

end YMFlow.M2.Proofs.FixedField.P1
