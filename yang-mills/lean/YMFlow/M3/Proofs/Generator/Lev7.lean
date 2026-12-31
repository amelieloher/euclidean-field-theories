module

public import YMFlow.M3.Proofs.Generator.Lev6

/-!
# l.generator, helper: the errors of the truncated problem at `t = 0` are small
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.Lib.Ward

variable {N : ℕ} {S S' S'' T T' : Type}

/-- A polynomial bound, uniform in the types and colours. -/
theorem Fs.poly [Fintype T] [Fintype T'] {ℓ e : ℝ} {c : ℕ} {f : Fam N T T'} (hℓ : 1 / 2 ≤ ℓ) (h : Fs ℓ e c f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ m : ℕ, ∀ τ τ' α β x, |f τ τ' α β x| ≤ B * (1 + enorm4 x) ^ m := by
  choose B hB m hm using Sym.poly (fun _ => hℓ) h
  refine ⟨∑ p, B p, Finset.sum_nonneg fun p _ => hB p, ∑ p, m p, fun τ τ' α β x => (hm (τ, τ', α, β) x).trans ?_⟩
  have h0 := YMFlow.Lib.Misc.enorm4_nonneg x
  exact mul_le_mul (Finset.single_le_sum (f := B) (fun p _ => hB p) (Finset.mem_univ _))
    (pow_le_pow_right₀ (by linarith) (Finset.single_le_sum (f := m) (fun p _ => Nat.zero_le _) (Finset.mem_univ _)))
    (by positivity) (Finset.sum_nonneg fun p _ => hB p)

section Classes

variable {κ κ' : JSpace} [Fintype T] [Fintype T'] (a : Lbl κ.Ty T) (a' : Lbl κ'.Ty T')
  (ha : ∀ s, (κ.sites 1).pos s = a.pos s) (ha' : ∀ s, (κ'.sites 1).pos s = a'.pos s)
include ha ha'

theorem gr_kk {ℓ e : ℝ} {c : ℕ} {f : Fam N T T'} (hℓ : 1 / 2 ≤ ℓ) (h : Fs ℓ e c f) : Gr κ κ' (kk a a' f) := by
  obtain ⟨B, _, m, hb⟩ := h.poly hℓ
  refine gg_z0 (B := B) (m := m) fun s s' α β => ?_
  rw [ha, ha']; exact hb _ _ _ _ _

theorem lo_tf {ℓ e : ℝ} {c : ℕ} {f : Fam N T T'} (hℓ : 1 / 2 ≤ ℓ) (h : Fs ℓ e c f) (L : ℕ) :
    Lo κ κ' (kk a a' (tf f L)) := by
  obtain ⟨B, hB, m, hb⟩ := h.poly hℓ
  have hl := two_pow_pos' L
  refine ll_z0 (B := B * (1 + 4 * 2 ^ L) ^ m) (r := 4 * 2 ^ L) (fun s s' α β => ?_) fun s s' hr => ?_
  · show |ct L _ * f _ _ α β _| ≤ _
    by_cases hx : 2 * 2 ^ L ≤ ‖a.pos s - a'.pos s'‖
    · rw [ct_zero hx, zero_mul, abs_zero]; positivity
    · rw [abs_mul]
      have h1 := Lib.Poly.enorm4_le (a.pos s - a'.pos s')
      have h2 := YMFlow.Lib.Misc.enorm4_nonneg (a.pos s - a'.pos s')
      refine (mul_le_of_le_one_left (abs_nonneg _) (abs_ct_le L _)).trans ((hb _ _ _ _ _).trans ?_)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) m) hB
  · rw [ha, ha'] at hr
    have h1 := Lib.Poly.enorm4_le (a.pos s - a'.pos s')
    funext α β
    show ct L _ * f _ _ α β _ = 0
    rw [ct_zero (by linarith), zero_mul]

end Classes

theorem site_P (x : Pt ℤ) : (JSpace.coarseP.sites 1).pos x = lkP.pos x := (pos_P x).symm

theorem site_L (e : Link ℤ) : (JSpace.coarseL.sites 1).pos e = lkL.pos e := rfl

theorem bound_DD0 (e : Link ℤ) (x : Pt ℤ) (α β : LieIdx N) : |DD0 N e x α β| ≤ 1 := by
  show |((if e.tgt = x then (1 : LieEnd N) else 0) - if e.1 = x then 1 else 0) α β| ≤ 1
  by_cases h1 : e.tgt = x <;> by_cases h2 : e.1 = x <;> by_cases h3 : α = β <;> simp [h1, h2, h3]

theorem lo_DD0 : Lo .coarseL .coarseP (DD0 N) := by
  refine ll_z0 (B := 1) (r := 1) bound_DD0 fun e x hr => ?_
  have key : ∀ w : Dir → ℝ, ‖w‖ ≤ 1 / 2 → ¬ (1 < enorm4 w) := fun w hw => by
    have := Lib.Poly.enorm4_le w; intro h; linarith
  have hr' : 1 < enorm4 (midpt e - ptR x) := hr
  have e1 : midpt e = ptR e.1 + hf e.2 := rfl
  show (if e.tgt = x then (1 : LieEnd N) else 0) - (if e.1 = x then 1 else 0) = 0
  rw [if_neg, if_neg, sub_zero]
  · rintro rfl
    refine key _ ?_ hr'
    rw [e1, add_sub_cancel_left, norm_hf]
  · rintro rfl
    refine key _ ?_ hr'
    rw [e1, Link.tgt, YMFlow.Lib.Misc.ptR_add, ptR_unit, ← hf_add, show ptR e.1 + hf e.2 - (ptR e.1 + (hf e.2 + hf e.2)) =
      -hf e.2 by abel, norm_neg, norm_hf]

theorem pp_DD0_sub (f g : Pt ℤ → S → LieEnd N) : Lib.Resolvent.pp (DD0 N) (f - g) = Lib.Resolvent.pp (DD0 N) f - Lib.Resolvent.pp (DD0 N) g := by
  funext e s
  show _ = Lib.Resolvent.pp (DD0 N) f e s - Lib.Resolvent.pp (DD0 N) g e s
  rw [DD0_mul, DD0_mul, DD0_mul]
  show f e.tgt s - g e.tgt s - (f e.1 s - g e.1 s) = _
  abel

theorem sub_DD0_pp (f g : S → Link ℤ → LieEnd N) : Lib.Resolvent.pp (f - g) (DD0 N) = Lib.Resolvent.pp f (DD0 N) - Lib.Resolvent.pp g (DD0 N) := by
  funext s y
  show _ = Lib.Resolvent.pp f (DD0 N) s y - Lib.Resolvent.pp g (DD0 N) s y
  rw [mul_DD0, mul_DD0, mul_DD0, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  show f s _ - g s _ - (f s _ - g s _) = _
  abel

/-- The data at `t = 0` at one radius. -/
structure Dat (K0 : Link ℤ → Link ℤ → LieEnd N) (ℓ : ℝ) (cc : ℕ) (eh : ℝ) (G c : Fam N Dir Dir) (n h : Fam N Unit Dir) :
    Prop where
  l : 1 / 2 ≤ ℓ
  sG : Fs ℓ (-2) cc G
  sn : Fs ℓ (-3) cc n
  sc : Fs ℓ (eh + 1) cc c
  sh : Fs ℓ eh cc h
  gk : Lib.Resolvent.pp (DD0 N) (kk lkP lkL n) + Lib.Resolvent.pp (kk lkL lkL G) K0 = id0 N (Link ℤ)
  nd : Lib.Resolvent.pp (kk lkP lkL n) (DD0 N) = id0 N (Pt ℤ)
  ck : Lib.Resolvent.pp (kk lkL lkL c) K0 = Lib.Resolvent.pp (DD0 N) (kk lkP lkL h)
  hd : Lib.Resolvent.pp (kk lkP lkL h) (DD0 N) = 0
  gs : aj (kk lkL lkL G) = kk lkL lkL G
  cs : aj (kk lkL lkL c) = kk lkL lkL c

/-- The facts of `𝒦` at `t = 0`. -/
structure KK (K0 : Link ℤ → Link ℤ → LieEnd N) : Prop where
  ok : KOk K0
  lo : Lo .coarseL .coarseL K0
  sym : aj K0 = K0
  ti : TI lkL lkL K0

/-- The truncated kernels. -/
def tL (f : Fam N Dir Dir) (L : ℕ) : Link ℤ → Link ℤ → LieEnd N := kk lkL lkL (tf f L)

/-- The truncated kernels. -/
def tP (f : Fam N Unit Dir) (L : ℕ) : Pt ℤ → Link ℤ → LieEnd N := kk lkP lkL (tf f L)

section Errors

variable {K0 : Link ℤ → Link ℤ → LieEnd N} {ℓ : ℝ} {cc : ℕ} {eh : ℝ} {G c : Fam N Dir Dir} {n h : Fam N Unit Dir}

theorem Dat.loL {ℓ e : ℝ} {c : ℕ} {f : Fam N Dir Dir} (hℓ : 1 / 2 ≤ ℓ) (h : Fs ℓ e c f) (L : ℕ) :
    Lo .coarseL .coarseL (tL f L) := lo_tf (κ := .coarseL) (κ' := .coarseL) lkL lkL site_L site_L hℓ h L

theorem Dat.loP {ℓ e : ℝ} {c : ℕ} {f : Fam N Unit Dir} (hℓ : 1 / 2 ≤ ℓ) (h : Fs ℓ e c f) (L : ℕ) :
    Lo .coarseP .coarseL (tP f L) := lo_tf (κ := .coarseP) (κ' := .coarseL) lkP lkL site_P site_L hℓ h L

theorem tL_K {ℓ e : ℝ} {c : ℕ} {f : Fam N Dir Dir} (hk : KK K0) (hℓ : 1 / 2 ≤ ℓ) (h : Fs ℓ e c f) (L : ℕ) :
    Lib.Resolvent.pp (tL f L) K0 = Lib.Resolvent.pp (kk lkL lkL f) K0 - Lib.Resolvent.pp (kk lkL lkL (tl' f L)) K0 := by
  have h1 : Gr .coarseL .coarseL (kk lkL lkL f) := gr_kk (κ := .coarseL) (κ' := .coarseL) lkL lkL site_L site_L hℓ h
  have h2 := pp_sub_l (κ := .coarseL) (κ' := .coarseL) (κ'' := .coarseL) h1 (Dat.loL hℓ h L).gr hk.lo
  rw [kk_tl]
  exact eq_sub_of_add_eq' (by erw [h2]; exact sub_add_cancel _ _)

theorem D_tP (f : Fam N Unit Dir) (L : ℕ) :
    Lib.Resolvent.pp (DD0 N) (tP f L) = Lib.Resolvent.pp (DD0 N) (kk lkP lkL f) - Lib.Resolvent.pp (DD0 N) (kk lkP lkL (tl' f L)) := by
  rw [kk_tl, pp_DD0_sub, sub_sub_cancel]; rfl

theorem tP_D (f : Fam N Unit Dir) (L : ℕ) :
    Lib.Resolvent.pp (tP f L) (DD0 N) = Lib.Resolvent.pp (kk lkP lkL f) (DD0 N) - Lib.Resolvent.pp (kk lkP lkL (tl' f L)) (DD0 N) := by
  rw [kk_tl, sub_DD0_pp, sub_sub_cancel]; rfl

theorem Sz.neg {r : ℝ} {F : ℕ → S → S' → LieEnd N} (h : Sz r F) : Sz r fun L => -F L := by
  obtain ⟨K, hK, h⟩ := h
  exact ⟨K, hK, fun L s s' α β => by
    show |-F L s s' α β| ≤ _
    rw [abs_neg]; exact h L s s' α β⟩

variable (hk : KK K0) (d : Dat K0 ℓ cc eh G c n h) {δ : ℝ} (hδ : 0 < δ)
include d hδ

theorem Dat.szE' : Sz (-4 + δ) fun L => Lib.Resolvent.pp (tP n L) (DD0 N) - id0 N (Pt ℤ) := by
  have h1 := (sz_DD0_r lkP d.l d.sn (by norm_num) hδ).neg
  rw [show (-3 : ℝ) - 1 + δ = -4 + δ by ring] at h1
  convert h1 using 2 with L
  rw [tP_D, d.nd]; abel

theorem Dat.szhD (he : eh ≤ -1) : Sz (eh - 1 + δ) fun L => Lib.Resolvent.pp (tP h L) (DD0 N) := by
  have h1 := (sz_DD0_r lkP d.l d.sh (by linarith) hδ).neg
  convert h1 using 2 with L
  rw [tP_D, d.hd, zero_sub]

include hk

theorem Dat.szE : Sz (-4 + δ) fun L => Lib.Resolvent.pp (DD0 N) (tP n L) + Lib.Resolvent.pp (tL G L) K0 - id0 N (Link ℤ) := by
  have h1 := sz_DD0_l lkL d.l d.sn (by norm_num) hδ
  have h2 := sz_K lkL hk.ok d.l d.sG (by norm_num) hδ
  rw [show (-3 : ℝ) - 1 + δ = -4 + δ by ring] at h1
  rw [show (-2 : ℝ) - 2 + δ = -4 + δ by ring] at h2
  convert (h1.add h2).neg using 2 with L
  rw [D_tP, tL_K hk d.l d.sG, ← d.gk]; abel

theorem Dat.szF (he : eh ≤ -1) : Sz (eh - 1 + δ) fun L => Lib.Resolvent.pp (tL c L) K0 - Lib.Resolvent.pp (DD0 N) (tP h L) := by
  have h1 := sz_DD0_l lkL d.l d.sh (by linarith) hδ
  have h2 := sz_K lkL hk.ok d.l d.sc (by linarith) hδ
  rw [show eh + 1 - 2 + δ = eh - 1 + δ by ring] at h2
  convert h1.sub h2 using 2 with L
  rw [D_tP, tL_K hk d.l d.sc, d.ck]; abel

end Errors

end YMFlow.M3.Proofs.Generator
