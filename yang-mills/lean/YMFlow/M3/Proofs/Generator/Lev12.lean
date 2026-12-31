module

public import YMFlow.M3.Proofs.Generator.Lev11

/-!
# l.generator, helper: the equations for the limit at `t = 0`
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff

namespace YMFlow.M3.Proofs.Generator

open YMFlow

variable {N : ℕ} {K0 : Link ℤ → Link ℤ → LieEnd N} {ℓ : ℝ} {cc c' : ℕ} {eh : ℝ} {G c : Fam N Dir Dir} {n h m : Fam N Unit Dir}
  {A : ℕ → Dir → LieIdx N → LieIdx N → ℝ} {B : ℕ → Dir → LieIdx N → LieIdx N → (Dir → ℝ) →L[ℝ] ℝ} {K : ℝ}

/-- The truncated solution with the affine correction. -/
def mA (G c : Fam N Dir Dir) (n h : Fam N Unit Dir) (A : ℕ → Dir → LieIdx N → LieIdx N → ℝ)
    (B : ℕ → Dir → LieIdx N → LieIdx N → (Dir → ℝ) →L[ℝ] ℝ) (L : ℕ) : Pt ℤ → Link ℤ → LieEnd N :=
  mT G c n h L - kk lkP lkL (aff (A L) (B L))

/-- The truncated solutions tend to `m`. -/
structure Lm (ℓ : ℝ) (c' : ℕ) (eh : ℝ) (G c : Fam N Dir Dir) (n h m : Fam N Unit Dir)
    (A : ℕ → Dir → LieIdx N → LieIdx N → ℝ) (B : ℕ → Dir → LieIdx N → LieIdx N → (Dir → ℝ) →L[ℝ] ℝ) (K : ℝ) : Prop where
  K0 : 0 ≤ K
  lim : ∀ x e α β, Tendsto (fun L => mA G c n h A B L x e α β) atTop (𝓝 (kk lkP lkL m x e α β))
  bd : ∀ x e α β L, |mA G c n h A B L x e α β| ≤
    K * (1 + ‖lkP.pos x - lkL.pos e‖) ^ (eh + 2) * Lg ℓ (1 + ‖lkP.pos x - lkL.pos e‖) ^ c'

variable (hk : KK K0) (d : Dat K0 ℓ cc eh G c n h) (hm : Lm ℓ c' eh G c n h m A B K) (he1 : eh ≤ -1)

include hk d hm he1 in
/-- The equation `m𝒦 = h` (twice). -/
theorem eq_K : Lib.Resolvent.pp (kk lkP lkL m) K0 = kk lkP lkL h + kk lkP lkL h := by
  funext x e α β
  obtain ⟨C, hC, hw⟩ := sym_wt d.l (by linarith : eh + 2 ≤ 1) c'
  have hb : ∀ L e' α γ, |mA G c n h A B L x e' α γ| ≤
      K * (C * (1 + ‖lkP.pos x - midpt e‖) ^ 2) * (1 + ‖midpt e - midpt e'‖) ^ 2 := fun L e' α γ => by
    refine (hm.bd x e' α γ L).trans ?_
    have h1 := hw (lkP.pos x - midpt e) (midpt e - midpt e')
    rw [sub_add_sub_cancel] at h1
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hm.K0
  have t1 := lim_K hk.ok (e := e) hb (fun e' α γ => hm.lim x e' α γ) α β
  have e1 : ∀ L, Lib.Resolvent.pp (mA G c n h A B L) K0 x e = Lib.Resolvent.pp (mT G c n h L) K0 x e := fun L => pp_sub_aff hk.ok _ _ (hb L)
  simp only [e1] at t1
  obtain ⟨r, hr, hsz⟩ := d.mK_sz hk he1
  have t2 := hsz.lim hr x e α β
  have t3 : Tendsto (fun L => (tP h L + tP h L) x e α β) atTop (𝓝 ((kk lkP lkL h + kk lkP lkL h) x e α β)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tf_ev lkP lkL h x e] with L hL
    show (kk lkP lkL h x e + kk lkP lkL h x e) α β = (tP h L x e + tP h L x e) α β
    rw [show tP h L x e = kk lkP lkL h x e from hL]
  have t4 := t2.add t3
  rw [zero_add] at t4
  refine tendsto_nhds_unique t1 (t4.congr fun L => ?_)
  show (Lib.Resolvent.pp (mT G c n h L) K0 x e α β - (tP h L + tP h L) x e α β) + (tP h L + tP h L) x e α β = _
  exact sub_add_cancel _ _

/-- The remainder in the second equation. -/
def Th (c : Fam N Dir Dir) (m : Fam N Unit Dir) : Link ℤ → Link ℤ → LieEnd N :=
  Lib.Resolvent.pp (DD0 N) (kk lkP lkL m) + aj (Lib.Resolvent.pp (DD0 N) (kk lkP lkL m)) - (kk lkL lkL c + kk lkL lkL c)

/-- The correction by the affine functions. -/
def Tc (B : ℕ → Dir → LieIdx N → LieIdx N → (Dir → ℝ) →L[ℝ] ℝ) (L : ℕ) (k l : Dir) (α β : LieIdx N) : ℝ :=
  B L l α β (Pi.single k 1) + B L k β α (Pi.single l 1)

include hk d hm in
theorem th_lim (e e' : Link ℤ) (α β : LieIdx N) : Tendsto (fun L => Er K0 G c n h L e e' α β + Er K0 G c n h L e' e β α -
    Tc B L e.2 e'.2 α β) atTop (𝓝 (Th c m e e' α β)) := by
  have t1 : ∀ e e' α β, Tendsto (fun L => Lib.Resolvent.pp (DD0 N) (mA G c n h A B L) e e' α β) atTop
      (𝓝 (Lib.Resolvent.pp (DD0 N) (kk lkP lkL m) e e' α β)) := fun e e' α β => by
    simp only [DD0_mul]
    exact (hm.lim e.tgt e' α β).sub (hm.lim e.1 e' α β)
  have t2 : Tendsto (fun L => (tL c L + tL c L) e e' α β) atTop (𝓝 ((kk lkL lkL c + kk lkL lkL c) e e' α β)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tf_ev lkL lkL c e e'] with L hL
    show (kk lkL lkL c e e' + kk lkL lkL c e e') α β = (tL c L e e' + tL c L e e') α β
    rw [show tL c L e e' = kk lkL lkL c e e' from hL]
  have t3 := ((t1 e e' α β).add (t1 e' e β α)).sub t2
  refine t3.congr fun L => ?_
  have e1 : ∀ e e' α β, Lib.Resolvent.pp (DD0 N) (mA G c n h A B L) e e' α β =
      Lib.Resolvent.pp (DD0 N) (mT G c n h L) e e' α β - B L e'.2 α β (Pi.single e.2 1) := fun e e' α β => by
    rw [← D_aff (A L) (B L) e e' α β, mA, pp_DD0_sub]; rfl
  have e2 := congrFun (congrFun (congrFun (congrFun (d.Dm hk L) e) e') α) β
  have e3 : Lib.Resolvent.pp (DD0 N) (mT G c n h L) e e' α β + Lib.Resolvent.pp (DD0 N) (mT G c n h L) e' e β α =
      (tL c L + tL c L) e e' α β + (Er K0 G c n h L e e' α β + Er K0 G c n h L e' e β α) := e2
  rw [e1, e1, Tc]
  linear_combination e3

include hk d hm in
theorem th_zero (he5 : -5 ≤ eh) (he : eh < -2) (hB : B = 0) : Th c m = 0 := by
  funext e e' α β
  have h1 := d.Er_sz hk he5 (by linarith)
  have t1 := (h1.lim (by linarith) e e' α β).add (h1.lim (by linarith) e' e β α)
  refine tendsto_nhds_unique (th_lim hk d hm e e' α β) ?_
  rw [add_zero] at t1
  refine t1.congr fun L => ?_
  rw [hB, Tc]
  show _ = _ - ((0 : (Dir → ℝ) →L[ℝ] ℝ) _ + (0 : (Dir → ℝ) →L[ℝ] ℝ) _)
  simp

include hk d hm he1 in
theorem th_step (he4 : -4 ≤ eh) (he : eh + 1 / 4 < 0) (e e' : Link ℤ) {u : Pt ℤ} (hu : ‖ptR u‖ ≤ 1) :
    Th c m e (lkL.sh u e') = Th c m e e' := by
  funext α β
  have hu' : ‖ptR (-u)‖ ≤ 1 := by
    have : ptR (-u) = -ptR u := by rw [← zero_sub, ptR_sub']; funext i; simp [ptR]
    rwa [this, norm_neg]
  have s1 := (d.Er_diff hk he1 he4 hu).lim he e e' α β
  have s2 := (d.Er_diff hk he1 he4 hu').lim he e' e β α
  have t1 := (th_lim hk d hm e (lkL.sh u e') α β).sub (th_lim hk d hm e e' α β)
  have t2 := s1.add s2
  rw [add_zero] at t2
  refine sub_eq_zero.1 (tendsto_nhds_unique t1 (t2.congr fun L => ?_))
  have e1 : Er K0 G c n h L e' (lkL.sh (-u) e) = Er K0 G c n h L (lkL.sh u e') e := by
    have := Er_ti hk (G := G) (c := c) (n := n) (h := h) L u e' (lkL.sh (-u) e)
    rw [lkL.sh_sh, neg_add_cancel, lkL.sh_zero] at this
    exact this.symm
  have e2 : (lkL.sh u e').2 = e'.2 := lkL.ty_sh u e'
  rw [e2]
  show (Er K0 G c n h L e (lkL.sh u e') α β - Er K0 G c n h L e e' α β) +
    (Er K0 G c n h L e' (lkL.sh (-u) e) β α - Er K0 G c n h L e' e β α) = _
  rw [e1]; ring

theorem th_sym (hc : aj (kk lkL lkL c) = kk lkL lkL c) : aj (Th c m) = Th c m := by
  funext e e' α β
  have h1 : kk lkL lkL c e' e β α = kk lkL lkL c e e' α β := congrFun (congrFun (congrFun (congrFun hc e) e') α) β
  show (Lib.Resolvent.pp (DD0 N) (kk lkP lkL m) e' e β α + Lib.Resolvent.pp (DD0 N) (kk lkP lkL m) e e' α β) -
    (kk lkL lkL c e' e β α + kk lkL lkL c e' e β α) = (Lib.Resolvent.pp (DD0 N) (kk lkP lkL m) e e' α β +
      Lib.Resolvent.pp (DD0 N) (kk lkP lkL m) e' e β α) - (kk lkL lkL c e e' α β + kk lkL lkL c e e' α β)
  rw [h1]; ring

include hk d hm he1 in
/-- The remainder depends on the directions only. -/
theorem th_const (he4 : -4 ≤ eh) (he : eh + 1 / 4 < 0) (e e' : Link ℤ) :
    Th c m e e' = Th c m (0, e.2) (0, e'.2) := by
  have key : ∀ e e' : Link ℤ, Th c m e e' = Th c m e (0, e'.2) := fun e e' =>
    const_of_steps (P := fun y => Th c m e (y, e'.2)) (fun y u hu => th_step hk d hm he1 he4 he e (y, e'.2) hu) e'.1
  have hs := th_sym (m := m) d.cs
  have e1 : ∀ e e' : Link ℤ, Th c m e e' = (Th c m e' e).transpose := fun e e' => congrFun (congrFun hs.symm e) e'
  rw [key, e1, key, e1 (0, e'.2), Matrix.transpose_transpose]

end YMFlow.M3.Proofs.Generator
