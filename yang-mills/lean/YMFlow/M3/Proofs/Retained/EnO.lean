module

public import YMFlow.M3.Proofs.Retained.EnS
public import YMFlow.M3.Proofs.Retained.LoopT
public import YMFlow.M3.Proofs.Retained.WZ
public import YMFlow.M3.Proofs.Retained.JBF
public import YMFlow.M3.Proofs.Retained.Cls3

/-!
# x.retained, stage L9: the one-loop energies of the on-shell system

`RawO`: the one-loop energies of the limits of the vectors of the tori. `tr_one`, `tr_two`, `pr_cmb2`: traces and pairings of combinations.
`w1_raw`, `w2_raw`: the one-loop energies of the rotated vectors in the tree gauge are the vertices of `W_{∞,1} - log(J/J(0))` and of `W_{∞,0}`.
-/

@[expose] public section

noncomputable section

open YMFlow YMFlow.M3 YMFlow.Lib.Ward
open YMFlow.Lib.Critical hiding hJ rJ
open YMFlow.Lib.Graphs (CV)
open YMFlow.M3.Retained (fl)
open scoped Classical

namespace YMFlow.M3.Proofs.Retained

open VX

/-! ## Combinations of matrices -/

section Cm

variable {C D α β δ : Type} [Fintype C] [Fintype D] {c : C → T3} {d : D → T3}

/-- A combination of matrices. -/
def cmM (c : C → T3) (A : C → α → β → T3) : α → β → T3 := fun a b => ∑ γ, c γ * A γ a b

theorem mm_cmL {A : C → α → β → T3} {B : β → δ → T3} (h : ∀ γ a b, Sm fun k => A γ a k * B k b) :
    mm (cmM c A) B = cmM c fun γ => mm (A γ) B :=
  funext fun a => funext fun b => mv_cmbA (y := fun k => B k b) fun γ => h γ a b

theorem mm_cmR {A : α → β → T3} {B : C → β → δ → T3} (h : ∀ γ a b, Sm fun k => A a k * B γ k b) :
    mm A (cmM c B) = cmM c fun γ => mm A (B γ) :=
  funext fun a => funext fun b => mv_cmb (x := fun γ k => B γ k b) fun γ => h γ a b

theorem tr_cm {A : C → α → α → T3} (h : ∀ γ, Sm fun a => A γ a a) : tr (cmM c A) = ∑ γ, c γ * tr (A γ) := tsum_cmb h

variable {w : α → ℝ} (hw : IsWt w) {G : α → α → T3} (hG : LL w w G)

include hw hG

/-- One matrix. -/
theorem tr_one {S : C → α → α → T3} (hS : ∀ γ, DD w w (S γ)) : tr (mm G (cmM c S)) = ∑ γ, c γ * tr (mm G (S γ)) := by
  rw [mm_cmR fun γ a b => sm_vd_vg hw (hG.row hw a) (((hS γ).gg hw hw).col hw b), tr_cm fun γ => sm_diag_mm hw hw (hG.gg hw hw) (hS γ)]

/-- Two matrices. -/
theorem tr_two {A : C → α → α → T3} {B : D → α → α → T3} (hA : ∀ γ, DD w w (A γ)) (hB : ∀ γ, DD w w (B γ)) :
    tr (mm (mm (mm G (cmM c A)) G) (cmM d B)) = ∑ p : C × D, c p.1 * d p.2 * tr (mm (mm (mm G (A p.1)) G) (B p.2)) := by
  have l1 := fun γ => hG.mm_ll hw hw hw ((hA γ).ll hw hw)
  have l2 := fun γ => (l1 γ).mm_ll hw hw hw hG
  have e1 : mm (mm G (cmM c A)) G = cmM c fun γ => mm (mm G (A γ)) G := by
    rw [mm_cmR fun γ a b => sm_vd_vg hw (hG.row hw a) (((hA γ).gg hw hw).col hw b),
      mm_cmL fun γ a b => sm_vd_vg hw ((l1 γ).row hw a) ((hG.gg hw hw).col hw b)]
  have hD : ∀ γ, Sm fun a => mm (mm (mm G (A γ)) G) (cmM d B) a a := fun γ => by
    rw [mm_cmR fun δ a b => sm_vd_vg hw ((l2 γ).row hw a) (((hB δ).gg hw hw).col hw b)]
    exact Sm.finset_sum _ fun δ _ => (sm_diag_mm hw hw ((l2 γ).gg hw hw) (hB δ)).mul_left _
  have hR : ∀ γ a b, Sm fun k => mm (mm G (A γ)) G a k * cmM d B k b := fun γ a b => by
    have h := Sm.finset_sum Finset.univ fun δ _ => (sm_vd_vg hw ((l2 γ).row hw a) (((hB δ).gg hw hw).col hw b)).mul_left (d δ)
    refine (congrArg Sm (funext fun k => ?_)).mp h
    unfold cmM
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun δ _ => by ring
  rw [e1, mm_cmL hR, tr_cm hD, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [tr_one hw (l2 γ) hB, Finset.mul_sum]
  exact Finset.sum_congr rfl fun δ _ => (mul_assoc _ _ _).symm

omit hG in
/-- A matrix of polynomial growth on a decaying vector. -/
theorem gg_vg {A : α → α → T3} (hA : GG w w A) {y : α → T3} (hy : Vd w y) : Vg w (mv A y) := by
  have u1 : IsWt fun _ : Unit => (1 : ℝ) := ⟨fun _ => le_rfl, Summable.of_finite⟩
  have hB : DD w (fun _ : Unit => (1 : ℝ)) fun k _ => y k := fun K => by
    obtain ⟨C, hC, h⟩ := hy K
    exact ⟨C, hC, fun a _ => by rw [one_pow, mul_one]; exact h a⟩
  exact ((hA.mm_dd hw hw u1 hB).gg u1 hw).col u1 ()

omit hG in
/-- The pairing of combinations. -/
theorem pr_cmb2 {A : α → α → T3} (hA : GG w w A) {y : C → α → T3} {x : D → α → T3} (hy : ∀ γ, Vd w (y γ)) (hx : ∀ γ, Vd w (x γ)) :
    pr (mv A (cmb c y)) (cmb d x) = ∑ p : C × D, c p.1 * d p.2 * pr (mv A (y p.1)) (x p.2) := by
  have e1 : mv A (cmb c y) = cmb c fun γ => mv A (y γ) := funext fun a => mv_cmb fun γ => sm_vg_vd hw (hA.row hw a) (hy γ)
  have s := fun γ => gg_vg hw hA (hy γ)
  rw [e1, Fintype.sum_prod_type]
  refine (mv_cmbA (A := fun γ (_ : Unit) => mv A (y γ)) (a := ()) fun γ => sm_vg_vd hw (s γ) (Vd.cmb hx hw)).trans ?_
  refine Finset.sum_congr rfl fun γ _ => ?_
  refine (congrArg (c γ * ·) (mv_cmb (A := fun (_ : Unit) => mv A (y γ)) (a := ()) fun δ => sm_vg_vd hw (s γ) (hx δ))).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun δ _ => (mul_assoc _ _ _).symm

end Cm

/-! ## The traces of combinations -/

section Tt

variable {F Gp Ff C D : Type} [Fintype C] [Fintype D] {v : VD F Gp} {f : Ff → F} {int : Gp → Prop}

/-- The traces of the second derivative in the tree gauge. -/
def Tt (v : VD F Gp) (f : Ff → F) (G : Ff → Ff → T3) (x y z : F → T3) : T3 :=
  tr (mm G (rF f fun a b => Vx v x y a b + Sx v z a b)) - tr (mm (mm (mm G (rF f (Sx v y))) G) (rF f (Sx v x)))

variable (h : Loc v f int) {c : C → T3} {d : D → T3} {G : Ff → Ff → T3} (hG : LL (fun a => v.wF (f a)) (fun a => v.wF (f a)) G)

include h

theorem Sx_cm {y : C → F → T3} (hy : ∀ γ, Vd v.wF (y γ)) : rF f (Sx v (cmb c y)) = cmM c fun γ => rF f (Sx v (y γ)) :=
  funext fun a => funext fun b => cx_cmb fun γ => cx_sm h.ok.hF (hy γ) h.okb.S_ud (f a) (f b)

theorem Vx_cm {x : D → F → T3} {y : C → F → T3} (hx : ∀ γ, Vd v.wF (x γ)) (hy : ∀ γ, Vd v.wF (y γ)) (a b : F) :
    Vx v (cmb d x) (cmb c y) a b = ∑ p : C × D, c p.1 * d p.2 * Vx v (x p.2) (y p.1) a b := by
  have e : ox (cmb d x) (cmb c y) = cmb (fun p : C × D => c p.1 * d p.2) fun p => ox (x p.2) (y p.1) := funext fun q => by
    unfold ox cmb
    rw [Finset.sum_mul_sum, Finset.sum_comm, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => by ring
  unfold Vx
  rw [e]
  exact cx_cmb fun p => cx_sm h.FF (ox_vd h.ok.hF (hx p.2) (hy p.1)) h.okb.V_ud a b

include hG

theorem S_cmb {y : C → F → T3} (hy : ∀ γ, Vd v.wF (y γ)) : tr (mm G (rF f (Sx v (cmb c y)))) = ∑ γ, c γ * tr (mm G (rF f (Sx v (y γ)))) := by
  rw [Sx_cm h hy]
  exact tr_one h.wFf hG fun γ => h.dF (h.S_dd (hy γ))

theorem Tt_cmb {x : D → F → T3} {y : C → F → T3} {z : C × D → F → T3} (hx : ∀ γ, Vd v.wF (x γ)) (hy : ∀ γ, Vd v.wF (y γ))
    (hz : ∀ p, Vd v.wF (z p)) : Tt v f G (cmb d x) (cmb c y) (cmb (fun p : C × D => c p.1 * d p.2) z) =
      ∑ p : C × D, c p.1 * d p.2 * Tt v f G (x p.2) (y p.1) (z p) := by
  have e1 : (rF f fun a b => Vx v (cmb d x) (cmb c y) a b + Sx v (cmb (fun p : C × D => c p.1 * d p.2) z) a b) =
      cmM (fun p : C × D => c p.1 * d p.2) fun p => rF f fun a b => Vx v (x p.2) (y p.1) a b + Sx v (z p) a b := funext fun a => funext fun b => by
    show Vx v _ _ (f a) (f b) + Sx v _ (f a) (f b) = _
    rw [Vx_cm h hx hy, show Sx v (cmb (fun p : C × D => c p.1 * d p.2) z) (f a) (f b) = _ from
      cx_cmb fun p => cx_sm h.ok.hF (hz p) h.okb.S_ud (f a) (f b), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => (mul_add _ _ _).symm
  unfold Tt
  rw [e1, Sx_cm h hx, Sx_cm h hy, tr_one h.wFf hG fun p => h.dF (h.VS_dd (hx p.2) (hy p.1) (hz p)),
    tr_two h.wFf hG (fun γ => h.dF (h.S_dd (hy γ))) fun γ => h.dF (h.S_dd (hx γ)), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => (mul_sub _ _ _).symm

theorem Tt_add {x y z : F → T3} (hx : Vd v.wF x) (hy : Vd v.wF y) (hz : Vd v.wF z) : Tt v f G x y z =
    tr (mm G (rF f (Vx v y x))) - tr (mm (mm (mm G (rF f (Sx v y))) G) (rF f (Sx v x))) + tr (mm G (rF f (Sx v z))) := by
  have hw := h.wFf
  have e : (rF f fun a b => Vx v x y a b + Sx v z a b) = fun a b => rF f (Vx v y x) a b + rF f (Sx v z) a b := by rw [h.Vx_swap x y]; rfl
  have dV := h.dF (h.V_dd hy hx)
  have dS := h.dF (h.S_dd hz)
  unfold Tt
  rw [e, mm_add_right (fun a b => sm_vd_vg hw (hG.row hw a) ((dV.gg hw hw).col hw b)) fun a b => sm_vd_vg hw (hG.row hw a) ((dS.gg hw hw).col hw b),
    tr_add (sm_diag_mm hw hw (hG.gg hw hw) dV) (sm_diag_mm hw hw (hG.gg hw hw) dS)]
  ring

end Tt

/-! ## The energies -/

theorem half_aux (P Q T : T3) : (1 / 2 : ℝ) • (P + Q + (P + Q) + T) = Q + (P + (1 / 2 : ℝ) • T) := by module

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {X : Lie N} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} {W0 : LocalAction N c₀ Cj₀} {W1 : LocalAction N c₁ Cj₁}
  {H : HaarChart N} {Y : FLab N → JLab N → T3} {Z : FLab N → FLab N → JLab N → T3}

/-- The one-loop energies of the limits of the vectors of the tori. -/
structure RawO (K : Construction N ε) (X : Lie N) (W0 : LocalAction N c₀ Cj₀) (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N) (a₁ : ℝ)
    (C' : JLab N → JLab N → T3) (Y : FLab N → JLab N → T3) (Z : FLab N → FLab N → JLab N → T3) : Prop where
  o1 : ∀ a, tr (mm C' (cx (Y a) (V3Z K X W0))) = 0
  o2 : ∀ a b, pr (mv (wZ2 K X W1 H) (Y a)) (Y b) + (1 / 2 : ℝ) • (tr (mm C' (cx (ox (Y a) (Y b)) fun p => V4Z K X W0 p.1 p.2)) -
      tr (mm (mm (mm C' (cx (Y a) (V3Z K X W0))) C') (cx (Y b) (V3Z K X W0))) + tr (mm C' (cx (Z a b) (V3Z K X W0)))) =
    (tT fun t => actionDerivZ W1.toLocalTerms (magField X t) (lk ![a, b]) (bs ![a, b])) +
      a₁ • tT fun t => actionDerivZ W0.toLocalTerms (magField X t) (lk ![a, b]) (bs ![a, b])

theorem Zt.rv {R : JLink → LieIdx N → LieIdx N → T3} {x : JLab N → T3} (h : Zt K.b x) : Zt K.b (rv R x) := fun a ha =>
  Finset.sum_eq_zero fun β _ => by rw [h (a.1, β) (onT_at ha rfl), mul_zero]

theorem Zt.cmb {C : Type} [Fintype C] {c : C → T3} {x : C → JLab N → T3} (h : ∀ γ, Zt K.b (x γ)) : Zt K.b (cmb c x) := fun a ha =>
  Finset.sum_eq_zero fun γ _ => by rw [h γ a ha, mul_zero]

theorem yR_zt (h : ∀ a, Zt K.b (Y a)) (a : FLab N) : Zt K.b (yR K X Y a) := Zt.cmb fun _ => (h _).rv

theorem zR_zt (h : ∀ a b, Zt K.b (Z a b)) (a b : FLab N) : Zt K.b (zR K X Z a b) := Zt.cmb fun _ => (h _ _).rv

section Coarse

variable (j : JB K W0 W1 H X)

omit j in
/-- The pairing of the coarse part of `𝒲''` with vectors of given coarse part. -/
theorem pr_coarse {x y : JLab N → T3} {a b : FLab N} (hx : ∀ e, x (cl e) = J1 e b) (hy : ∀ e, y (cl e) = J1 e a) :
    pr (mv (W2C K W0 W1 H X) y) x = (vJS K W0 W1 H X).W2 (cl b) (cl a) := by
  have h1 : ∀ k, (∀ e : FLab N, cl e ≠ k) → k.1.isLeft = true := fun (k : JLab N) hk => by
    rcases k with ⟨k | k, α⟩
    · rfl
    · exact absurd rfl (hk (k, α))
  have J0 : ∀ {e a : FLab N}, e ≠ a → (J1 e a : T3) = 0 := fun h => by rw [J1_eq]; exact if_neg h
  have Jo : ∀ a : FLab N, (J1 a a : T3) = 1 := fun a => by rw [J1_eq]; exact if_pos rfl
  have e1 : ∀ i, mv (W2C K W0 W1 H X) y i = W2C K W0 W1 H X i (cl a) := fun i => by
    refine (tsum_eq_single (cl a) fun k hk => ?_).trans (by rw [hy, Jo, mul_one])
    by_cases q : ∃ e, cl e = k
    · obtain ⟨e, rfl⟩ := q
      rw [hy, J0 fun q => hk (by rw [q]), mul_zero]
    · rw [show W2C K W0 W1 H X i k = 0 from if_pos (.inr (h1 k fun e he => q ⟨e, he⟩)), zero_mul]
  refine (tsum_congr fun i => by rw [e1]).trans ((tsum_eq_single (cl b) fun k hk => ?_).trans ?_)
  · by_cases q : ∃ e, cl e = k
    · obtain ⟨e, rfl⟩ := q
      rw [hx, J0 fun q => hk (by rw [q]), mul_zero]
    · rw [show W2C K W0 W1 H X k (cl a) = 0 from if_pos (.inl (h1 k fun e he => q ⟨e, he⟩)), zero_mul]
  · rw [hx, Jo, mul_one]
    exact if_neg fun q => q.elim (fun q => Bool.false_ne_true q) fun q => Bool.false_ne_true q

include j

/-- The pairing with `𝒲''`. -/
theorem pr_w2 {x y : JLab N → T3} (vx : Vd (wS (jointLinkSites K.b)) x) (vy : Vd (wS (jointLinkSites K.b)) y) {a b : FLab N}
    (hx : ∀ e, x (cl e) = J1 e b) (hy : ∀ e, y (cl e) = J1 e a) :
    pr (mv (vJS K W0 W1 H X).W2 y) x = pr (mv (W2F K W0 W1 H X) y) x + (vJS K W0 W1 H X).W2 (cl a) (cl b) := by
  have hw := wt_jl K (N := N)
  have gW := j.loc.okb.W2_gg
  have gF := (w2f_pg j).gg
  have e : ∀ i, mv (W2C K W0 W1 H X) y i = mv (vJS K W0 W1 H X).W2 y i - mv (W2F K W0 W1 H X) y i := fun i => by
    refine Eq.trans (tsum_congr fun k => ?_) ((sm_vg_vd hw (gW.row hw i) vy).summable.tsum_sub (sm_vg_vd hw (gF.row hw i) vy).summable)
    rw [w2_split j]; ring
  have e2 : pr (mv (W2C K W0 W1 H X) y) x = pr (mv (vJS K W0 W1 H X).W2 y) x - pr (mv (W2F K W0 W1 H X) y) x := by
    refine Eq.trans (tsum_congr fun k => ?_) ((sm_vg_vd hw (gg_vg hw gW vy) vx).summable.tsum_sub (sm_vg_vd hw (gg_vg hw gF vy) vx).summable)
    rw [e, sub_mul]
  rw [j.loc.ok.W2_symm, ← pr_coarse (K := K) hx hy, e2]
  ring

end Coarse

variable {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ} [Nontrivial (CV N)] {a₁ : ℝ} (R : Raw K X W0 Y Z) (j : JB K W0 W1 H X)
  (h0 : IsTreeInv0 K W0 X G0) (O : RawO K X W0 W1 H a₁ (rm K X (tT0 h0)) Y Z)

include R j O

/-- **The first one-loop energy.** -/
theorem w1_raw (hI : M2.Image.Stmt N ε K) (hX : ‖X‖ = 1) (a : FLab N) :
    (1 / 2 : ℝ) • E1 (vJS K W0 W1 H X) fl (inn K.b) (tG h0) (tM K X) (yR K X Y a) = T3.mk (calWVert W1.toLocalTerms H X ![a]) := by
  obtain ⟨t₀, ht₀, hI⟩ := hI
  rw [E1_tree h0 (yR_zt R.zy a)]
  have e := S_cmb j.loc (lp0 j h0).G_ll (c := cR K X a) fun γ => R.vr j (a.1, γ)
  have z : ∀ γ, tr (mm (tG h0) (rF fl (Sx (vJS K W0 W1 H X) (rv (rT K X) (Y (a.1, γ)))))) = 0 := fun γ =>
    (lt3 j h0 (R.vy _) (R.zy _)).symm.trans (O.o1 _)
  rw [show tr (mm (tG h0) (rF fl (Sx (vJS K W0 W1 H X) (yR K X Y a)))) = 0 from
    e.trans (Finset.sum_eq_zero fun γ _ => by rw [z, mul_zero]), smul_zero]
  exact T3.ext fun n => (calWVert_one W1.toLocalTerms H X ht₀ (fun t ht e Y => (hI X hX t ht).2 _ _ W1 e Y) a n).symm

/-- The one-loop energy of the vectors of the tori. -/
theorem term_two (a b : FLab N) : pr (mv (W2F K W0 W1 H X) (rv (rT K X) (Y a))) (rv (rT K X) (Y b)) +
      (1 / 2 : ℝ) • Tt (vJS K W0 W1 H X) fl (tG h0) (rv (rT K X) (Y b)) (rv (rT K X) (Y a)) (rv (rT K X) (Z a b)) =
    (tT fun t => actionDerivZ W1.toLocalTerms (magField X t) (lk ![a, b]) (bs ![a, b])) +
      a₁ • tT fun t => actionDerivZ W0.toLocalTerms (magField X t) (lk ![a, b]) (bs ![a, b]) := by
  rw [← O.o2 a b, pair_fine j (R.vy b) (R.zy b) (R.vy a) (R.zy a), Tt_add j.loc (lp0 j h0).G_ll (R.vr j b) (R.vr j a) (R.vs j a b),
    lt4 j h0 (R.vy a) (R.zy a) (R.vy b) (R.zy b), lt33 j h0 (R.vy a) (R.zy a) (R.vy b) (R.zy b), lt3 j h0 (R.vz a b) (R.zz a b)]

/-- **The second one-loop energy.** -/
theorem w2_raw (hcy : ∀ a e, Y a (cl e) = if e = a then 1 else 0) (a : Fin 2 → FLab N) :
    (1 / 2 : ℝ) • T2 (vJS K W0 W1 H X) fl (inn K.b) (tG h0) (tM K X) (yR K X Y (a 0)) (yR K X Y (a 1))
      (zG (vJS K W0 W1 H X) fl (tG h0) (yR K X Y (a 0)) (yR K X Y (a 1))) =
    T3.mk (calWVert W1.toLocalTerms H X a) + a₁ • T3.mk (phiVert W0.toLocalTerms X a) := by
  have hw := wt_jl K (N := N)
  have p := lp0 j h0
  have o := fun i => R.yR_on j h0 (a i)
  have oz := R.zR_on2 j h0 (a 0) (a 1)
  have ha : a = ![a 0, a 1] := by funext r; fin_cases r <;> rfl
  rw [j.loc.T2_any p (o 0) (o 1) oz (j.loc.ex2 p (o 0) (o 1)), j.loc.T2_symm p (o 0).vd (o 1).vd oz.vd,
    T2_tree h0 (yR_zt R.zy _) (yR_zt R.zy _) (zR_zt R.zz _ _),
    pr_w2 j (o 1).vd (o 0).vd (yR_co hcy (a 1)) (yR_co hcy (a 0))]
  have e1 := pr_cmb2 hw (w2f_pg j).gg (c := cR K X (a 0)) (d := cR K X (a 1)) (fun γ => R.vr j ((a 0).1, γ)) fun γ => R.vr j ((a 1).1, γ)
  have e2 := Tt_cmb j.loc p.G_ll (c := cR K X (a 0)) (d := cR K X (a 1)) (fun γ => R.vr j ((a 1).1, γ)) (fun γ => R.vr j ((a 0).1, γ))
    fun q => R.vs j ((a 0).1, q.1) ((a 1).1, q.2)
  have e3 : pr (mv (W2F K W0 W1 H X) (yR K X Y (a 0))) (yR K X Y (a 1)) +
      (1 / 2 : ℝ) • Tt (vJS K W0 W1 H X) fl (tG h0) (yR K X Y (a 1)) (yR K X Y (a 0)) (zR K X Z (a 0) (a 1)) =
      T3.mk (phiVert W1.toLocalTerms X a) + a₁ • T3.mk (phiVert W0.toLocalTerms X a) := by
    refine (congrArg₂ (fun u v => u + (1 / 2 : ℝ) • v) e1 e2).trans ?_
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Eq.trans ?_
      (inv_sum (R := fun r => rT K X (.inr (a r).1)) (fun r => rT_orth K X _) (fun β => T3.mk (phiVert W1.toLocalTerms X fun r => ((a r).1, β r)) +
        a₁ • T3.mk (phiVert W0.toLocalTerms X fun r => ((a r).1, β r))) fun r => (a r).2)
    rw [← (finTwoArrowEquiv (LieIdx N)).symm.sum_comp]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Fin.prod_univ_two, ← mul_smul_comm, ← mul_add]
    refine congrArg (_ * ·) ((term_two R j h0 O ((a 0).1, q.1) ((a 1).1, q.2)).trans ?_)
    have e' : ![((a 0).1, q.1), ((a 1).1, q.2)] = fun r => ((a r).1, (finTwoArrowEquiv (LieIdx N)).symm q r) := by funext r; fin_cases r <;> rfl
    rw [e', act_rot W1.toLocalTerms X K, act_rot W0.toLocalTerms X K, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← mul_smul_comm, ← mul_add]
    rfl
  have e4 := cal_split (K := K) (X := X) (W0 := W0) (W1 := W1) (H := H) (a 0) (a 1)
  rw [← ha] at e4
  refine (half_aux _ _ _).trans ?_
  rw [← e4, add_assoc ((vJS K W0 W1 H X).W2 _ _)]
  exact congrArg (_ + ·) e3

end YMFlow.M3.Proofs.Retained
