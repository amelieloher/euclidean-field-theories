module

public import YMFlow.M3.Proofs.Retained.OnS
public import YMFlow.M3.Proofs.Retained.ActF
public import YMFlow.M3.Proofs.Retained.Nrg
public import YMFlow.M3.Proofs.Retained.OnXi

/-!
# x.retained, stage L7: the on-shell system in the rotated coordinates and its energies

`Raw`: the limits of the vectors of the tori with their equations and their two energies. `yR`, `zR`: the rotated vectors, rotated also in the
index. `yR_on`, `zR_on2`, `yR_co`: they are an on-shell system with the coarse part of `Ξ_c`. `yR_e3`, `yR_e4`: their energies are the
vertices of `W_{∞,0}`.
-/

@[expose] public section

noncomputable section

open YMFlow YMFlow.M3 YMFlow.M3.Retained YMFlow.Lib.Ward
open YMFlow.Lib.Critical hiding hJ rJ
open YMFlow.Lib.Graphs (mGT mL CV)
open scoped Classical

namespace YMFlow.M3.Proofs.Retained

open VX

/-- **The inverse of a rotation of all the indices.** -/
theorem inv_sum {C : Type} [Fintype C] [DecidableEq C] {d : ℕ} {R : Fin d → C → C → T3} (hR : ∀ r α β, ∑ γ, R r α γ * R r β γ = if α = β then 1 else 0)
    (P : (Fin d → C) → T3) (α : Fin d → C) :
    ∑ γ : Fin d → C, (∏ r, R r (α r) (γ r)) * ∑ β : Fin d → C, (∏ r, R r (β r) (γ r)) * P β = P α := by
  simp only [Finset.mul_sum, ← mul_assoc, ← Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  have e : ∀ β : Fin d → C, ∑ γ : Fin d → C, (∏ r, R r (α r) (γ r) * R r (β r) (γ r)) * P β = if β = α then P α else 0 := fun β => by
    rw [← Finset.sum_mul]
    have q := Finset.prod_univ_sum (fun _ : Fin d => (Finset.univ : Finset C)) fun r γ => R r (α r) γ * R r (β r) γ
    rw [Fintype.piFinset_univ] at q
    rw [← q]
    simp only [hR]
    split_ifs with h
    · subst h; rw [Finset.prod_eq_one fun r _ => if_pos rfl, one_mul]
    · obtain ⟨r, hr⟩ := Function.ne_iff.1 h
      rw [Finset.prod_eq_zero (Finset.mem_univ r) (if_neg (Ne.symm hr)), zero_mul]
  rw [Finset.sum_congr rfl fun β _ => e β, Finset.sum_ite_eq' Finset.univ α, if_pos (Finset.mem_univ _)]

variable {N : ℕ} {ε : ℝ} (K : Construction N ε) (X : Lie N)

theorem rT_orth (i : JLink) (α β : LieIdx N) : ∑ γ, rT K X i α γ * rT K X i β γ = if α = β then 1 else 0 := by
  refine (Finset.sum_congr rfl fun γ _ => ?_).trans (rot_one X (ang K i) α β)
  exact congrArg₂ (· * ·) (rT_eq K X i α γ) ((show rT K X i β γ = rI K X i γ β from rfl).trans (rI_eq K X i γ β))

/-- The coefficients of the index. -/
def cR (a : FLab N) (γ : LieIdx N) : T3 := rT K X (.inr a.1) a.2 γ

/-- The rotated first-order vectors. -/
def yR (Y : FLab N → JLab N → T3) (a : FLab N) : JLab N → T3 := cmb (cR K X a) fun γ => rv (rT K X) (Y (a.1, γ))

/-- The rotated second-order vectors. -/
def zR (Z : FLab N → FLab N → JLab N → T3) (a b : FLab N) : JLab N → T3 :=
  cmb (fun p : LieIdx N × LieIdx N => cR K X a p.1 * cR K X b p.2) fun p => rv (rT K X) (Z (a.1, p.1) (b.1, p.2))

/-- The limits of the vectors of the tori. -/
structure Raw {c₀ : ℝ} {Cj₀ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀) (Y : FLab N → JLab N → T3) (Z : FLab N → FLab N → JLab N → T3) : Prop where
  vy : ∀ a, Vd (wS (jointLinkSites K.b)) (Y a)
  zy : ∀ a, Zt K.b (Y a)
  cy : ∀ a e, Y a (cl e) = if e = a then 1 else 0
  e1 : ∀ a e α, mv (V2Z K X W0) (Y a) (.inl e, α) = 0
  vz : ∀ a b, Vd (wS (jointLinkSites K.b)) (Z a b)
  zz : ∀ a b, Zt K.b (Z a b)
  cz : ∀ a b f α, Z a b (.inr f, α) = 0
  e2 : ∀ a b e α, mv (cx (Y a) (V3Z K X W0)) (Y b) (.inl e, α) + mv (V2Z K X W0) (Z a b) (.inl e, α) = 0
  n3 : ∀ a : Fin 3 → FLab N, eV (phF K X W0) (fun i => Y (a i)) = tT fun t => actionDerivZ W0.toLocalTerms (magField X t) (lk a) (bs a)
  n4 : ∀ a : Fin 4 → FLab N, (eV (phF K X W0) fun i => Y (a i)) + eV (phF K X W0) ![Z (a 0) (a 1), Y (a 2), Y (a 3)] +
      eV (phF K X W0) ![Y (a 1), Z (a 0) (a 2), Y (a 3)] + eV (phF K X W0) ![Y (a 0), Z (a 1) (a 2), Y (a 3)] =
    tT fun t => actionDerivZ W0.toLocalTerms (magField X t) (lk a) (bs a)

variable {K X} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} {W0 : LocalAction N c₀ Cj₀} {W1 : LocalAction N c₁ Cj₁} {H : HaarChart N}
  {Y : FLab N → JLab N → T3} {Z : FLab N → FLab N → JLab N → T3}

/-- The coarse part of the rotated vectors. -/
theorem yR_co (hcy : ∀ a e, Y a (cl e) = if e = a then 1 else 0) (a e : FLab N) : yR K X Y a (cl e) = J1 e a := by
  show ∑ γ, rT K X (.inr a.1) a.2 γ * ∑ δ, rT K X (.inr e.1) e.2 δ * Y (a.1, γ) (cl (e.1, δ)) = _
  simp only [hcy]
  rw [J1_eq]
  unfold I3
  by_cases h : e.1 = a.1
  · have q : ∀ γ, ∑ δ, rT K X (.inr e.1) e.2 δ * (if ((e.1, δ) : FLab N) = (a.1, γ) then (1 : T3) else 0) = rT K X (.inr a.1) e.2 γ := fun γ => by
      rw [Finset.sum_eq_single γ (fun δ _ hd => by rw [if_neg fun q => hd (Prod.mk.inj q).2, mul_zero]) (by simp), if_pos (by rw [h]), mul_one, h]
    rw [Finset.sum_congr rfl fun γ _ => congrArg (_ * ·) (q γ), rT_orth]
    by_cases h2 : a.2 = e.2
    · rw [if_pos h2, if_pos (Prod.ext h h2.symm)]
    · rw [if_neg h2, if_neg fun q => h2 (by rw [q])]
  · rw [if_neg fun q => h (by rw [q])]
    refine Finset.sum_eq_zero fun γ _ => ?_
    rw [Finset.sum_eq_zero fun δ _ => by rw [if_neg fun q => h (Prod.mk.inj q).1, mul_zero], mul_zero]

theorem yR_same (hcy : ∀ a e, Y a (cl e) = if e = a then 1 else 0) (J : JointData N) (a : FLab N) : SameC fl (xc K X J a) (yR K X Y a) := fun k hk => by
  obtain ⟨e, rfl⟩ := off_cl hk
  rw [yR_co hcy]
  exact (congrFun (congrFun one_J1 e) a).symm

section
variable (j : JB K W0 W1 H X)
include j

theorem eV_mk3 {x : Fin 3 → JLab N → T3} (hx : ∀ r, Vd (wS (jointLinkSites K.b)) (x r)) :
    eV (mkP K X W0) x = V3 (vJS K W0 W1 H X) (x 0) (x 1) (x 2) := phi_V3 K j hx ((pg_mk3 j).sm (wt_jl K) hx)

theorem eV_mk4 {x : Fin 4 → JLab N → T3} (hx : ∀ r, Vd (wS (jointLinkSites K.b)) (x r)) :
    eV (mkP K X W0) x = V4 (vJS K W0 W1 H X) (x 0) (x 1) (x 2) (x 3) := phi_V4 K j hx ((pg_mk4 j).sm (wt_jl K) hx)

/-- The cubic energy of vectors which vanish on the tree. -/
theorem eV_ph3 {x : Fin 3 → JLab N → T3} (hx : ∀ r, Vd (wS (jointLinkSites K.b)) (x r)) (zx : ∀ r, Zt K.b (x r)) :
    eV (phF K X W0) x = V3 (vJS K W0 W1 H X) (rv (rT K X) (x 0)) (rv (rT K X) (x 1)) (rv (rT K X) (x 2)) :=
  (tsum_congr fun i => phF_prod zx i).trans (tree_V3 K j (fun r => rv_vd K X (hx r)) ((pg_tr (pg_mk3 j)).sm (wt_jl K) hx)
    ((pg_mk3 j).sm (wt_jl K) fun r => rv_vd K X (hx r)))

theorem eV_ph4 {x : Fin 4 → JLab N → T3} (hx : ∀ r, Vd (wS (jointLinkSites K.b)) (x r)) (zx : ∀ r, Zt K.b (x r)) :
    eV (phF K X W0) x = V4 (vJS K W0 W1 H X) (rv (rT K X) (x 0)) (rv (rT K X) (x 1)) (rv (rT K X) (x 2)) (rv (rT K X) (x 3)) :=
  (tsum_congr fun i => phF_prod zx i).trans (tree_V4 K j (fun r => rv_vd K X (hx r)) ((pg_tr (pg_mk4 j)).sm (wt_jl K) hx)
    ((pg_mk4 j).sm (wt_jl K) fun r => rv_vd K X (hx r)))

/-- The cubic form on combinations. -/
theorem V3_cmb {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {a : A → T3} {b : B → T3} {c : C → T3} {x : A → JLab N → T3} {y : B → JLab N → T3}
    {z : C → JLab N → T3} (hx : ∀ α, Vd (wS (jointLinkSites K.b)) (x α)) (hy : ∀ α, Vd (wS (jointLinkSites K.b)) (y α))
    (hz : ∀ α, Vd (wS (jointLinkSites K.b)) (z α)) : V3 (vJS K W0 W1 H X) (cmb a x) (cmb b y) (cmb c z) =
      ∑ α, ∑ β, ∑ γ, a α * b β * c γ * V3 (vJS K W0 W1 H X) (x α) (y β) (z γ) := by
  have hw := wt_jl K (N := N)
  have h3 : ∀ {u v w : JLab N → T3}, Vd (wS (jointLinkSites K.b)) u → Vd (wS (jointLinkSites K.b)) v → Vd (wS (jointLinkSites K.b)) w →
      ∀ r, Vd (wS (jointLinkSites K.b)) ((![u, v, w] : Fin 3 → JLab N → T3) r) := fun hu hv hw r => by
    fin_cases r
    · exact hu
    · exact hv
    · exact hw
  refine (eV_mk3 j (h3 (Vd.cmb hx hw) (Vd.cmb hy hw) (Vd.cmb hz hw))).symm.trans ?_
  refine (eV3_cmb fun α β γ => (pg_mk3 j).sm hw (h3 (hx α) (hy β) (hz γ))).trans ?_
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ =>
    congrArg (_ * ·) (eV_mk3 j (h3 (hx α) (hy β) (hz γ)))

end

namespace Raw

variable (R : Raw K X W0 Y Z) (j : JB K W0 W1 H X)

include R j

theorem vr (a : FLab N) : Vd (wS (jointLinkSites K.b)) (rv (rT K X) (Y a)) := by have := j; exact rv_vd K X (R.vy a)

theorem vs (a b : FLab N) : Vd (wS (jointLinkSites K.b)) (rv (rT K X) (Z a b)) := by have := j; exact rv_vd K X (R.vz a b)

/-- **The cubic energy.** -/
theorem e3 (a : Fin 3 → FLab N) : V3 (vJS K W0 W1 H X) (yR K X Y (a 0)) (yR K X Y (a 1)) (yR K X Y (a 2)) = T3.mk (phiVert W0.toLocalTerms X a) := by
  have hw := wt_jl K (N := N)
  refine (eV_mk3 j (x := fun r => yR K X Y (a r)) fun r => Vd.cmb (fun γ => R.vr j _) hw).symm.trans ?_
  refine (eV_cmb (c := fun r => cR K X (a r)) (x := fun r γ => rv (rT K X) (Y ((a r).1, γ))) fun γ => (pg_mk3 j).sm hw fun r => R.vr j _).trans ?_
  refine Eq.trans (Finset.sum_congr rfl fun γ _ => ?_)
    (inv_sum (R := fun r => rT K X (.inr (a r).1)) (fun r => rT_orth K X _) (fun β => T3.mk (phiVert W0.toLocalTerms X fun r => ((a r).1, β r)))
      fun r => (a r).2)
  refine congrArg (_ * ·) ?_
  refine (eV_mk3 j (x := fun r => rv (rT K X) (Y ((a r).1, γ r))) fun r => R.vr j _).trans ?_
  refine (eV_ph3 j (x := fun r => Y ((a r).1, γ r)) (fun r => R.vy _) fun r => R.zy _).symm.trans ((R.n3 fun r => ((a r).1, γ r)).trans ?_)
  exact act_rot W0.toLocalTerms X K fun r => ((a r).1, γ r)

variable [Nontrivial (CV N)] {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ} (h0 : IsTreeInv0 K W0 X G0)

include h0

theorem on (a : FLab N) : On (vJS K W0 W1 H X) fl (rv (rT K X) (Y a)) := on_rot j h0 (R.vy a) (R.zy a) (R.e1 a)

theorem on2 (a b : FLab N) : On2 (vJS K W0 W1 H X) fl (rv (rT K X) (Y a)) (rv (rT K X) (Y b)) (rv (rT K X) (Z a b)) :=
  on2_rot j h0 (R.vy a) (R.zy a) (R.e1 a) (R.vy b) (R.zy b) (R.e1 b) (R.vz a b) (R.zz a b) (R.cz a b) (R.e2 a b)

theorem yR_on (a : FLab N) : On (vJS K W0 W1 H X) fl (yR K X Y a) := On.cmb j.loc fun _ => R.on j h0 _

theorem zR_on2 (a b : FLab N) : On2 (vJS K W0 W1 H X) fl (yR K X Y a) (yR K X Y b) (zR K X Z a b) :=
  On2.cmb j.loc (fun _ => R.vr j _) (fun _ => R.vr j _) fun _ => R.on2 j h0 _ _

/-- The quartic energy before the rotation of the indices. -/
theorem q4 (a : Fin 4 → FLab N) : Q4 (vJS K W0 W1 H X) (rv (rT K X) (Y (a 0))) (rv (rT K X) (Y (a 1))) (rv (rT K X) (Y (a 2))) (rv (rT K X) (Y (a 3)))
    (rv (rT K X) (Z (a 2) (a 3))) (rv (rT K X) (Z (a 1) (a 3))) (rv (rT K X) (Z (a 1) (a 2))) =
      tT fun t => actionDerivZ W0.toLocalTerms (magField X t) (lk a) (bs a) := by
  have h := j.loc
  have v := fun i => R.vr j (a i)
  have o2 := fun i k => R.on2 j h0 (a i) (a k)
  have t : ∀ {x y z : JLab N → T3}, Vd (wS (jointLinkSites K.b)) x → Zt K.b x → Vd (wS (jointLinkSites K.b)) y → Zt K.b y →
      Vd (wS (jointLinkSites K.b)) z → Zt K.b z → eV (phF K X W0) ![x, y, z] =
        V3 (vJS K W0 W1 H X) (rv (rT K X) x) (rv (rT K X) y) (rv (rT K X) z) := fun a1 a2 b1 b2 c1 c2 =>
    eV_ph3 j (fun r => by fin_cases r; exacts [a1, b1, c1]) fun r => by fin_cases r; exacts [a2, b2, c2]
  rw [← R.n4 a, eV_ph4 j (fun r => R.vy (a r)) fun r => R.zy (a r), t (R.vz _ _) (R.zz _ _) (R.vy _) (R.zy _) (R.vy _) (R.zy _),
    t (R.vy _) (R.zy _) (R.vz _ _) (R.zz _ _) (R.vy _) (R.zy _), t (R.vy _) (R.zy _) (R.vz _ _) (R.zz _ _) (R.vy _) (R.zy _)]
  unfold Q4
  rw [h.cross (o2 0 1) (o2 2 3), h.cross (o2 0 2) (o2 1 3), h.V3_rot (v 2) (v 3) (o2 0 1).vd, h.V3_symm (v 1) (v 3) (o2 0 2).vd,
    h.V3_symm (v 0) (v 3) (o2 1 2).vd]

omit [Nontrivial (CV N)] h0 in
/-- The quartic energy of the rotated vectors as a combination. -/
theorem q4_cmb (a : Fin 4 → FLab N) : Q4 (vJS K W0 W1 H X) (yR K X Y (a 0)) (yR K X Y (a 1)) (yR K X Y (a 2)) (yR K X Y (a 3))
    (zR K X Z (a 2) (a 3)) (zR K X Z (a 1) (a 3)) (zR K X Z (a 1) (a 2)) =
      ∑ γ : Fin 4 → LieIdx N, (∏ r, cR K X (a r) (γ r)) * Q4 (vJS K W0 W1 H X) (rv (rT K X) (Y ((a 0).1, γ 0))) (rv (rT K X) (Y ((a 1).1, γ 1)))
        (rv (rT K X) (Y ((a 2).1, γ 2))) (rv (rT K X) (Y ((a 3).1, γ 3))) (rv (rT K X) (Z ((a 2).1, γ 2) ((a 3).1, γ 3)))
        (rv (rT K X) (Z ((a 1).1, γ 1) ((a 3).1, γ 3))) (rv (rT K X) (Z ((a 1).1, γ 1) ((a 2).1, γ 2))) := by
  have hw := wt_jl K (N := N)
  have y' := fun i (γ : LieIdx N) => R.vr j ((a i).1, γ)
  have z' := fun i k (p : LieIdx N × LieIdx N) => R.vs j ((a i).1, p.1) ((a k).1, p.2)
  have e4 := (eV_mk4 j (x := fun r => yR K X Y (a r)) fun r => Vd.cmb (fun γ => R.vr j _) hw).symm.trans
    ((eV_cmb (c := fun r => cR K X (a r)) (x := fun r γ => rv (rT K X) (Y ((a r).1, γ))) fun γ => (pg_mk4 j).sm hw fun r => R.vr j _).trans
      (Finset.sum_congr rfl fun γ _ => congrArg (_ * ·) (eV_mk4 j (x := fun r => rv (rT K X) (Y ((a r).1, γ r))) fun r => R.vr j _)))
  have e1 := V3_cmb j (a := cR K X (a 0)) (b := cR K X (a 1)) (c := fun p : LieIdx N × LieIdx N => cR K X (a 2) p.1 * cR K X (a 3) p.2)
    (y' 0) (y' 1) (z' 2 3)
  have e2 := V3_cmb j (a := cR K X (a 0)) (b := cR K X (a 2)) (c := fun p : LieIdx N × LieIdx N => cR K X (a 1) p.1 * cR K X (a 3) p.2)
    (y' 0) (y' 2) (z' 1 3)
  have e3 := V3_cmb j (a := cR K X (a 0)) (b := cR K X (a 3)) (c := fun p : LieIdx N × LieIdx N => cR K X (a 1) p.1 * cR K X (a 2) p.2)
    (y' 0) (y' 3) (z' 1 2)
  unfold Q4
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) e4 e1) e2) e3).trans ?_
  simp only [mul_add, Finset.sum_add_distrib, Fintype.sum_prod_type]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (_ + ·) ?_) ?_) ?_
  · rw [sum_pi4]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
    rw [Fin.prod_univ_four]
    exact congrArg (· * _) (mul_assoc _ _ _).symm
  · rw [sum_pi4]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
    rw [Fin.prod_univ_four]
    refine congrArg (· * _) ?_
    show cR K X (a 0) α * cR K X (a 2) γ * (cR K X (a 1) β * cR K X (a 3) δ) = cR K X (a 0) α * cR K X (a 1) β * cR K X (a 2) γ * cR K X (a 3) δ
    ring
  · rw [sum_pi4]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun β _ => Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
    rw [Fin.prod_univ_four]
    refine congrArg (· * _) ?_
    show cR K X (a 0) α * cR K X (a 3) δ * (cR K X (a 1) β * cR K X (a 2) γ) = cR K X (a 0) α * cR K X (a 1) β * cR K X (a 2) γ * cR K X (a 3) δ
    ring

/-- **The quartic energy.** -/
theorem e4 (a : Fin 4 → FLab N) : QQ (vJS K W0 W1 H X) fl (mGT h0).m (yR K X Y (a 0)) (yR K X Y (a 1)) (yR K X Y (a 2)) (yR K X Y (a 3)) =
    T3.mk (phiVert W0.toLocalTerms X a) := by
  have o := fun i => R.yR_on j h0 (a i)
  have z := fun i k => R.zR_on2 j h0 (a i) (a k)
  have p := lpT j h0
  refine (j.loc.Q4_z p (o 0) (o 1) (o 2) (o 3) (z 2 3) (z 1 3) (z 1 2) (j.loc.ex2 p (o 2) (o 3)) (j.loc.ex2 p (o 1) (o 3))
    (j.loc.ex2 p (o 1) (o 2))).trans ((R.q4_cmb j a).trans ?_)
  refine Eq.trans (Finset.sum_congr rfl fun γ _ => ?_)
    (inv_sum (R := fun r => rT K X (.inr (a r).1)) (fun r => rT_orth K X _) (fun β => T3.mk (phiVert W0.toLocalTerms X fun r => ((a r).1, β r)))
      fun r => (a r).2)
  refine congrArg (_ * ·) ((R.q4 j h0 fun r => ((a r).1, γ r)).trans ?_)
  exact act_rot W0.toLocalTerms X K fun r => ((a r).1, γ r)

end Raw

end YMFlow.M3.Proofs.Retained
