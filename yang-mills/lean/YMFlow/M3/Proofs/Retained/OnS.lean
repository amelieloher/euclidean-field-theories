module

public import YMFlow.M3.Proofs.Retained.PhT
public import YMFlow.M3.Proofs.Retained.TreeP
public import YMFlow.M3.Proofs.Retained.Comb
public import YMFlow.M3.Proofs.Retained.MixC
public import YMFlow.M3.Proofs.Retained.LimE

/-!
# x.retained, stage L7: the on-shell equations on the joint space

The limits `y`, `z` of the vectors of the tori satisfy the on-shell equations of the vertices at `(Ũ^{(t)}, U^{(t)})` (`lim_s1`, `lim_s2`).
`on_rot`, `on2_rot`: the rotated vectors are on shell in the joint space, off the tree by the rotation of the vertices, on the tree because both
sides are orthogonal to the gauge directions.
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

/-! ## The limits of the vertices -/

section Def

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (X : Lie N) (W0 : LocalAction N c Cj)

/-- The limits of `V2t`, `V3t`, `V4t`. -/
def V2Z (b a : JLab N) : T3 := phF K X W0 fun r => ![b, a] (Equiv.swap 0 1 r)

def V3Z (i a b : JLab N) : T3 := phF K X W0 fun r => ![i, a, b] (Equiv.swap 1 2 r)

def V4Z (i j a b : JLab N) : T3 := phF K X W0 fun r => ![i, j, a, b] (Equiv.swap 2 3 r)

theorem V2Z_eq (b a : JLab N) : V2Z K X W0 b a = phF K X W0 ![a, b] :=
  congrArg (phF K X W0) (by funext r; fin_cases r <;> rfl)

theorem V3Z_eq (i a b : JLab N) : V3Z K X W0 i a b = phF K X W0 ![i, b, a] := congrArg (phF K X W0) (swap3 i a b)

theorem V4Z_eq (i j a b : JLab N) : V4Z K X W0 i j a b = phF K X W0 ![i, j, b, a] := congrArg (phF K X W0) (swap4 i j a b)

theorem rm_symm {A : JLab N → JLab N → T3} (hA : ∀ a b, A a b = A b a) (a b : JLab N) : rm K X A a b = rm K X A b a := by
  rw [rm_ap, rm_ap]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by rw [hA]; ring

end Def

/-! ## The equations on the lattice -/

section Lim

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {K : Construction N ε} {W : Fin 3 → LocalAction N c Cj} {Lc : ℕ → ℕ+} {H : HaarChart N}
  {cc : ∀ m, Field (Torus (Lc m)) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide (Lc m)) × LieIdx N)}
  {θ : ℕ → ContDiffBump (0 : Lie N)} {R Kc : ∀ m, Set (EuclideanSpace ℝ (FreeT K.b (K.fineSide (Lc m)) × LieIdx N))} {r₀ r₁ ρ₀ lam ρ : ℕ → ℝ}
  {A : ∀ m, Field (Torus (Lc m)) (Lie N)} {hL : Tendsto (fun m => (Lc m : ℕ)) atTop atTop}
  {V2' : JLab N → JLab N → T3} {V3' : JLab N → JLab N → JLab N → T3} {a a' : FLab N} {y y' z : JLab N → T3}

theorem lim_zt {x : ∀ m, ℝ → XT K (Lc m)} {x' : JLab N → T3} (h : VecL (jSys K hL) (fun m => jv fun s => cJ K (Lc m) (x m s)) x') : Zt K.b x' := by
  rintro _ ⟨e, α, rfl, he⟩
  refine tendsto_nhds_unique (h.lim (.inl e, α)) ((tendsto_congr fun m => ?_).2 tendsto_const_nhds)
  exact jv_tree ((tree_pr m e).2 he) α

theorem lim_s1 (T : ∀ m, TorL H K W (θ m) (cc m) (R m) (Kc m) (r₀ m) (r₁ m) (ρ₀ m) (lam m) (ρ m))
    (hV : KerL (jSys K hL) (fun m => V2t K (W 0) (cc m) (A m)) V2')
    (hy : VecL (jSys K hL) (fun m => yJ K (cc m) (A m) (bT Lc a m)) y) (e : Link ℤ) (α : LieIdx N) : mv V2' y (.inl e, α) = 0 :=
  tendsto_nhds_unique ((hV.mv hy).lim (.inl e, α)) ((tendsto_congr fun m => (T m).line_s1 (A m) _ _ α).2 tendsto_const_nhds)

theorem lim_s2 (T : ∀ m, TorL H K W (θ m) (cc m) (R m) (Kc m) (r₀ m) (r₁ m) (ρ₀ m) (lam m) (ρ m))
    (hV : KerL (jSys K hL) (fun m => V2t K (W 0) (cc m) (A m)) V2') (hV3 : V3L (jSys K hL) (fun m => V3t K (W 0) (cc m) (A m)) V3')
    (hy : VecL (jSys K hL) (fun m => yJ K (cc m) (A m) (bT Lc a m)) y) (hy' : VecL (jSys K hL) (fun m => yJ K (cc m) (A m) (bT Lc a' m)) y')
    (hz : VecL (jSys K hL) (fun m => zJ K (cc m) (A m) (bT Lc a m) (bT Lc a' m)) z) (e : Link ℤ) (α : LieIdx N) :
    mv (cx y V3') y' (.inl e, α) + mv V2' z (.inl e, α) = 0 :=
  tendsto_nhds_unique ((((V3L.cx hy hV3).mv hy').lim (.inl e, α)).add ((hV.mv hz).lim (.inl e, α)))
    ((tendsto_congr fun m => (T m).line_s2 (A m) _ _ _ α).2 tendsto_const_nhds)

end Lim

/-! ## The transfer to the joint space -/

section Rot

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} {W0 : LocalAction N c₀ Cj₀} {W1 : LocalAction N c₁ Cj₁}
  {H : HaarChart N} {X : Lie N} {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ} (j : JB K W0 W1 H X) {y y' z : JLab N → T3}

include j

theorem ph_K (vy : Vd (wS (jointLinkSites K.b)) y) (zy : Zt K.b y) {b : JLab N} (hb : ¬ onT K.b b) :
    mv (V2Z K X W0) y b = rv (rI K X) (mv (vJS K W0 W1 H X).K (rv (rT K X) y)) b := by
  refine (tsum_congr fun a => ?_).trans (congrFun (mv_rm K X j.loc.ok.K_ll vy) b)
  by_cases ha : onT K.b a
  · rw [zy a ha, mul_zero, mul_zero]
  · rw [V2Z_eq, ph2 (W1 := W1) (H := H) ha hb, rm_symm K X j.loc.ok.K_symm]

theorem ph_S (vy : Vd (wS (jointLinkSites K.b)) y) (zy : Zt K.b y) (vy' : Vd (wS (jointLinkSites K.b)) y') (zy' : Zt K.b y') {b : JLab N}
    (hb : ¬ onT K.b b) :
    mv (cx y (V3Z K X W0)) y' b = rv (rI K X) (mv (Sx (vJS K W0 W1 H X) (rv (rT K X) y)) (rv (rT K X) y')) b := by
  have hw := wt_jl K (N := N)
  refine (tsum_congr fun a => ?_).trans (congrFun (mv_rm K X ((j.loc.S_dd (rv_vd K X vy)).ll hw hw) vy') b)
  by_cases ha : onT K.b a
  · rw [zy' a ha, mul_zero, mul_zero]
  · refine congrArg (· * _) (Eq.trans (tsum_congr fun k => ?_) (ph3 j vy zy hb ha))
    rw [V3Z_eq]

variable [Nontrivial (CV N)] (h0 : IsTreeInv0 K W0 X G0)

include h0

/-- A vector orthogonal to the gauge directions vanishes if it vanishes off the tree. -/
theorem van_tree {u : FLab N → T3} (hu : Vd (wS (fineLinkSites K.b)) u) (h1 : ∀ b : FLab N, ¬ inTree K.b b.1 → u b = 0)
    (h2 : ∀ ψ : {ψ // inn K.b ψ}, ∑' k, (vJS K W0 W1 H X).D (fl k) ψ.1 * u k = 0) (g : FLab N) : u g = 0 := by
  refine j.loc.vanish (lpT j h0) hu (fun a b => ?_) h2 g
  by_cases hb : inTree K.b b.1
  · rw [gT_sym h0, gT_l h0 hb, zero_mul]
  · rw [h1 b hb, mul_zero]

/-- **The rotated vector is on shell.** -/
theorem on_rot (vy : Vd (wS (jointLinkSites K.b)) y) (zy : Zt K.b y) (e1 : ∀ e α, mv (V2Z K X W0) y (.inl e, α) = 0) :
    On (vJS K W0 W1 H X) fl (rv (rT K X) y) := by
  have hw := wt_jl K (N := N)
  have v := rv_vd K X vy
  refine ⟨v, van_tree j h0 (u := fun g => mv (vJS K W0 W1 H X).K (rv (rT K X) y) (fl g)) (j.loc.vd_res (mv_vd hw hw j.loc.ok.K_ll v))
    (fun b hb => ?_) fun ψ => j.loc.D_K j.kd v ψ⟩
  refine rI_zero K X (s := .inl b.1) (fun α => ?_) b.2
  rw [← ph_K j vy zy (b := (.inl b.1, α)) fun ⟨e, β, q, r⟩ => hb (by rw [Sum.inl_injective (Prod.mk.inj q).1]; exact r)]
  exact e1 _ _

/-- **The rotated second-order vector.** -/
theorem on2_rot (vy : Vd (wS (jointLinkSites K.b)) y) (zy : Zt K.b y) (e1 : ∀ e α, mv (V2Z K X W0) y (.inl e, α) = 0)
    (vy' : Vd (wS (jointLinkSites K.b)) y') (zy' : Zt K.b y') (e1' : ∀ e α, mv (V2Z K X W0) y' (.inl e, α) = 0)
    (vz : Vd (wS (jointLinkSites K.b)) z) (zz : Zt K.b z) (cz : ∀ f α, z (.inr f, α) = 0)
    (e2 : ∀ e α, mv (cx y (V3Z K X W0)) y' (.inl e, α) + mv (V2Z K X W0) z (.inl e, α) = 0) :
    On2 (vJS K W0 W1 H X) fl (rv (rT K X) y) (rv (rT K X) y') (rv (rT K X) z) := by
  have hw := wt_jl K (N := N)
  have o := on_rot j h0 vy zy e1
  have o' := on_rot j h0 vy' zy' e1'
  have v := rv_vd K X vz
  have vS := mv_vd hw hw ((j.loc.S_dd o.vd).ll hw hw) o'.vd
  have vK := mv_vd hw hw j.loc.ok.K_ll v
  refine ⟨v, fun k hk => ?_, fun g => (add_comm _ _).trans (van_tree j h0 (u := fun g => mv (Sx (vJS K W0 W1 H X) (rv (rT K X) y)) (rv (rT K X) y') (fl g) +
    mv (vJS K W0 W1 H X).K (rv (rT K X) z) (fl g)) (j.loc.vd_res (Vd.add hw vS vK)) (fun b hb => ?_) (fun ψ => ?_) g)⟩
  · obtain ⟨e | f, α⟩ := k
    · exact absurd rfl (hk (e, α))
    · exact Finset.sum_eq_zero fun β _ => by rw [cz f β, mul_zero]
  · refine rI_zero K X (u := fun i => mv (Sx (vJS K W0 W1 H X) (rv (rT K X) y)) (rv (rT K X) y') i + mv (vJS K W0 W1 H X).K (rv (rT K X) z) i)
      (s := .inl b.1) (fun α => ?_) b.2
    have hb' : ¬ onT K.b (Sum.inl b.1, α) := fun ⟨e, β, q, r⟩ => hb (by rw [Sum.inl_injective (Prod.mk.inj q).1]; exact r)
    refine Eq.trans ?_ (e2 b.1 α)
    rw [ph_K j vz zz hb', ph_S j vy zy vy' zy' hb']
    unfold rv
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun β _ => mul_add _ _ _
  · have hG := j.loc.ok.hG
    have s : ∀ {u : JLab N → T3}, Vd (wS (jointLinkSites K.b)) u → Sm fun k : FLab N => (vJS K W0 W1 H X).D (fl k) ψ.1 * u (fl k) := fun {u} hu =>
      (sm_vg_vd hw ((j.loc.ok.D_ll.tp.gg hG hw).row hG ψ.1) hu).comp_inj j.loc.inj
    have t : ∑' k : FLab N, (vJS K W0 W1 H X).D (fl k) ψ.1 * mv (Sx (vJS K W0 W1 H X) (rv (rT K X) y)) (rv (rT K X) y') (fl k) = 0 :=
      (res_sum j.loc.inj (u := fun k => (vJS K W0 W1 H X).D k ψ.1 * mv (Sx (vJS K W0 W1 H X) (rv (rT K X) y)) (rv (rT K X) y') k) fun k hk => by
        rw [j.loc.ok.D_supp ψ.1 k (j.loc.not_supp ψ.2 hk), zero_mul]).trans (j.loc.S_D o.vd o'.vd o.sh o'.sh ψ)
    refine (tsum_congr fun k => mul_add _ _ _).trans ?_
    rw [(s vS).summable.tsum_add (s vK).summable, t, j.loc.D_K j.kd v ψ, add_zero]

end Rot

end YMFlow.M3.Proofs.Retained
