module

public import YMFlow.M3.Proofs.Retained.RotM
public import YMFlow.M3.Proofs.Retained.ZVert

/-!
# x.retained, stage L6: the vertices at `(Ũ^{(t)}, U^{(t)})` as matrices

The vertices of the joint space with 2, 3, 4 labels grow polynomially (`pg_mk2`, `pg_mk3`, `pg_mk4`), hence also those at `(Ũ^{(t)}, U^{(t)})`
(`pg_tr`). `ph2`, `ph3`, `ph4`: contracted with decaying vectors they are the rotated matrices of the joint space, at labels off the tree.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow YMFlow.M3 YMFlow.Lib.Ward VX
open scoped Classical

/-- Polynomial growth of a vertex. -/
def PG {I : Type} (w : I → ℝ) {d : ℕ} (Φ : (Fin d → I) → T3) : Prop := ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, n3 (Φ i) ≤ C * ∏ r, w (i r) ^ m

theorem PG.sm {I : Type} {w : I → ℝ} (hw : IsWt w) {d : ℕ} {Φ : (Fin d → I) → T3} (h : PG w Φ) {x : Fin d → I → T3} (hx : ∀ r, Vd w (x r)) :
    Sm fun i => Φ i * ∏ r, x r (i r) := by
  obtain ⟨m, C, hC, h1⟩ := h
  exact sm_poly hw hC h1 hx

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} {W0 : LocalAction N c₀ Cj₀} {W1 : LocalAction N c₁ Cj₁}
  {H : HaarChart N} {X : Lie N}

/-- The vertices of the joint space. -/
def mkP (K : Construction N ε) (X : Lie N) (W0 : LocalAction N c₀ Cj₀) {d : ℕ} (i : Fin d → JLab N) : T3 := T3.mk (jointPhiVert K W0 X i)

theorem mkP2 (i : Fin 2 → JLab N) : mkP K X W0 i = (vJS K W0 W1 H X).K (i 0) (i 1) := by
  show _ = T3.mk (jointPhiVert K W0 X ![i 0, i 1])
  unfold mkP; congr 2; funext r; fin_cases r <;> rfl

theorem mkP3 (i : Fin 3 → JLab N) : mkP K X W0 i = (vJS K W0 W1 H X).S (i 0) (i 1) (i 2) := by
  show _ = T3.mk (jointPhiVert K W0 X ![i 0, i 1, i 2])
  unfold mkP; congr 2; funext r; fin_cases r <;> rfl

theorem mkP4 (i : Fin 4 → JLab N) : mkP K X W0 i = (vJS K W0 W1 H X).V4 (i 0) (i 1) (i 2) (i 3) := by
  show _ = T3.mk (jointPhiVert K W0 X ![i 0, i 1, i 2, i 3])
  unfold mkP; congr 2; funext r; fin_cases r <;> rfl

section Growth

variable (j : JB K W0 W1 H X)

include j

theorem pg_mk2 : PG (wS (jointLinkSites K.b)) (mkP K X W0 (d := 2)) := by
  have hw := wt_jl K (N := N)
  obtain ⟨m, C, hC, h⟩ := j.loc.ok.K_ll.1 0
  refine ⟨m, C, hC, fun i => ?_⟩
  have h1 := h (i 0) (i 1)
  rw [pow_zero, mul_one] at h1
  rw [mkP2 (W1 := W1) (H := H), Fin.prod_univ_two]
  exact h1.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (hw.pow_pos _ _).le (hw.one_le_pow _ _)) hC)

theorem pg_mk3 : PG (wS (jointLinkSites K.b)) (mkP K X W0 (d := 3)) := by
  have hw := wt_jl K (N := N)
  obtain ⟨m, C, hC, h⟩ := j.loc.okb.S_ud 0
  refine ⟨m, C, hC, fun i => ?_⟩
  have h1 := h (i 0) (i 1) (i 2)
  rw [pow_zero, pow_zero, mul_one, mul_one] at h1
  rw [mkP3 (W1 := W1) (H := H), Fin.prod_univ_three, mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (hw.pow_pos _ _).le
    (one_le_mul_of_one_le_of_one_le (hw.one_le_pow _ _) (hw.one_le_pow _ _))) hC)

theorem pg_mk4 : PG (wS (jointLinkSites K.b)) (mkP K X W0 (d := 4)) := by
  have hw := wt_jl K (N := N)
  obtain ⟨m, C, hC, h⟩ := j.loc.okb.V_ud 0
  refine ⟨m, C, hC, fun i => ?_⟩
  have h1 := h (i 0, i 1) (i 2) (i 3)
  rw [pow_zero, pow_zero, mul_one, mul_one, mul_pow] at h1
  rw [mkP4 (W1 := W1) (H := H), Fin.prod_univ_four, mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (mul_pos (hw.pow_pos _ _) (hw.pow_pos _ _)).le
    (one_le_mul_of_one_le_of_one_le (hw.one_le_pow _ _) (hw.one_le_pow _ _))) hC)

end Growth

/-- Rotated vertices grow polynomially. -/
theorem pg_rot {d : ℕ} {Φ : (Fin d → JLab N) → T3} (h : PG (wS (jointLinkSites K.b)) Φ) : PG (wS (jointLinkSites K.b)) fun i =>
    ∑ β : Fin d → LieIdx N, (∏ r, rT K X (i r).1 (β r) (i r).2) * Φ fun r => ((i r).1, β r) := by
  obtain ⟨k, C, hC, h⟩ := h
  obtain ⟨D, hD, hR⟩ := rT_le K X
  have hw := wt_jl K (N := N)
  refine ⟨8 + k, ∑ _β : Fin d → LieIdx N, D ^ d * C, Finset.sum_nonneg fun _ _ => by positivity, fun i => ?_⟩
  rw [Finset.sum_mul]
  refine (n3_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
  have h1 : ∏ r, n3 (rT K X (i r).1 (β r) (i r).2) ≤ ∏ r, D * wS (jointLinkSites K.b) (i r) ^ 8 :=
    Finset.prod_le_prod (fun r _ => n3_nonneg _) fun r _ => hR _ _ _
  calc _ ≤ (∏ r, n3 (rT K X (i r).1 (β r) (i r).2)) * n3 (Φ fun r => ((i r).1, β r)) :=
        (n3_mul_le _ _).trans (mul_le_mul_of_nonneg_right (n3_prod _ _) (n3_nonneg _))
    _ ≤ (∏ r, D * wS (jointLinkSites K.b) (i r) ^ 8) * (C * ∏ r, wS (jointLinkSites K.b) (i r) ^ k) :=
        mul_le_mul h1 (h _) (n3_nonneg _) (Finset.prod_nonneg fun r _ => mul_nonneg hD (hw.pow_pos _ _).le)
    _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        simp only [pow_add, Finset.prod_mul_distrib]
        ring

/-- **The vertices at `(Ũ^{(t)}, U^{(t)})` grow polynomially.** -/
theorem pg_tr {m : ℕ} (h : PG (wS (jointLinkSites K.b)) (mkP K X W0 (d := m + 1))) : PG (wS (jointLinkSites K.b)) (phiTr K X W0 (m := m + 1)) := by
  have e : phiTr K X W0 (m := m + 1) = fun i => ∑ β : Fin (m + 1) → LieIdx N, (∏ r, rT K X (i r).1 (β r) (i r).2) *
      mkP K X W0 fun r => ((i r).1, β r) := funext fun i => tree_vertex K X W0 i
  rw [e]
  exact pg_rot h

/-- A label on the tree. -/
def onT (b : ℕ) (a : JLab N) : Prop := ∃ e α, a = (.inl e, α) ∧ inTree b e

/-- Vectors which vanish on the tree. -/
def Zt (b : ℕ) (x : JLab N → T3) : Prop := ∀ a, onT b a → x a = 0

theorem phF_off {d : ℕ} {i : Fin d → JLab N} (h : ∀ r, ¬ onT K.b (i r)) : phF K X W0 i = phiTr K X W0 i :=
  if_neg fun ⟨r, e, α, h1, h2⟩ => h r ⟨e, α, h1, h2⟩

/-- Against vectors which vanish on the tree. -/
theorem phF_prod {d : ℕ} {x : Fin d → JLab N → T3} (hx : ∀ r, Zt K.b (x r)) (i : Fin d → JLab N) :
    phF K X W0 i * ∏ r, x r (i r) = phiTr K X W0 i * ∏ r, x r (i r) := by
  by_cases h : ∃ r, onT K.b (i r)
  · obtain ⟨r, h⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ r) (hx r _ h), mul_zero, mul_zero]
  · rw [phF_off fun r q => h ⟨r, q⟩]

theorem dl_zt {b : ℕ} {a : JLab N} (ha : ¬ onT b a) : Zt b fun i => if i = a then (1 : T3) else 0 := fun c hc => if_neg fun e => ha (by rw [← e]; exact hc)

/-- **The second derivatives.** -/
theorem ph2 {a b : JLab N} (ha : ¬ onT K.b a) (hb : ¬ onT K.b b) : phF K X W0 ![a, b] = rm K X (vJS K W0 W1 H X).K a b := by
  rw [phF_off fun r => by fin_cases r; exacts [ha, hb]]
  refine (tree_vertex K X W0 ![a, b]).trans ?_
  rw [rm_ap, ← (finTwoArrowEquiv (LieIdx N)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Fin.prod_univ_two]
  have e : T3.mk (jointPhiVert K W0 X fun r => ((![a, b] r).1, (finTwoArrowEquiv (LieIdx N)).symm (α, β) r)) =
      (vJS K W0 W1 H X).K (a.1, α) (b.1, β) := mkP2 (W1 := W1) (H := H) _
  rw [e]
  show rT K X a.1 α a.2 * rT K X b.1 β b.2 * _ = _
  ring

variable (j : JB K W0 W1 H X)

include j

/-- **The third derivatives against a vector.** -/
theorem ph3 {x : JLab N → T3} (hx : Vd (wS (jointLinkSites K.b)) x) (zx : Zt K.b x) {a b : JLab N} (ha : ¬ onT K.b a) (hb : ¬ onT K.b b) :
    ∑' k, x k * phF K X W0 ![k, b, a] = rm K X (Sx (vJS K W0 W1 H X) (rv (rT K X) x)) a b := by
  have hw := wt_jl K (N := N)
  set y : Fin 3 → JLab N → T3 := ![x, fun i => if i = b then 1 else 0, fun i => if i = a then 1 else 0]
  have vy : ∀ r, Vd (wS (jointLinkSites K.b)) (y r) := fun r => by fin_cases r; exacts [hx, dl_vd K b, dl_vd K a]
  have zy : ∀ r, Zt K.b (y r) := fun r => by fin_cases r; exacts [zx, dl_zt hb, dl_zt ha]
  have vr : ∀ r, Vd (wS (jointLinkSites K.b)) (rv (rT K X) (y r)) := fun r => rv_vd K X (vy r)
  have e := tree_V3 (K := K) (X := X) (W0 := W0) j (x := y) vr ((pg_tr (pg_mk3 j)).sm hw vy) ((pg_mk3 j).sm hw vr)
  have e1 : ∑' i, phiTr K X W0 i * ∏ r, y r (i r) = ∑' k, x k * phF K X W0 ![k, b, a] := by
    have hi : Function.Injective fun k : JLab N => (![k, b, a] : Fin 3 → JLab N) := fun k k' e => congrFun e 0
    rw [← hi.tsum_eq (f := fun i => phiTr K X W0 i * ∏ r, y r (i r))]
    · refine tsum_congr fun k => ?_
      rw [← phF_prod zy, Fin.prod_univ_three]
      show _ * (x k * (if b = b then 1 else 0) * (if a = a then 1 else 0)) = _
      rw [if_pos rfl, if_pos rfl]; ring
    · intro i hn
      have h1 : i 1 = b := by
        by_contra h
        exact hn ((congrArg (phiTr K X W0 i * ·) (Finset.prod_eq_zero (Finset.mem_univ 1) (if_neg h))).trans (mul_zero _))
      have h2 : i 2 = a := by
        by_contra h
        exact hn ((congrArg (phiTr K X W0 i * ·) (Finset.prod_eq_zero (Finset.mem_univ 2) (if_neg h))).trans (mul_zero _))
      exact ⟨i 0, by funext r; fin_cases r; exacts [rfl, h1.symm, h2.symm]⟩
  rw [← e1, e]
  have r := rk_ll K X
  have lS : LL _ _ (Sx (vJS K W0 W1 H X) (rv (rT K X) x)) := (j.loc.S_dd (vr 0)).ll hw hw
  show pr (mv (Sx (vJS K W0 W1 H X) (rv (rT K X) x)) (rv (rT K X) fun i => if i = b then 1 else 0)) (rv (rT K X) fun i => if i = a then 1 else 0) = _
  rw [← mv_rk K X fun i => if i = b then 1 else 0, ← mv_rk K X fun i => if i = a then 1 else 0,
    pr_mv hw hw (mv_vd hw hw lS (mv_vd hw hw r (dl_vd K b))) (r.gg hw hw) (dl_vd K a), ← mv_mm hw hw hw lS r (dl_vd K b).vg, mv_dl, pr_comm]
  refine (tsum_eq_single a fun c hc => by beta_reduce; rw [if_neg hc, zero_mul]).trans ?_
  beta_reduce
  rw [if_pos rfl, one_mul]
  rfl

/-- **The fourth derivatives against two vectors.** -/
theorem ph4 {x x' : JLab N → T3} (hx : Vd (wS (jointLinkSites K.b)) x) (zx : Zt K.b x) (hx' : Vd (wS (jointLinkSites K.b)) x') (zx' : Zt K.b x')
    {a b : JLab N} (ha : ¬ onT K.b a) (hb : ¬ onT K.b b) :
    ∑' k : JLab N × JLab N, ox x x' k * phF K X W0 ![k.1, k.2, b, a] =
      rm K X (Vx (vJS K W0 W1 H X) (rv (rT K X) x) (rv (rT K X) x')) a b := by
  have hw := wt_jl K (N := N)
  set y : Fin 4 → JLab N → T3 := ![x, x', fun i => if i = b then 1 else 0, fun i => if i = a then 1 else 0]
  have vy : ∀ r, Vd (wS (jointLinkSites K.b)) (y r) := fun r => by fin_cases r; exacts [hx, hx', dl_vd K b, dl_vd K a]
  have zy : ∀ r, Zt K.b (y r) := fun r => by fin_cases r; exacts [zx, zx', dl_zt hb, dl_zt ha]
  have vr : ∀ r, Vd (wS (jointLinkSites K.b)) (rv (rT K X) (y r)) := fun r => rv_vd K X (vy r)
  have e := tree_V4 (K := K) (X := X) (W0 := W0) j (x := y) vr ((pg_tr (pg_mk4 j)).sm hw vy) ((pg_mk4 j).sm hw vr)
  have e1 : ∑' i, phiTr K X W0 i * ∏ r, y r (i r) = ∑' k : JLab N × JLab N, ox x x' k * phF K X W0 ![k.1, k.2, b, a] := by
    have hi : Function.Injective fun k : JLab N × JLab N => (![k.1, k.2, b, a] : Fin 4 → JLab N) := fun k k' e =>
      Prod.ext (congrFun e 0) (congrFun e 1)
    rw [← hi.tsum_eq (f := fun i => phiTr K X W0 i * ∏ r, y r (i r))]
    · refine tsum_congr fun k => ?_
      rw [← phF_prod zy, Fin.prod_univ_four]
      show _ * (x k.1 * x' k.2 * (if b = b then 1 else 0) * (if a = a then 1 else 0)) = _
      rw [if_pos rfl, if_pos rfl]; unfold ox; ring
    · intro i hn
      have h1 : i 2 = b := by
        by_contra h
        exact hn ((congrArg (phiTr K X W0 i * ·) (Finset.prod_eq_zero (Finset.mem_univ 2) (if_neg h))).trans (mul_zero _))
      have h2 : i 3 = a := by
        by_contra h
        exact hn ((congrArg (phiTr K X W0 i * ·) (Finset.prod_eq_zero (Finset.mem_univ 3) (if_neg h))).trans (mul_zero _))
      exact ⟨(i 0, i 1), by funext r; fin_cases r; exacts [rfl, rfl, h1.symm, h2.symm]⟩
  rw [← e1, e]
  have r := rk_ll K X
  have lS : LL _ _ (Vx (vJS K W0 W1 H X) (rv (rT K X) x) (rv (rT K X) x')) := (j.loc.V_dd (vr 0) (vr 1)).ll hw hw
  show pr (mv (Vx (vJS K W0 W1 H X) (rv (rT K X) x) (rv (rT K X) x')) (rv (rT K X) fun i => if i = b then 1 else 0))
    (rv (rT K X) fun i => if i = a then 1 else 0) = _
  rw [← mv_rk K X fun i => if i = b then 1 else 0, ← mv_rk K X fun i => if i = a then 1 else 0,
    pr_mv hw hw (mv_vd hw hw lS (mv_vd hw hw r (dl_vd K b))) (r.gg hw hw) (dl_vd K a), ← mv_mm hw hw hw lS r (dl_vd K b).vg, mv_dl, pr_comm]
  refine (tsum_eq_single a fun c hc => by beta_reduce; rw [if_neg hc, zero_mul]).trans ?_
  beta_reduce
  rw [if_pos rfl, one_mul]
  rfl

end YMFlow.M3.Proofs.Retained
