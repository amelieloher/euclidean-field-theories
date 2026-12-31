module

public import YMFlow.M3.Proofs.Retained.WRot
public import YMFlow.M3.Proofs.Retained.PhT
public import YMFlow.M3.Proofs.Retained.Sum4

/-!
# x.retained, stage W2: the pairing of `𝒲''` with rotated vectors

`W2F`, `W2C`: the fine and the coarse part of `𝒲''`. `wZ2`: the second derivatives of `W₁ - log(J/J(0))` at `Ũ^{(t)}` in the coordinates
`exp(A)Ũ^{(t)}` on the links off the tree. `pair_fine`: the pairing of the fine part with rotated vectors is the pairing of `wZ2`.
`cal_split`: the coarse part and the vertex of `W₁` give `𝒲''` of the coarse lattice.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open YMFlow.Lib.Taylor hiding D3
open YMFlow.Lib.Ward hiding Lg_near
open YMFlow.Lib.Critical hiding rJ hJ
open YMFlow.M3.Retained (fl)
open scoped Classical

namespace YMFlow.M3.Proofs.Retained

open VX

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {X : Lie N} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} {W0 : LocalAction N c₀ Cj₀} {W1 : LocalAction N c₁ Cj₁}
  {H : HaarChart N}

/-- The second derivatives of `-log(J/J(0))`. -/
def haT (H : HaarChart N) (a b : FLab N) : T3 := T3.mk fun n => haarZ H n ![a, b]

theorem haT_eq (a b : FLab N) : haT H a b = tT fun _ => dirDeriv (negLogHaarZ H) 0 (lk ![a, b]) (bs ![a, b]) := by
  refine T3.ext fun n => ?_
  rw [tT_apply, YMFlow.Lib.Misc.tc_const]
  rfl

/-- `𝒲''` is a sum. -/
theorem w2_eq (i j : JLab N) : (vJS K W0 W1 H X).W2 i j =
    tT (YMFlow.Lib.Ward.emb (PhL W1.toLocalTerms (fineX K.b X)) [i, j]) + tT (vH2 (hJ H K.b X) i j) := by
  refine (w2_joint K W1 H X i j).trans ?_
  exact tT_add (emb_cd W1.toLocalTerms (fineX K.b X) ![i, j]) ((gaugeT_joint H K.b X).ch i j)

theorem w2_fc (a b : FLab N) : (vJS K W0 W1 H X).W2 (fl a) (cl b) = 0 := by
  rw [w2_eq]
  have e1 : YMFlow.Lib.Ward.emb (PhL W1.toLocalTerms (fineX K.b X)) [fl a, cl b] = fun _ => 0 := funext fun t => emb_not (fun h => Bool.false_ne_true (h (cl b) (by simp))) t
  have e2 : vH2 (hJ H K.b X) (fl a) (cl b) = fun _ => 0 := funext fun t => if_neg Sum.inl_ne_inr
  rw [e1, e2, tT_const, zero_smul, add_zero]

theorem w2_cc (a b : FLab N) : (vJS K W0 W1 H X).W2 (cl a) (cl b) = tT (vH2 (hL H X) a b) := by
  rw [w2_eq]
  have e1 : YMFlow.Lib.Ward.emb (PhL W1.toLocalTerms (fineX K.b X)) [cl a, cl b] = fun _ => 0 := funext fun t => emb_not (fun h => Bool.false_ne_true (h (cl b) (by simp))) t
  have e2 : vH2 (hJ H K.b X) (cl a) (cl b) = vH2 (hL H X) a b := funext fun t => by simp [vH2, hJ, cl]
  rw [e1, e2, tT_const, zero_smul, zero_add]

theorem w2_ff (a b : FLab N) : (vJS K W0 W1 H X).W2 (fl a) (fl b) =
    T3.mk (phiVert W1.toLocalTerms (fineX K.b X) ![a, b]) + tT (vH2 (hL H (fineX K.b X)) a b) := by
  rw [w2_eq]
  have e1 : YMFlow.Lib.Ward.emb (PhL W1.toLocalTerms (fineX K.b X)) [fl a, fl b] = PhL W1.toLocalTerms (fineX K.b X) (List.ofFn ![a, b]) := funext fun t => by
    unfold YMFlow.Lib.Ward.emb
    have h : AllL [fl a, fl b] := fun i hi => by
      rcases List.mem_pair.1 hi with rfl | rfl <;> rfl
    rw [if_pos h]
    rfl
  have e2 : vH2 (hJ H K.b X) (fl a) (fl b) = vH2 (hL H (fineX K.b X)) a b := funext fun t => by simp [vH2, hJ, fl]
  rw [e1, e2, phiV_one]

/-- **The coarse part and the vertex of `W₁`.** -/
theorem cal_split (a b : FLab N) : (vJS K W0 W1 H X).W2 (cl a) (cl b) + T3.mk (phiVert W1.toLocalTerms X ![a, b]) =
    T3.mk (calWVert W1.toLocalTerms H X ![a, b]) := by
  rw [w2_cc, add_comm]
  have h1 : ContDiff ℝ 2 fun t => transDerivW W1.toLocalTerms X t (fun m => (![a, b] m).1) fun m => lieBasis N (![a, b] m).2 := by
    exact_mod_cast contDiff_transDerivW W1.toLocalTerms X (fun m => (![a, b] m).1) (fun m => lieBasis N (![a, b] m).2) 2
  refine (tT_add h1.contDiffAt ((gaugeT_one H X).ch a b)).symm.trans ?_
  refine congrArg tT (funext fun t => ?_)
  rw [← haar_one]

/-- The second derivatives at `Ũ^{(t)}` of `W₁ - log(J/J(0))`, off the tree. -/
def wZ2 (K : Construction N ε) (X : Lie N) (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N) : JLab N → JLab N → T3
  | (.inl e, α), (.inl e', α') => if inTree K.b e ∨ inTree K.b e' then 0 else
      (tT fun t => actionDerivZ W1.toLocalTerms (magTilde K.b X t) (lk ![(e, α), (e', α')]) (bs ![(e, α), (e', α')])) + haT H (e, α) (e', α')
  | _, _ => 0

/-- **The fine part with rotated slots.** -/
theorem w2_rot (a b : FLab N) : ∑ α, rT K X (.inl a.1) α a.2 * ∑ β, (vJS K W0 W1 H X).W2 (fl (a.1, α)) (fl (b.1, β)) * rT K X (.inl b.1) β b.2 =
    (tT fun t => actionDerivZ W1.toLocalTerms (magTilde K.b X t) (lk ![a, b]) (bs ![a, b])) + haT H a b := by
  have h1 := act_frot K X W1.toLocalTerms ![a, b]
  have h2 : haT H a b = ∑ α, rT K X (.inl a.1) α a.2 * ∑ β, tT (vH2 (hL H (fineX K.b X)) (a.1, α) (b.1, β)) * rT K X (.inl b.1) β b.2 := by
    rw [haT_eq, ← funext (f := fun t => ∑ α, rJ K X t (.inl a.1) α a.2 * ∑ β, vH2 (hL H (fineX K.b X)) (a.1, α) (b.1, β) t * rJ K X t (.inl b.1) β b.2)
      fun t => haar_pt K X H t a b]
    have s1 : ∀ α β, ContDiffAt ℝ 2 (fun t => vH2 (hL H (fineX K.b X)) (a.1, α) (b.1, β) t * rJ K X t (.inl b.1) β b.2) 0 := fun α β =>
      ((gaugeT_one H (fineX K.b X)).ch _ _).mul (rJ_smooth K X _ _ _).contDiffAt
    rw [tT_sum _ _ fun α => (rJ_smooth K X _ _ _).contDiffAt.mul (ContDiffAt.sum fun β _ => s1 α β)]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [tT_mul (rJ_smooth K X _ _ _).contDiffAt (ContDiffAt.sum fun β _ => s1 α β), tT_sum _ _ fun β => s1 α β]
    refine congrArg _ (Finset.sum_congr rfl fun β _ => ?_)
    rw [tT_mul ((gaugeT_one H (fineX K.b X)).ch _ _) (rJ_smooth K X _ _ _).contDiffAt]
    rfl
  rw [h1, h2, ← (finTwoArrowEquiv (LieIdx N)).symm.sum_comp, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  have e : ∀ β, (vJS K W0 W1 H X).W2 (fl (a.1, α)) (fl (b.1, β)) * rT K X (.inl b.1) β b.2 =
      T3.mk (phiVert W1.toLocalTerms (fineX K.b X) ![(a.1, α), (b.1, β)]) * rT K X (.inl b.1) β b.2 +
        tT (vH2 (hL H (fineX K.b X)) (a.1, α) (b.1, β)) * rT K X (.inl b.1) β b.2 := fun β => by rw [w2_ff, add_mul]
  rw [Finset.sum_congr rfl fun β _ => e β, Finset.sum_add_distrib, mul_add]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  have e' : (fun r => ((![a, b] r).1, (finTwoArrowEquiv (LieIdx N)).symm (α, β) r)) = ![(a.1, α), (b.1, β)] := by
    funext r; fin_cases r <;> rfl
  rw [e', Fin.prod_univ_two]
  show _ = rT K X (.inl a.1) α a.2 * rT K X (.inl b.1) β b.2 * _
  ring

/-! ## The pairing -/

/-- A sum over pairs of labels as a pairing. -/
theorem pr_two {I : Type} {A : I → I → T3} {x : Fin 2 → I → T3} (h : Sm fun i : Fin 2 → I => A (i 0) (i 1) * ∏ r, x r (i r))
    (hr : ∀ a, Sm fun b => A a b * x 1 b) : ∑' i : Fin 2 → I, A (i 0) (i 1) * ∏ r, x r (i r) = pr (mv A (x 1)) (x 0) := by
  obtain ⟨h1, e1⟩ := via (eq2 I) (g := fun p : I × I => A p.1 p.2 * x 1 p.2 * x 0 p.1) h fun i => by
    rw [Fin.prod_univ_two]
    show _ = A (i 0) (i 1) * x 1 (i 1) * x 0 (i 0)
    ring
  rw [e1, h1.tsum_prod]
  exact tsum_congr fun a => mulR (hr a) (x 0 a)

theorem PG.gg {I : Type} {w : I → ℝ} {A : I → I → T3} (h : PG w fun i : Fin 2 → I => A (i 0) (i 1)) : GG w w A := by
  obtain ⟨m, C, hC, h⟩ := h
  refine ⟨m, C, hC, fun a b => (h ![a, b]).trans (le_of_eq ?_)⟩
  rw [Fin.prod_univ_two]; rfl

/-- The fine part of `𝒲''`. -/
def W2F (K : Construction N ε) (W0 : LocalAction N c₀ Cj₀) (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N) (X : Lie N) (a b : JLab N) : T3 :=
  if a.1.isLeft ∧ b.1.isLeft then (vJS K W0 W1 H X).W2 a b else 0

/-- The coarse part of `𝒲''`. -/
def W2C (K : Construction N ε) (W0 : LocalAction N c₀ Cj₀) (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N) (X : Lie N) (a b : JLab N) : T3 :=
  if a.1.isLeft ∨ b.1.isLeft then 0 else (vJS K W0 W1 H X).W2 a b

variable (j : JB K W0 W1 H X)

include j

theorem w2_split (a b : JLab N) : (vJS K W0 W1 H X).W2 a b = W2F K W0 W1 H X a b + W2C K W0 W1 H X a b := by
  obtain ⟨e | f, α⟩ := a <;> obtain ⟨e' | f', α'⟩ := b
  · simp [W2F, W2C]
  · have h : (vJS K W0 W1 H X).W2 (.inl e, α) (.inr f', α') = 0 := w2_fc (e, α) (f', α')
    simp [W2F, W2C, h]
  · have h : (vJS K W0 W1 H X).W2 (.inr f, α) (.inl e', α') = 0 := (j.loc.ok.W2_symm _ _).trans (w2_fc (e', α') (f, α))
    simp [W2F, W2C, h]
  · simp [W2F, W2C]

theorem w2f_pg : PG (wS (jointLinkSites K.b)) fun i : Fin 2 → JLab N => W2F K W0 W1 H X (i 0) (i 1) := by
  have hw := wt_jl K (N := N)
  obtain ⟨m, C, hC, h⟩ := j.loc.okb.W2_gg
  refine ⟨m, C, hC, fun i => ?_⟩
  rw [Fin.prod_univ_two]
  beta_reduce
  unfold W2F
  split_ifs
  · exact h _ _
  · rw [n3_zero]; exact mul_nonneg hC (mul_pos (hw.pow_pos _ _) (hw.pow_pos _ _)).le

omit j in
/-- The fine part with rotated slots, off the tree. -/
theorem wz2_rot {a b : JLab N} (ha : ¬ onT K.b a) (hb : ¬ onT K.b b) : ∑ β : Fin 2 → LieIdx N, (∏ r, rT K X ((![a, b] : Fin 2 → JLab N) r).1 (β r) ((![a, b] : Fin 2 → JLab N) r).2) *
    W2F K W0 W1 H X (a.1, β 0) (b.1, β 1) = wZ2 K X W1 H a b := by
  rw [← (finTwoArrowEquiv (LieIdx N)).symm.sum_comp, Fintype.sum_prod_type]
  obtain ⟨e | f, α⟩ := a <;> obtain ⟨e' | f', α'⟩ := b
  · have h : ¬ (inTree K.b e ∨ inTree K.b e') := fun h => h.elim (fun h => ha ⟨e, α, rfl, h⟩) fun h => hb ⟨e', α', rfl, h⟩
    have h1 : wZ2 K X W1 H (.inl e, α) (.inl e', α') = _ := if_neg h
    rw [h1, ← w2_rot (W0 := W0) (e, α) (e', α')]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ' _ => ?_
    have h2 : W2F K W0 W1 H X (.inl e, γ) (.inl e', γ') = (vJS K W0 W1 H X).W2 (fl (e, γ)) (fl (e', γ')) := if_pos ⟨rfl, rfl⟩
    rw [Fin.prod_univ_two]
    show rT K X (.inl e) γ α * rT K X (.inl e') γ' α' * W2F K W0 W1 H X (.inl e, γ) (.inl e', γ') = _
    rw [h2]; ring
  all_goals exact Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun γ' _ => by simp [W2F]

theorem wz2_pg : PG (wS (jointLinkSites K.b)) fun i : Fin 2 → JLab N => wZ2 K X W1 H (i 0) (i 1) := by
  have hw := wt_jl K (N := N)
  obtain ⟨m, C, hC, h⟩ := pg_rot (K := K) (X := X) (w2f_pg j)
  refine ⟨m, C, hC, fun i => ?_⟩
  have p : 0 ≤ C * ∏ r, wS (jointLinkSites K.b) (i r) ^ m := mul_nonneg hC (Finset.prod_nonneg fun r _ => (hw.pow_pos _ _).le)
  by_cases h0 : onT K.b (i 0)
  · obtain ⟨e, α, q, t⟩ := h0
    have : wZ2 K X W1 H (i 0) (i 1) = 0 := by
      rw [q]
      obtain ⟨e' | f', α'⟩ := i 1
      · exact if_pos (Or.inl t)
      · rfl
    beta_reduce; rw [this, n3_zero]; exact p
  by_cases h1 : onT K.b (i 1)
  · obtain ⟨e, α, q, t⟩ := h1
    have : wZ2 K X W1 H (i 0) (i 1) = 0 := by
      rw [q]
      obtain ⟨e' | f', α'⟩ := i 0
      · exact if_pos (Or.inr t)
      · rfl
    beta_reduce; rw [this, n3_zero]; exact p
  beta_reduce
  rw [← wz2_rot (W0 := W0) h0 h1]
  refine (le_of_eq (congrArg n3 (Finset.sum_congr rfl fun β _ => ?_))).trans (h i)
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  rfl

/-- **The pairing of the fine part of `𝒲''` with rotated vectors.** -/
theorem pair_fine {x y : JLab N → T3} (vx : Vd (wS (jointLinkSites K.b)) x) (zx : Zt K.b x) (vy : Vd (wS (jointLinkSites K.b)) y) (zy : Zt K.b y) :
    pr (mv (W2F K W0 W1 H X) (rv (rT K X) y)) (rv (rT K X) x) = pr (mv (wZ2 K X W1 H) y) x := by
  have hw := wt_jl K (N := N)
  have pg := w2f_pg j
  set z : Fin 2 → JLab N → T3 := ![x, y]
  have vz : ∀ r, Vd (wS (jointLinkSites K.b)) (z r) := fun r => by fin_cases r; exacts [vx, vy]
  have s2 := pg.sm hw (x := fun r => rv (rT K X) (z r)) fun r => rv_vd K X (vz r)
  have s1 := (pg_rot (K := K) (X := X) pg).sm hw vz
  have s3 := (wz2_pg j).sm hw vz
  have e := rot_sum (R := rT K X) (Φ := fun i => W2F K W0 W1 H X (i 0) (i 1)) (fun i => rfl) s1 s2
  have e2 : ∀ i : Fin 2 → JLab N, (∑ β : Fin 2 → LieIdx N, (∏ r, rT K X (i r).1 (β r) (i r).2) *
      W2F K W0 W1 H X ((i 0).1, β 0) ((i 1).1, β 1)) * ∏ r, z r (i r) = wZ2 K X W1 H (i 0) (i 1) * ∏ r, z r (i r) := fun i => by
    by_cases h0 : onT K.b (i 0)
    · rw [Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 2)) (show z 0 (i 0) = 0 from zx _ h0), mul_zero, mul_zero]
    by_cases h1 : onT K.b (i 1)
    · rw [Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 2)) (show z 1 (i 1) = 0 from zy _ h1), mul_zero, mul_zero]
    congr 1
    rw [← wz2_rot (W0 := W0) h0 h1]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    rfl
  have r2 := fun a => sm_vg_vd hw (pg.gg.row hw a) (rv_vd K X (vz 1))
  have r3 := fun a => sm_vg_vd hw ((wz2_pg j).gg.row hw a) (vz 1)
  exact (pr_two s2 r2).symm.trans (e.symm.trans ((tsum_congr e2).trans (pr_two s3 r3)))

end YMFlow.M3.Proofs.Retained
