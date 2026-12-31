module

public import YMFlow.M3.Proofs.Graphs.ConvK

/-!
# x.graphs, stage 3k: the orthogonal and the tree gauge are gauge conditions (B:17)
-/

@[expose] public section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow Filter Topology
open scoped Classical ContDiff ENNReal

variable {N : ℕ}

/-! ## The weights on a torus and on `ℤ⁴` -/

variable {b : ℕ} (hb : 0 < b) (Q : ConvD N) (hQ : ∀ m, b ∣ (Q.Ls m : ℕ))

theorem celT_h {L : ℕ+} (hL : b ∣ (L : ℕ)) (x : Pt ℤ) : (celT hb hL).h (proj L x) = (celZ hb).h x := by
  show 2 - (1 / 16 : ℝ) ^ depZ b (liftPt (proj L x)) = 2 - (1 / 16 : ℝ) ^ depZ b x
  rw [depZ_lift hL]

theorem celT_g {L : ℕ+} (hL : b ∣ (L : ℕ)) (x : Pt ℤ) : (celT hb hL).g (proj L x) = (celZ hb).g x := by
  show (2 : ℝ) ^ depZ b (liftPt (proj L x)) = 2 ^ depZ b x
  rw [depZ_lift hL]

theorem celT_wt {L : ℕ+} (hL : b ∣ (L : ℕ)) (x y : Pt ℤ) :
    (celT hb hL).wt (proj L x) (proj L y) = (celZ hb).wt x y := by
  unfold Cel.wt
  rw [celT_h, celT_h]
  simp only [YMFlow.Lib.Critical.inCoarseT_proj hL]

theorem compatO : Compat Q (celZ hb).walkO fun m => (celT hb (hQ m)).walkO where
  hp m μ x := by
    show (celT hb (hQ m)).wt _ (_ + _) = (celZ hb).wt _ _
    rw [← YMFlow.Lib.Misc.proj_unit, ← Lib.Misc.proj_add, celT_wt]
  hm m μ x := by
    show (celT hb (hQ m)).wt _ (_ - _) = (celZ hb).wt _ _
    rw [← YMFlow.Lib.Misc.proj_unit, ← Lib.Misc.proj_sub, celT_wt]
  hq _ := rfl

theorem compatT : Compat Q (celZ hb).walkT fun m => (celT hb (hQ m)).walkT where
  hp _ _ _ := rfl
  hm m μ x := by
    refine ite_cg ?_ rfl
    rw [← YMFlow.Lib.Misc.proj_unit, ← Lib.Misc.proj_sub]
    exact inTreeT_proj (hQ m) _ _
  hq _ := rfl

/-! ## The convergence of the inverses -/

variable [Nontrivial (CV N)] {l : ℕ} (es : Fin l → Link ℤ) (v : Fin l → Lie N)

include v in
theorem conv_invO (φ τ : Pt ℤ × LieIdx N) :
    Tendsto (fun m => dirDeriv (fun A => (celT hb (hQ m)).invO (expMul A (Q.Us m)) (proj (Q.Ls m) φ.1, φ.2)
      (proj (Q.Ls m) τ.1, τ.2)) 0 (fun r => projLink (Q.Ls m) (es r)) v) atTop
      (𝓝 (dirDeriv (fun A => (celZ hb).invO (expMul A Q.U) φ τ) 0 es v)) := by
  refine Q.conv_walk es v (compatO hb Q hQ) (repC N) (src_invO (celZ hb) τ)
    (fun m => src_invO (celT hb (hQ m)) (proj (Q.Ls m) τ.1, τ.2)) (((celZ hb).h φ.1 / 8) • coC φ.2) φ.1
    (ξF := fun _ z => if z = τ.1 then ((celZ hb).h τ.1)⁻¹ • bs τ.2 else 0)
    (ξFs := fun m _ z => if z = proj (Q.Ls m) τ.1 then ((celZ hb).h τ.1)⁻¹ • bs τ.2 else 0)
    (fun A z => (ptX_apply _ _ _).trans (ite_cg Iff.rfl rfl)) (fun m A z => ?_) (fun z => ?_) (fun A => ?_) fun m A => ?_
  · exact (ptX_apply _ _ _).trans (ite_cg Iff.rfl (by rw [celT_h]))
  · refine JC.const (tendsto_const_nhds.congr' ((YMFlow.Lib.Critical.proj_eq_ev Q.hL z τ.1).mono fun m hm => ?_))
    simp only [hm]
  · simp only [Cel.invO, RA_expMul]; rfl
  · simp only [Cel.invO, RA_expMul, celT_h]; rfl

include v in
theorem conv_invT (φ : Pt ℤ × LieIdx N) (τ : Link ℤ × LieIdx N) :
    Tendsto (fun m => dirDeriv (fun A => (celT hb (hQ m)).invT (expMul A (Q.Us m)) (proj (Q.Ls m) φ.1, φ.2)
      (projLink (Q.Ls m) τ.1, τ.2)) 0 (fun r => projLink (Q.Ls m) (es r)) v) atTop
      (𝓝 (dirDeriv (fun A => (celZ hb).invT (expMul A Q.U) φ τ) 0 es v)) := by
  refine Q.conv_walk es v (compatT hb Q hQ) (repC N) (src_invT (celZ hb) le_rfl Q.U τ)
    (fun m => src_invT (celT hb (hQ m)) YMFlow.Lib.Misc.cabs_one_le (Q.Us m) (projLink (Q.Ls m) τ.1, τ.2))
    ((celZ hb).g φ.1 • coC φ.2) φ.1
    (ξF := fun B z => (if z = τ.1.tgt then (1 : ℝ) else 0) •
      (((celZ hb).g τ.1.tgt)⁻¹ • (repC N).Ad (expMul B Q.U τ.1)⁻¹ (bs τ.2)))
    (ξFs := fun m B z => (if z = proj (Q.Ls m) τ.1.tgt then (1 : ℝ) else 0) •
      (((celZ hb).g τ.1.tgt)⁻¹ • (repC N).Ad (expMul B (Q.Us m) (projLink (Q.Ls m) τ.1))⁻¹ (bs τ.2)))
    (fun A z => ?_) (fun m A z => ?_) (fun z => ?_) (fun A => ?_) fun m A => ?_
  · rw [ite_smul, one_smul, zero_smul]
    exact (ptX_apply _ _ _).trans (ite_cg Iff.rfl rfl)
  · rw [ite_smul, one_smul, zero_smul]
    exact (ptX_apply _ _ _).trans (ite_cg (by rw [Lib.Misc.projLink_tgt]) (by simp only [Lib.Misc.projLink_tgt, celT_g]))
  · exact JC.bilin (ContinuousLinearMap.lsmul ℝ ℝ) (JC.const (tendsto_ind (YMFlow.Lib.Critical.proj_eq_ev Q.hL z τ.1.tgt)))
      ((Q.jc_Ad_inv es v (repC N) τ.1).clm (((celZ hb).g τ.1.tgt)⁻¹ • ContinuousLinearMap.apply ℝ (CV N) (bs τ.2)))
  · simp only [Cel.invT, RA_expMul]; rfl
  · simp only [Cel.invT, RA_expMul, celT_g]; rfl

/-! ## The gauge conditions -/

omit [Nontrivial (CV N)] in
theorem pt_proj_iff {L : ℕ+} (τ τ' : Pt ℤ × LieIdx N) : ((proj L τ.1, τ.2) : Pt (Torus L) × LieIdx N) = (proj L τ'.1, τ'.2) ↔
    ∃ w : Pt ℤ, (∀ k, ((L : ℕ) : ℤ) ∣ w k) ∧ τ' = (τ.1 + w, τ.2) := by
  rw [Prod.mk.injEq, proj_eq_iff]
  constructor
  · rintro ⟨⟨w, hw, h1⟩, h2⟩
    exact ⟨w, hw, Prod.ext h1 h2.symm⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨w, hw, rfl⟩, rfl⟩

omit [Nontrivial (CV N)] in
theorem link_proj_iff {L : ℕ+} (τ τ' : Link ℤ × LieIdx N) :
    ((projLink L τ.1, τ.2) : Link (Torus L) × LieIdx N) = (projLink L τ'.1, τ'.2) ↔
    ∃ w : Pt ℤ, (∀ k, ((L : ℕ) : ℤ) ∣ w k) ∧ τ' = ((τ.1.1 + w, τ.1.2), τ.2) := by
  unfold projLink
  rw [Prod.mk.injEq, Prod.mk.injEq, proj_eq_iff]
  constructor
  · rintro ⟨⟨⟨w, hw, h1⟩, h2⟩, h3⟩
    exact ⟨w, hw, Prod.ext (Prod.ext h1 h2.symm) h3.symm⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨⟨w, hw, rfl⟩, rfl⟩, rfl⟩

include hb in
theorem ortho_cond : ∃ (invZ : Field ℤ (SU N) → GLab N → GLab N → ℝ)
    (invT : (L : ℕ+) → Field (Torus L) (SU N) → Pt (Torus L) × LieIdx N → Pt (Torus L) × LieIdx N → ℝ),
    IsGaugeCond b (orthoGauge b invZ invT) := by
  refine ⟨(celZ hb).invO, fun L => if h : b ∣ (L : ℕ) then (celT hb h).invO else fun _ _ _ => 0, 1, ratC (rateO (4 * b)),
    one_pos, ratC_pos (rateO_pos _) (rateO_lt _), condC (rateO (4 * b)) (kM N) (oM N (4 * b)), ortho_repZ b,
    condOn_ortho (celZ hb) sumE_int le_rfl 1, fun L hL => ⟨ortho_repT hL, ?_, fun _ => rfl,
      fun τ => not_congr (YMFlow.Lib.Critical.inCoarseT_proj hL τ.1), fun τ => ⟨(liftPt τ.1, τ.2), ?_⟩, pt_proj_iff⟩, ?_⟩
  · simp only [orthoGauge, dif_pos hL]
    exact condOn_ortho (celT hb hL) (sumE_torus L) YMFlow.Lib.Misc.cabs_one_le 1
  · exact Prod.ext (YMFlow.Lib.Torus.proj_liftPt τ.1) rfl
  · intro U Ls Us _ hLs _ hL hU l es α τ
    let Q : ConvD N := ⟨U, Ls, Us, hL, hU⟩
    refine ⟨fun i => Q.conv_D es _ i τ, fun φ => ?_⟩
    simp only [orthoGauge, dif_pos (hLs _)]
    exact conv_invO hb Q hLs es _ φ τ

include hb in
theorem tree_cond : ∃ (invZ : Field ℤ (SU N) → GLab N → FLab N → ℝ)
    (invT : (L : ℕ+) → Field (Torus L) (SU N) → Pt (Torus L) × LieIdx N → Link (Torus L) × LieIdx N → ℝ),
    IsGaugeCond b (treeGauge b invZ invT) := by
  refine ⟨(celZ hb).invT, fun L => if h : b ∣ (L : ℕ) then (celT hb h).invT else fun _ _ _ => 0, 1, ratC (1 / 2),
    one_pos, ratC_pos (by norm_num) (by norm_num), condC (1 / 2) (kM N) (tM N (4 * b)), tree_repZ hb,
    condOn_tree (celZ hb) sumE_int le_rfl 1 fun _ _ _ => ite_cg Iff.rfl rfl, fun L hL => ⟨tree_repT hb hL, ?_, fun _ => rfl,
      fun τ => inTreeT_proj hL τ.1.1 τ.1.2, fun τ => ⟨((liftPt τ.1.1, τ.1.2), τ.2), ?_⟩, link_proj_iff⟩, ?_⟩
  · simp only [treeGauge, dif_pos hL]
    exact condOn_tree (celT hb hL) (sumE_torus L) YMFlow.Lib.Misc.cabs_one_le 1 fun _ _ _ => ite_cg Iff.rfl rfl
  · exact Prod.ext (Prod.ext (YMFlow.Lib.Torus.proj_liftPt τ.1.1) rfl) rfl
  · intro U Ls Us _ hLs _ hL hU l es α τ
    let Q : ConvD N := ⟨U, Ls, Us, hL, hU⟩
    refine ⟨fun i => ?_, fun φ => ?_⟩
    · refine tendsto_const_nhds.congr' ((YMFlow.Lib.Critical.projLink_eq_ev hL τ.1 i.1).mono fun m hm => ?_)
      have h : ((projLink (Ls m) τ.1, τ.2) : Link (Torus (Ls m)) × LieIdx N) = (projLink (Ls m) i.1, i.2) ↔ τ = i := by
        rw [Prod.mk.injEq, hm, ← Prod.ext_iff]
      simp only [treeGauge, h]
      rfl
    · simp only [treeGauge, dif_pos (hLs _)]
      exact conv_invT hb Q hLs es _ φ τ

end YMFlow.M3.Proofs.Graphs
