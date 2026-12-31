module

public import YMFlow.Lib.Ward.Ward12

/-!
# YMFlow.Lib.Ward.RU1

Library subject `Ward`: declarations used by other proofs and the proof declarations
they need, copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Ward.GD` (`GaugeV.h0`, `GaugeV.h1`)
- `YMFlow.M3.Proofs.Ward.GT` (`mkVD_H0`, `mkVD_H1`, `mkVD_ok`)
- `YMFlow.M3.Proofs.Ward.Sp` (`FSp.ok`, `FSp.spOk`)
- `YMFlow.M3.Proofs.Ward.OneS` (`StatEv`, `fsp_one`, `spOk_one`)
- `YMFlow.M3.Proofs.Ward.Tad0` (`statEv_of`)
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius Topology ContDiff
open Filter

namespace YMFlow.Lib.Ward

open YMFlow

section
variable {N : ℕ} {Ix : Type} [DecidableEq Ix]
variable {supp : Pt ℤ → Finset Ix} {v : Ix → GLab N → ℝ → Lie N → Lie N} {h : Ix → ℝ → Lie N → ℝ}
  {Φ W : List (Ix × LieIdx N) → ℝ → ℝ}
variable {wF : Ix × LieIdx N → ℝ} {wG : GLab N → ℝ}

/-- **The divergence at `A = 0`** vanishes. -/
theorem GaugeV.h0 (g : GaugeV supp v h) (φ : GLab N) (t : ℝ) :
    ∑ k ∈ supp φ.1 ×ˢ (Finset.univ : Finset (LieIdx N)), vD1 v k k φ t = 0 := by
  rw [Finset.sum_product]
  refine Finset.sum_eq_zero fun k _ => ?_
  have e := (g.hdiv k φ t).self_of_nhds
  rw [g.hD, zero_apply] at e
  rw [e]
  exact Finset.sum_congr rfl fun γ _ => by unfold vD1; exact if_pos rfl

/-- **The first derivative of the divergence identity at `A = 0`.** -/
theorem GaugeV.h1 (g : GaugeV supp v h) (φ : GLab N) (i : Ix × LieIdx N) (t : ℝ) :
    ∑ k ∈ supp φ.1 ×ˢ (Finset.univ : Finset (LieIdx N)), vH2 h i k t * vD0 v k φ t =
      ∑ k ∈ supp φ.1 ×ˢ (Finset.univ : Finset (LieIdx N)), vD2 v i k k φ t := by
  have e1 : ∑ k ∈ supp φ.1 ×ˢ (Finset.univ : Finset (LieIdx N)), vH2 h i k t * vD0 v k φ t =
      fderiv ℝ (fderiv ℝ (h i.1 t)) 0 (lieBasis N i.2) (v i.1 φ t 0) := by
    refine sum_link (L := fderiv ℝ (fderiv ℝ (h i.1 t)) 0 (lieBasis N i.2)) (g.zero_off i.1 φ t) fun j => ?_
    unfold vD0 vH2
    by_cases e : j.1 = i.1
    · rw [if_pos e, if_pos e.symm, e, mul_comm]
    · rw [if_neg e, if_neg (Ne.symm e), zero_mul]
  have dh : HasFDerivAt (fderiv ℝ (h i.1 t)) (fderiv ℝ (fderiv ℝ (h i.1 t)) 0) 0 :=
    (((g.hsm i.1 t 2).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have a1 := dh.clm_apply (g.df i.1 φ t).self_of_nhds
  have a2 := HasFDerivAt.fun_sum (u := Finset.univ) fun β (_ : β ∈ Finset.univ) =>
    ((innerSL ℝ (lieBasis N β)).hasFDerivAt (x := fderiv ℝ (v i.1 φ t) 0 (lieBasis N β))).comp (0 : Lie N)
      ((g.ddf i.1 φ t).clm_apply (hasFDerivAt_const (lieBasis N β) (0 : Lie N)))
  have a3 := congrArg (fun L => L (lieBasis N i.2)) (a1.unique (a2.congr_of_eventuallyEq (g.hdiv i.1 φ t)))
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    sum_apply, g.hD, zero_apply, zero_add, innerSL_apply_apply, map_zero] at a3
  rw [e1, a3, Finset.sum_product]
  by_cases hs : i.1 ∈ supp φ.1
  · rw [Finset.sum_eq_single i.1]
    · refine Finset.sum_congr rfl fun γ _ => ?_
      unfold vD2; rw [if_pos ⟨rfl, rfl⟩]
    · intro j _ hj
      refine Finset.sum_eq_zero fun γ _ => ?_
      unfold vD2; exact if_neg fun h => hj h.1.symm
    · exact fun h => absurd hs h
  · rw [g.off i.1 φ t hs]
    have : ∑ x ∈ supp φ.1, ∑ y, vD2 v i (x, y) (x, y) φ t = 0 := by
      refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun γ _ => ?_
      unfold vD2; exact if_neg fun h' : i.1 = j ∧ j = j => hs (h'.1.symm ▸ hj)
    rw [this]; simp

theorem mkVD_H0 (g : GaugeV supp v h) (gt : GaugeT v h) (a : ActOk supp v W) (φ : GLab N) :
    ∑ k ∈ (mkVD wF wG supp v h Φ W).supp φ, (mkVD wF wG supp v h Φ W).W1 k * (mkVD wF wG supp v h Φ W).D k φ =
      ∑ k ∈ (mkVD wF wG supp v h Φ W).supp φ, (mkVD wF wG supp v h Φ W).D1 k k φ := by
  have e : ∑ k ∈ (mkVD wF wG supp v h Φ W).supp φ, (mkVD wF wG supp v h Φ W).D1 k k φ = 0 := by
    have e := tT_congr (Eventually.of_forall fun t => g.h0 φ t)
    rw [tT_zero, tT_sum _ _ fun k => gt.c1 k k φ] at e
    exact e
  rw [e]
  exact Finset.sum_eq_zero fun k _ => by rw [mkVD_W1 a, zero_mul]

theorem mkVD_H1 (g : GaugeV supp v h) (gt : GaugeT v h) (a : ActOk supp v W) (φ : GLab N) (i : Ix × LieIdx N) :
    ∑ k ∈ (mkVD wF wG supp v h Φ W).supp φ, ((mkVD wF wG supp v h Φ W).W2 i k * (mkVD wF wG supp v h Φ W).D k φ +
      (mkVD wF wG supp v h Φ W).W1 k * (mkVD wF wG supp v h Φ W).D1 i k φ) =
      ∑ k ∈ (mkVD wF wG supp v h Φ W).supp φ, (mkVD wF wG supp v h Φ W).D2 i k k φ := by
  have e1 : ∀ t, ∑ k ∈ supp φ.1 ×ˢ (Finset.univ : Finset (LieIdx N)),
      ((W [i, k] t + vH2 h i k t) * vD0 v k φ t + W [k] t * vD1 v i k φ t) =
      ∑ k ∈ supp φ.1 ×ˢ (Finset.univ : Finset (LieIdx N)), vD2 v i k k φ t := fun t => by
    rw [← g.h1 φ i t, ← zero_add (∑ k ∈ _, vH2 h i k t * vD0 v k φ t), ← a.s1 g φ i t, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have c0 : ∀ k, ContDiffAt ℝ 2 (fun t => W [i, k] t + vH2 h i k t) 0 := fun k => (a.cd _ _).add (gt.ch i k)
  have c1 : ∀ k, ContDiffAt ℝ 2 (fun t => (W [i, k] t + vH2 h i k t) * vD0 v k φ t) 0 := fun k => (c0 k).mul (gt.c0 k φ)
  have c2 : ∀ k, ContDiffAt ℝ 2 (fun t => W [k] t * vD1 v i k φ t) 0 := fun k => (a.cd _ _).mul (gt.c1 i k φ)
  have e2 := tT_congr (Eventually.of_forall e1)
  rw [tT_sum _ _ fun k => (c1 k).add (c2 k), tT_sum _ _ fun k => gt.c2 i k k φ] at e2
  refine (Finset.sum_congr rfl fun k _ => ?_).trans e2
  rw [tT_add (c1 k) (c2 k), tT_mul (c0 k) (gt.c0 k φ), tT_mul (a.cd _ _) (gt.c1 i k φ)]
  rfl

/-- **The bundle satisfies the identities**, given the bounds. -/
theorem mkVD_ok (g : GaugeV supp v h) (gt : GaugeT v h) (a : ActOk supp v Φ) (b : ActOk supp v W)
    {pF : Ix × LieIdx N → Dir → ℝ} {pG : GLab N → Dir → ℝ} (hF : IsWt wF) (hG : IsWt wG)
    (s : Str (mkVD wF wG supp v h Φ W) pF pG) : (mkVD wF wG supp v h Φ W).Ok where
  hF := hF
  hG := hG
  K_ll := s.K_ll
  K_symm i j := congrArg tT (funext fun t => a.perm (List.Perm.swap j i []) t)
  D_ll := s.D_ll
  S_dd := fun i => s.S_ud.dd hF i
  S_symm i p q := congrArg tT (funext fun t => a.perm (List.Perm.swap p i [q]) t)
  S_symm' i p q := congrArg tT (funext fun t => a.perm ((List.Perm.swap q p []).cons i) t)
  V_dd i j := s.V_ud.dd (hF.prod hF) (i, j)
  V_symm i j p q := congrArg tT (funext fun t => a.perm (((List.Perm.swap q p []).cons j).cons i) t)
  V_symm' i j p q := congrArg tT (funext fun t => a.perm (List.Perm.swap j i [p, q]) t)
  E_dd := fun i => s.E_ud.dd hF i
  B_dd := fun φ => s.B_ud.dd hG φ
  H_dd := fun c => s.H_ud.dd hF c
  D1_dec := s.D1_dec
  E2_dd i j := s.E2_ud.dd (hF.prod hF) (i, j)
  Bi_dd i φ := s.Bi_ud.dd (hF.prod hG) (i, φ)
  DD2_dd k φ := s.DD2_ud.dd (hF.prod hG) (k, φ)
  D2_symm i j k φ := congrArg tT (funext fun t => g.D2_symm i j k φ t)
  W2_symm i j := congrArg tT (funext fun t => congrArg₂ (· + ·) (b.perm (List.Perm.swap j i []) t) (g.H2_symm i j t))
  C_dd := s.CC_dd hG
  D_supp φ k hk := by
    have : k.1 ∉ supp φ.1 := fun h' => hk (Finset.mem_product.2 ⟨h', Finset.mem_univ _⟩)
    exact (congrArg tT (funext fun t => g.off0 this t)).trans tT_zero
  D1_supp φ i k hk := by
    have : k.1 ∉ supp φ.1 := fun h' => hk (Finset.mem_product.2 ⟨h', Finset.mem_univ _⟩)
    exact (congrArg tT (funext fun t => g.off1 i this t)).trans tT_zero
  D2_supp φ i j k hk := by
    have : k.1 ∉ supp φ.1 := fun h' => hk (Finset.mem_product.2 ⟨h', Finset.mem_univ _⟩)
    exact (congrArg tT (funext fun t => g.off2 i j this t)).trans tT_zero
  S2 := mkVD_S2 g gt a
  S3 := mkVD_S3 g gt a
  H0 := mkVD_H0 g gt b
  H1 := mkVD_H1 g gt b
  C0 := mkVD_C0 g gt
  C1 := mkVD_C1 g gt
  trC := mkVD_trC

end

section
variable {N : ℕ} {Ix : Type} [DecidableEq Ix]
variable {X : Lie N} {dF : SiteData Ix} {dG : SiteData (Pt ℤ)} {supp : Pt ℤ → Finset Ix}
  {v : Ix → GLab N → ℝ → Lie N → Lie N} {h : Ix → ℝ → Lie N → ℝ} {Φ W : List (Ix × LieIdx N) → ℝ → ℝ}

theorem FSp.ok (s : FSp X dF dG supp v h Φ W) {C0 : Type} [Finite C0] {c0 : C0 → Ix} (hcel : Cel dF c0) :
    (mkVD (wS dF) (wS dG) supp v h Φ W).Ok := mkVD_ok s.g s.gt s.a s.b s.hF s.hG (s.str hcel)

/-- **The generic result.** -/
theorem FSp.spOk (s : FSp X dF dG supp v h Φ W) {C CG C0 D0 : Type} [Finite C0]
    {S : LoopSpace (Ix × LieIdx N) (Pt ℤ × LieIdx N) C CG} {Kk : TKer N Ix Ix} {D : TKer N Ix (Pt ℤ)}
    {c0 : C0 → Ix} {e : C ≃ C0 × LieIdx N} {d0 : D0 → Pt ℤ} {e' : CG ≃ D0 × LieIdx N}
    (hc : IsCell C0 dF.shift S.cell c0 e) (hd : IsCell D0 dG.shift S.gcell d0 e')
    (hS : VD.ofS S (wS dF) (wS dG) (fun φ => supp φ.1 ×ˢ Finset.univ) cCC = mkVD (wS dF) (wS dG) supp v h Φ W)
    (hK : ∀ n (i j : Ix × LieIdx N), Kk n i.1 j.1 i.2 j.2 = S.phiV 2 ![i, j] n)
    (hD : ∀ n (k : Ix × LieIdx N) (φ : GLab N), D n k.1 φ.1 k.2 φ.2 = S.dV 0 ![] k φ n) :
    SpOk X dF dG S Kk D (fun φ => supp φ.1 ×ˢ Finset.univ) cCC c0 e d0 e' where
  ok := by rw [hS]; exact s.ok hc.cel
  okb := by rw [hS]; exact (s.str hc.cel).okb
  w1 := by
    rw [hS]
    refine ⟨0, 0, le_rfl, fun i => ?_⟩
    rw [mkVD_W1 s.b, n3_zero, zero_mul]
  hK := by funext i j; exact congrArg T3.mk (funext fun n => hK n i j)
  hD := by funext i j; exact congrArg T3.mk (funext fun n => hD n i j)
  sF := s.sF
  sG := s.sG
  cov u := by rw [hS]; exact s.cv.cov s.sF s.sG rfl rfl s.hF s.hG u
  hc := hc
  hd := hd

end

section
variable {N : ℕ} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ}

/-- Stationarity at `U^{(t)}` for small `t`. -/
def StatEv {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (X : Lie N) : Prop := ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (e : Link ℤ) (Y : Lie N),
  HasDerivAt (fun s : ℝ => W.diff (magField X t) (expMul (s • atLink e Y) (magField X t))) 0 0

theorem fsp_one (W0 : LocalTerms N c₀ Cj₀) (W1 : LocalTerms N c₁ Cj₁) (H : HaarChart N) (X : Lie N) (h0 : StatEv W0 X)
    (h1 : StatEv W1 X) : FSp X linkSites ptSites YMFlow.Lib.Misc.sL (vL X) (hL H X) (PhL W0 X) (PhL W1 X) where
  g := gaugeV_one H X
  gt := gaugeT_one H X
  gc := gaugeC_one H X
  a := actOk_one W0 X h0
  b := actOk_one W1 X h1
  ca := actCv_one W0 X
  cb := actCv_one W1 X
  da := actDc_one W0 X
  db := actDc_one W1 X
  sF := sok_link
  sG := sok_pt
  hF := isWt_link
  hG := isWt_pt
  hfin := YMFlow.Lib.Misc.finite_linksAt

theorem spOk_one (W0 : LocalTerms N c₀ Cj₀) (W1 : LocalTerms N c₁ Cj₁) (H : HaarChart N) (X : Lie N) (h0 : StatEv W0 X)
    (h1 : StatEv W1 X) : SpOk X linkSites ptSites (oneLattice W0 W1 H X) (Kker W0 X) (Dker0 X)
      (fun φ => YMFlow.Lib.Misc.sL φ.1 ×ˢ Finset.univ) cCC (fun i => ((0, i) : Link ℤ)) (Equiv.refl _) (fun _ => (0 : Pt ℤ))
      (Equiv.punitProd (LieIdx N)).symm := by
  refine (fsp_one W0 W1 H X h0 h1).spOk cell_one gcell_one (ofS_one W0 W1 H X) (fun n i j => ?_) fun _ _ _ => rfl
  refine (congrFun (Kker_fun W0 X i j) n).trans ?_
  refine congrArg (taylorCoeff n) (funext fun t => ?_)
  exact (PhL_ofFn W0 X ![i, j] t)

theorem statEv_of {c : ℝ} {Cj : ℕ → ℝ} {W : LocalTerms N c Cj} {X : Lie N} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hst : ∀ t, |t| ≤ t₀ → ∀ (e : Link ℤ) (Y : Lie N),
      HasDerivAt (fun s : ℝ => W.diff (magField X t) (expMul (s • atLink e Y) (magField X t))) 0 0) : StatEv W X := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) ht₀] with t ht
  exact hst t (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht; exact ht.le)

end

end YMFlow.Lib.Ward
