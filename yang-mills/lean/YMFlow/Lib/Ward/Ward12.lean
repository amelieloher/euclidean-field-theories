module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.PSeries
public import YMFlow.M3.Statements.Joint
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.Taylor.Taylor06
public import YMFlow.Lib.Taylor.Taylor07
public import YMFlow.Lib.Taylor.Taylor08
public import YMFlow.Lib.Taylor.Taylor14
public import YMFlow.Lib.Taylor.Taylor17
public import YMFlow.Lib.Taylor.Taylor22
public import YMFlow.Lib.Taylor.Taylor25
public import YMFlow.Lib.Taylor.Taylor33
public import YMFlow.Lib.Ward.Ward02
public import YMFlow.Lib.Ward.Ward03
public import YMFlow.Lib.Ward.Ward04
public import YMFlow.Lib.Ward.Ward05
public import YMFlow.Lib.Ward.Ward06
public import YMFlow.Lib.Ward.Ward07
public import YMFlow.Lib.Ward.Ward08
public import YMFlow.Lib.Ward.Ward09
public import YMFlow.Lib.Ward.Ward10
public import YMFlow.Lib.Ward.Ward11

/-!
# YMFlow.Lib.Ward.Ward12

Library subject `Ward`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Ward.OneA`
- `YMFlow.M3.Proofs.Ward.Sp`
- `YMFlow.M3.Proofs.Ward.OneS`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem dd_le_of_mem {p : Pt ℤ × Finset (Link ℤ)} {e f : Link ℤ} (he : e ∈ shiftLinks p.1 p.2) (hf : f ∈ shiftLinks p.1 p.2) :
    dd (midpt e) (midpt f) ≤ (enorm4 (midpt e) + l1L e + 11) * (1 + (dOrigin p.2 : ℝ)) := by
  have h2 := enorm4_midpt_le he hf
  have h3 := YMFlow.Lib.Taylor.enorm4_add_le (midpt e) (-midpt f)
  have h5 := l1L_nonneg e
  have h6 : (0 : ℝ) ≤ dOrigin p.2 := Nat.cast_nonneg _
  have h7 := YMFlow.Lib.Misc.enorm4_nonneg (midpt e)
  rw [YMFlow.Lib.Taylor.enorm4_neg, ← sub_eq_add_neg] at h3
  unfold dd
  nlinarith [mul_nonneg h7 h6, mul_nonneg h5 h6]

/-- The decay for a fixed first label. -/
theorem actDc_one (W : LocalTerms N c Cj) (X : Lie N) : ActDc linkSites (PhL W X) := fun i m K => by
  classical
  set L := enorm4 (midpt i.1) + l1L i.1 + 11
  have hL : 0 ≤ L := by have := l1L_nonneg i.1; have := YMFlow.Lib.Misc.enorm4_nonneg (midpt i.1); positivity
  have hs := (YMFlow.Lib.Taylor.summable_Mv_pow W X (m + 1) i.1 (m * K)).mul_left (L ^ (m * K))
  refine ⟨3 * ((Fintype.card (Fin (m + 1) → LieIdx N) : ℝ) *
    ∑' p, L ^ (m * K) * (YMFlow.Lib.Taylor.Mv W X (m + 1) i.1 p * (1 + (dOrigin p.2 : ℝ)) ^ (m * K))), fun l hl => ?_⟩
  subst hl
  set Q := (l.map fun j => dd (midpt i.1) (midpt j.1)).prod with hQ
  have hQ0 : 0 ≤ Q := List.prod_nonneg fun x hx => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx; linarith [one_le_dd (midpt i.1) (midpt j.1)]
  have hn : ∀ n : Fin 3, |tT (PhL W X (i :: l)) n| ≤ (Fintype.card (Fin (l.length + 1) → LieIdx N) : ℝ) *
      ∑' p, (if YMFlow.Lib.Taylor.AllIn ((i :: l).map dL) p then YMFlow.Lib.Taylor.Mv W X (l.length + 1) i.1 p else 0) := fun n => by
    rw [tT_apply]
    have := abs_tc_vertex_le' W X (dL i) (l.map dL) (fun j => by
      have : ((dL i :: l.map dL).get j) ∈ (i :: l).map dL := List.get_mem _ _
      obtain ⟨q, _, hq⟩ := List.mem_map.1 this
      rw [← hq]; exact (YMFlow.Lib.SUChart.norm_lieBasis _).le) n
    simp only [List.length_cons, List.length_map] at this
    exact this
  have hp : ∀ p, YMFlow.Lib.Taylor.AllIn ((i :: l).map dL) p → Q ^ K ≤ L ^ (l.length * K) * (1 + (dOrigin p.2 : ℝ)) ^ (l.length * K) := fun p hp => by
    have hm : ∀ q ∈ (i :: l).map dL, q.1 ∈ shiftLinks p.1 p.2 := fun q hq => by
      obtain ⟨n, hn⟩ := List.get_of_mem hq; rw [← hn]; exact hp n
    have : Q ≤ (L * (1 + (dOrigin p.2 : ℝ))) ^ l.length := by
      rw [hQ]
      have := List.prod_map_le_prod_map₀ (s := l) (f := fun j => dd (midpt i.1) (midpt j.1))
        (fun _ => L * (1 + (dOrigin p.2 : ℝ))) (fun j _ => by linarith [one_le_dd (midpt i.1) (midpt j.1)]) fun j hj =>
          dd_le_of_mem (hm (dL i) (by simp)) (hm (dL j) (List.mem_map_of_mem (List.mem_cons_of_mem _ hj)))
      simpa using this
    refine (pow_le_pow_left₀ hQ0 this K).trans ?_
    rw [← pow_mul, mul_pow]
  have h0 : ∀ p, 0 ≤ (if YMFlow.Lib.Taylor.AllIn ((i :: l).map dL) p then YMFlow.Lib.Taylor.Mv W X (l.length + 1) i.1 p else 0) := fun p => by
    split_ifs; exacts [YMFlow.Lib.Taylor.Mv_nonneg _ _ _ _ _, le_rfl]
  have hs1 : Summable fun p => (if YMFlow.Lib.Taylor.AllIn ((i :: l).map dL) p then YMFlow.Lib.Taylor.Mv W X (l.length + 1) i.1 p else 0) :=
    Summable.of_nonneg_of_le h0 (fun p => by split_ifs; exacts [le_rfl, YMFlow.Lib.Taylor.Mv_nonneg _ _ _ _ _]) (YMFlow.Lib.Taylor.summable_Mv W X (l.length + 1) i.1)
  show n3 (tT (PhL W X (i :: l))) * Q ^ K ≤ _
  refine (mul_le_mul_of_nonneg_right (n3_le_of _ _ hn) (pow_nonneg hQ0 K)).trans ?_
  rw [mul_assoc, mul_assoc, ← tsum_mul_right]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (by norm_num)
  refine (hs1.mul_right _).tsum_le_tsum (fun p => ?_) hs
  split_ifs with h
  · calc YMFlow.Lib.Taylor.Mv W X (l.length + 1) i.1 p * Q ^ K ≤ YMFlow.Lib.Taylor.Mv W X (l.length + 1) i.1 p *
        (L ^ (l.length * K) * (1 + (dOrigin p.2 : ℝ)) ^ (l.length * K)) := mul_le_mul_of_nonneg_left (hp p h) (YMFlow.Lib.Taylor.Mv_nonneg _ _ _ _ _)
      _ = _ := by ring
  · rw [zero_mul]; have := YMFlow.Lib.Taylor.Mv_nonneg W X (l.length + 1) i.1 p; positivity

theorem cd_matAct_Upsilon (X : Lie N) (x y : Dir → ℝ) (Y : Lie N) (n : ℕ) :
    ContDiff ℝ n fun t => YMFlow.Lib.SUChart.matActLin (Upsilon X t x y) Y := by
  have h1 : ContDiff ℝ n fun t : ℝ => (t, Y) := contDiff_id.prodMk contDiff_const
  have h2 := (contDiff_matAct_Upsilon X x y (n := (n : WithTop ℕ∞))).comp h1
  exact h2

theorem gaugeT_one (H : HaarChart N) (X : Lie N) : GaugeT (vL X) (hL H X) where
  c0 k φ := by
    rw [show vD0 (vL X) k φ = YMFlow.Lib.Taylor.dF X [] k φ from funext fun t => ((gaugeV_one H X).dD0 k φ t).symm.trans (vDl_one X [] k φ t)]
    exact contDiffAt_dF X _ _ _ _
  c1 i k φ := by
    rw [show vD1 (vL X) i k φ = YMFlow.Lib.Taylor.dF X [dL i] k φ from
      funext fun t => ((gaugeV_one H X).dD1 i k φ t).symm.trans (vDl_one X [i] k φ t)]
    exact contDiffAt_dF X _ _ _ _
  c2 i j k φ := by
    rw [show vD2 (vL X) i j k φ = YMFlow.Lib.Taylor.dF X [dL i, dL j] k φ from
      funext fun t => ((gaugeV_one H X).dD2 i j k φ t).symm.trans (vDl_one X [i, j] k φ t)]
    exact contDiffAt_dF X _ _ _ _
  ch i j := by
    unfold vH2
    split_ifs
    · have e : ∀ t, fderiv ℝ (fderiv ℝ (hL H X i.1 t)) 0 (lieBasis N i.2) (lieBasis N j.2) =
          fderiv ℝ (fderiv ℝ (logUpsilonNeg H)) 0 (YMFlow.Lib.SUChart.matActLin (Upsilon X t (ptR i.1.1) (midpt i.1)) (lieBasis N i.2))
            (YMFlow.Lib.SUChart.matActLin (Upsilon X t (ptR i.1.1) (midpt i.1)) (lieBasis N j.2)) := fun t =>
        fderiv2_comp _ (contDiffAt_logUps H 2) (Eventually.of_forall fun _ => rfl) _ _
      simp only [e]
      exact (contDiffAt_const.clm_apply (cd_matAct_Upsilon X _ _ _ 2).contDiffAt).clm_apply
        (cd_matAct_Upsilon X _ _ _ 2).contDiffAt
    · exact contDiffAt_const

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {Ix : Type} [DecidableEq Ix]

/-- The structure constants as elements of `T3`. -/
def cCC (φ ω ψ : GLab N) : T3 := if ω.1 = φ.1 then sC φ ω.2 ψ • (1 : T3) else 0

/-- The data of a space of fields. -/
structure FSp (X : Lie N) (dF : SiteData Ix) (dG : SiteData (Pt ℤ)) (supp : Pt ℤ → Finset Ix)
    (v : Ix → GLab N → ℝ → Lie N → Lie N) (h : Ix → ℝ → Lie N → ℝ) (Φ W : List (Ix × LieIdx N) → ℝ → ℝ) : Prop where
  g : GaugeV supp v h
  gt : GaugeT v h
  gc : GaugeC X dF dG v h
  a : ActOk supp v Φ
  b : ActOk supp v W
  ca : ActCv X dF Φ
  cb : ActCv X dF W
  da : ActDc dF Φ
  db : ActDc dF W
  sF : SOk dF
  sG : SOk dG
  hF : IsWt (wS (N := N) dF)
  hG : IsWt (wS (N := N) dG)
  hfin : ∀ k : Ix, {x | k ∈ supp x}.Finite

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.FSp

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {Ix : Type} [DecidableEq Ix]
variable {X : Lie N} {dF : SiteData Ix} {dG : SiteData (Pt ℤ)} {supp : Pt ℤ → Finset Ix}
  {v : Ix → GLab N → ℝ → Lie N → Lie N} {h : Ix → ℝ → Lie N → ℝ} {Φ W : List (Ix × LieIdx N) → ℝ → ℝ}

theorem cv (s : FSp X dF dG supp v h Φ W) : CvOk X dF dG (mkVD (wS dF) (wS dG) supp v h Φ W) :=
  mkVD_cv s.gc s.g s.gt s.sF s.a s.b s.ca s.cb

theorem str (s : FSp X dF dG supp v h Φ W) {C0 : Type} [Finite C0] {c0 : C0 → Ix} (hcel : Cel dF c0) :
    Str (mkVD (wS dF) (wS dG) supp v h Φ W) (fun p => dF.pos p.1) (fun p => dG.pos p.1) :=
  mkVD_str s.sF s.sG hcel s.g s.hfin s.cv s.b s.da s.db s.gt

end YMFlow.Lib.Ward.FSp

namespace YMFlow.Lib.Ward.IsCell

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {Ix : Type} [DecidableEq Ix]
variable {X : Lie N} {dF : SiteData Ix} {dG : SiteData (Pt ℤ)} {supp : Pt ℤ → Finset Ix}
  {v : Ix → GLab N → ℝ → Lie N → Lie N} {h : Ix → ℝ → Lie N → ℝ} {Φ W : List (Ix × LieIdx N) → ℝ → ℝ}

omit [DecidableEq Ix] in
theorem cel {C C0 : Type} {dS : SiteData Ix} {cell : C → Ix × LieIdx N} {c0 : C0 → Ix} {e : C ≃ C0 × LieIdx N}
    (hc : IsCell C0 dS.shift cell c0 e) : Cel dS c0 := fun s => by
  obtain ⟨p, hp⟩ := hc.bij.2 s; exact ⟨p.1, p.2, hp⟩

end YMFlow.Lib.Ward.IsCell

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {Ix : Type} [DecidableEq Ix]
variable {X : Lie N} {dF : SiteData Ix} {dG : SiteData (Pt ℤ)} {supp : Pt ℤ → Finset Ix}
  {v : Ix → GLab N → ℝ → Lie N → Lie N} {h : Ix → ℝ → Lie N → ℝ} {Φ W : List (Ix × LieIdx N) → ℝ → ℝ}

omit [DecidableEq Ix] in
/-- The bundle of a space is `mkVD` if its vertices are the coefficients of the data. -/
theorem ofS_mk {C CG : Type} {S : LoopSpace (Ix × LieIdx N) (Pt ℤ × LieIdx N) C CG} {wF : Ix × LieIdx N → ℝ} {wG : GLab N → ℝ}
    [DecidableEq Ix] (p2 : ∀ i j, T3.mk (S.phiV 2 ![i, j]) = tT (Φ [i, j]))
    (p3 : ∀ i j k, T3.mk (S.phiV 3 ![i, j, k]) = tT (Φ [i, j, k]))
    (p4 : ∀ i j k l, T3.mk (S.phiV 4 ![i, j, k, l]) = tT (Φ [i, j, k, l]))
    (d0 : ∀ k φ, T3.mk (S.dV 0 ![] k φ) = tT (vD0 v k φ)) (d1 : ∀ i k φ, T3.mk (S.dV 1 ![i] k φ) = tT (vD1 v i k φ))
    (d2 : ∀ i j k φ, T3.mk (S.dV 2 ![i, j] k φ) = tT (vD2 v i j k φ)) (w1 : ∀ i, T3.mk (S.wV 1 ![i]) = tT (W [i]))
    (w2 : ∀ i j, T3.mk (S.wV 2 ![i, j]) = tT fun t => W [i, j] t + vH2 h i j t) :
    VD.ofS S wF wG (fun φ => supp φ.1 ×ˢ Finset.univ) cCC = mkVD wF wG supp v h Φ W := by
  unfold VD.ofS mkVD
  simp only [p2, p3, p4, d0, d1, d2, w1, w2]
  rfl

/-- Two functions which agree on the fields supported on the links of the list have the same derivatives. -/
theorem dD_congr_supp {F G : (Ix → Lie N) → ℝ} (l : List (Ix × Lie N))
    (h : ∀ A : Ix → Lie N, (∀ e, e ∉ l.map Prod.fst → A e = 0) → F A = G A) : YMFlow.Lib.Taylor.dD F 0 l = YMFlow.Lib.Taylor.dD G 0 l := by
  unfold YMFlow.Lib.Taylor.dD
  have e : YMFlow.Lib.Taylor.sliceX F 0 (YMFlow.Lib.Taylor.fieldsL l) = YMFlow.Lib.Taylor.sliceX G 0 (YMFlow.Lib.Taylor.fieldsL l) := funext fun y => h _ fun e he => by
    rw [Pi.add_apply, Finset.sum_apply, Pi.zero_apply, zero_add]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : e ≠ (l.get i).1 := fun q => he (q ▸ List.mem_map_of_mem (List.get_mem l i))
    rw [Pi.smul_apply, YMFlow.Lib.Taylor.fieldsL, YMFlow.Lib.Taylor.atI, Pi.single_eq_of_ne this, smul_zero]
  rw [e]

/-- The second derivative of the sum over the links of the Haar densities. -/
theorem dD_haar (h : Ix → ℝ → Lie N → ℝ) (t : ℝ) (hs : ∀ e, ContDiffAt ℝ 2 (h e t) 0)
    {F : (Ix → Lie N) → ℝ} (i j : Ix × LieIdx N)
    (hF : ∀ A : Ix → Lie N, (∀ e, e ∉ ([i.1, j.1] : List Ix) → A e = 0) → F A = ∑ e ∈ ({i.1, j.1} : Finset Ix), h e t (A e)) :
    YMFlow.Lib.Taylor.dD F 0 [dL i, dL j] = vH2 h i j t := by
  have e0 := dD_congr_supp (F := F) (G := fun A => ∑ e ∈ ({i.1, j.1} : Finset Ix), h e t (A e)) [dL i, dL j] hF
  have e1 := YMFlow.Lib.Taylor.dD_sum ({i.1, j.1} : Finset Ix) (fun e (A : Ix → Lie N) => h e t (A e)) [dL i, dL j] 0
    fun e _ => SmL_link (n := 2) (hs e) e [dL i, dL j]
  rw [e0, e1, Finset.sum_congr rfl fun e _ => dD_link_two e (dL i) (dL j) (hs e)]
  unfold vH2
  by_cases e : i.1 = j.1
  · rw [if_pos e, Finset.sum_eq_single i.1]
    · rw [if_pos ⟨rfl, e.symm⟩]
    · intro b _ hb; rw [if_neg fun q => hb q.1.symm]
    · intro q; simp at q
  · rw [if_neg e]
    exact Finset.sum_eq_zero fun b _ => if_neg fun q => e (q.1.trans q.2.symm)

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ}

theorem enorm4_half (i : Dir) : enorm4 ((1 / 2 : ℝ) • (Pi.single i 1 : Dir → ℝ)) ≤ 1 := by
  refine (enorm4_le_sum_abs _).trans ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
  rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  norm_num

/-- The base point of a link against its midpoint. -/
theorem ptR_le_midpt (e : Link ℤ) : enorm4 (ptR e.1) ≤ enorm4 (midpt e) + 1 := by
  have h := YMFlow.Lib.Taylor.enorm4_add_le (midpt e) (-((1 / 2 : ℝ) • (Pi.single e.2 1 : Dir → ℝ)))
  rw [YMFlow.Lib.Taylor.enorm4_neg, show midpt e + -((1 / 2 : ℝ) • (Pi.single e.2 1 : Dir → ℝ)) = ptR e.1 from add_neg_cancel_right _ _] at h
  linarith [enorm4_half e.2]

theorem isWt_link : IsWt (wS (N := N) linkSites) := by
  refine isWt_of (fun e : Link ℤ => e.1) (fun e => e.2) (fun a b h => Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    (C := 2) fun e => ?_
  show _ ≤ 2 * (1 + enorm4 (midpt e))
  linarith [ptR_le_midpt e, YMFlow.Lib.Misc.enorm4_nonneg (midpt e)]

theorem isWt_pt : IsWt (wS (N := N) ptSites) :=
  isWt_of (fun e : Pt ℤ => e) (fun _ => ()) (fun _ _ h => congrArg Prod.fst h) (C := 1) fun _ => (one_mul _).ge

theorem phiV_one (W : LocalTerms N c₀ Cj₀) (X : Lie N) {m : ℕ} [NeZero m] (is : Fin m → FLab N) :
    T3.mk (phiVert W X is) = tT (PhL W X (List.ofFn is)) := by
  refine T3.ext fun n => ?_
  rw [tT_apply, T3.mk_apply, phiVert]
  exact congrArg (taylorCoeff n) (funext fun t => (PhL_ofFn W X is t).symm)

theorem haar_one (H : HaarChart N) (X : Lie N) (t : ℝ) (i j : FLab N) :
    dirDeriv (negLogHaar H X t) 0 (fun m => (![i, j] m).1) (fun m => lieBasis N (![i, j] m).2) = vH2 (hL H X) i j t := by
  rw [← YMFlow.Lib.Taylor.dD_ofFn_dirDeriv]
  refine dD_haar (hL H X) t (fun e => (gaugeV_one H X).hsm e t 2) i j fun A hA => ?_
  unfold negLogHaar
  refine tsum_eq_sum fun e he => ?_
  have : A e = 0 := hA e fun q => he (by simpa using q)
  rw [this, YMFlow.Lib.Misc.matAct_zero, logUpsilonNeg_zero]

theorem dV_one (X : Lie N) {m : ℕ} (is : Fin m → FLab N) (k : FLab N) (φ : GLab N) :
    T3.mk ((Dker X is).entFG k φ) = tT (vDl (vL X) (List.ofFn is) k φ) := by
  refine T3.ext fun n => ?_
  rw [tT_apply, T3.mk_apply, Dker_fun]
  refine congrArg (taylorCoeff n) (funext fun t => ?_)
  rw [vDl_one, List.map_ofFn]
  rfl

theorem ofS_one (W0 : LocalTerms N c₀ Cj₀) (W1 : LocalTerms N c₁ Cj₁) (H : HaarChart N) (X : Lie N) :
    VD.ofS (oneLattice W0 W1 H X) (wS linkSites) (wS ptSites) (fun φ => YMFlow.Lib.Misc.sL φ.1 ×ˢ Finset.univ) cCC =
      mkVD (wS linkSites) (wS ptSites) YMFlow.Lib.Misc.sL (vL X) (hL H X) (PhL W0 X) (PhL W1 X) := by
  have g := gaugeV_one H X
  refine ofS_mk (fun i j => phiV_one W0 X ![i, j]) (fun i j k => phiV_one W0 X ![i, j, k])
    (fun i j k l => phiV_one W0 X ![i, j, k, l])
    (fun k φ => (dV_one X ![] k φ).trans (congrArg tT (funext fun t => g.dD0 k φ t)))
    (fun i k φ => (dV_one X ![i] k φ).trans (congrArg tT (funext fun t => g.dD1 i k φ t)))
    (fun i j k φ => (dV_one X ![i, j] k φ).trans (congrArg tT (funext fun t => g.dD2 i j k φ t)))
    (fun i => ?_) fun i j => ?_
  · refine T3.ext fun n => ?_
    rw [tT_apply]
    refine congrArg (taylorCoeff n) (funext fun t => ?_)
    have := PhL_ofFn W1 X ![i] t
    rw [show PhL W1 X [i] t = _ from this]
    have e := dirDeriv_negLogHaar H X t i.1 (lieBasis N i.2)
    exact (congrArg (_ + ·) e).trans (add_zero _)
  · refine T3.ext fun n => ?_
    rw [tT_apply]
    refine congrArg (taylorCoeff n) (funext fun t => ?_)
    rw [← haar_one, show PhL W1 X [i, j] t = _ from PhL_ofFn W1 X ![i, j] t]

theorem cell_one : IsCell Dir linkSites.shift (cellF (N := N)) (fun i => ((0, i) : Link ℤ)) (Equiv.refl _) where
  cell_eq _ := rfl
  bij := by
    refine ⟨fun a b h => ?_, fun e => ⟨(e.1, e.2), ?_⟩⟩
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [linkSites, zero_add] at h1 h2
      exact Prod.ext h1 h2
    · show ((0 : Pt ℤ) + e.1, e.2) = e
      rw [zero_add]

theorem gcell_one : IsCell Unit ptSites.shift (fun α : LieIdx N => ((0, α) : GLab N)) (fun _ => (0 : Pt ℤ))
    (Equiv.punitProd (LieIdx N)).symm where
  cell_eq _ := rfl
  bij := by
    refine ⟨fun a b h => ?_, fun e => ⟨(e, ()), ?_⟩⟩
    · have : (0 : Pt ℤ) + a.1 = 0 + b.1 := h
      rw [zero_add, zero_add] at this
      exact Prod.ext this rfl
    · exact zero_add _

end YMFlow.Lib.Ward
