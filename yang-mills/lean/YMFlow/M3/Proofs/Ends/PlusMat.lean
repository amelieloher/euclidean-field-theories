module

public import YMFlow.M3.Proofs.Ends.EndP
public import YMFlow.M3.Proofs.Ends.Ret
public import YMFlow.M3.Proofs.Ends.Pairs

/-!
# l.ends, helper: `𝒱_R(1)` as a matrix functional

`calV_one`: `𝒱_R(1)` is the matrix functional `mat` of the gapped pair `(𝒢∘, 𝒟∘⁺)` with the line `Ξ_c𝒢_RΞ_c*`, plus the ghosts of one lattice with the pair
`(𝒢_R, 𝒩_R)`.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {X : Lie N}

/-- A pairing of tadpoles which are known on the fine labels. -/
theorem pai_fl {b : ℕ} (hb : 0 < b) {Go : TKer N (Link ℤ) (Link ℤ)} {P Q : JLab N → T3} (h : ∀ a : FLab N, P (Lib.Graphs.jl a) = Q (Lib.Graphs.jl a))
    (hQ : Vx X (jointLinkSites b) fun x : Fin 1 → JLab N => Q (x 0)) (hg : Vx X (jointLinkSites b) (kf (TKer.jblock Go 0 0 0))) :
    pai (jCellPt b) (kf (TKer.jblock Go 0 0 0)) P P = pai (jCellPt b) (kf (TKer.jblock Go 0 0 0)) Q Q ∧
      Sc (jCellPt b) (0 : Fin 2) fun x : Fin 2 → JLab N => P (x 0) * kf (TKer.jblock Go 0 0 0) x * P (x 1) := by
  have k : ∀ x : Fin 2 → JLab N, kf (TKer.jblock Go 0 0 0) x ≠ 0 → P (x 0) = Q (x 0) ∧ P (x 1) = Q (x 1) := fun x hx => by
    obtain ⟨p, q, rfl⟩ := kf_blk_ne hx
    exact ⟨h p, h q⟩
  refine ⟨pai_congr k, ?_⟩
  have e : (fun x : Fin 2 → JLab N => P (x 0) * kf (TKer.jblock Go 0 0 0) x * P (x 1)) = fun x => Q (x 0) * kf (TKer.jblock Go 0 0 0) x * Q (x 1) := by
    funext x
    by_cases q : kf (TKer.jblock Go 0 0 0) x = 0
    · rw [q, mul_zero, zero_mul, mul_zero, zero_mul]
    · rw [(k x q).1, (k x q).2]
  rw [e]
  exact (pai_dn hQ hQ hg).sc (stOk_joint hb) 0

/-! ## The ghosts on the coarse labels -/

theorem gplus_cc (Go It Gc : TKer N (Link ℤ) (Link ℤ)) (z : Fin 2 → FLab N) : ln (Gplus Go It Gc).lab (lz Sum.inr z) = tl Gc.lab (z 0) (z 1) := by
  refine T3.ext fun n => ?_
  have e1 : ((XiC It).mul (Gc.mul (XiC It).adj)) n (.inr (z 0).1) (.inr (z 1).1) = Gc n (z 0).1 (z 1).1 :=
    (one_mul_apply (Gc.mul (XiC It).adj) n (z 0).1 (.inr (z 1).1)).trans (mul_one_adj_apply Gc n (z 0).1 (z 1).1)
  show (0 + ((XiC It).mul (Gc.mul (XiC It).adj)) n (.inr (z 0).1) (.inr (z 1).1)) (z 0).2 (z 1).2 = _
  rw [zero_add, e1]
  rfl

/-- The ghosts of the coarse columns are those of one lattice. -/
theorem ghosts_ret {b : ℕ} (hb : 0 < b) {M : GLab N → JLab N → T3} {Nc : GLab N → FLab N → T3} (hM : ∀ φ k, M (cGl b φ) (cl k) = Nc φ k)
    {l : (Fin 2 → JLab N) → T3} {l' : (Fin 2 → FLab N) → T3} (hl : ∀ z, l (lz Sum.inr z) = l' z) (χ : ℝ → ℝ) (R : ℝ) :
    qd (jCellPt b) (gg2 (jD2 b X) (mC M)) l = qd (fun e : Link ℤ => e.1) (gg2 (oD2 X) Nc) l' ∧
      wqd (jCellPt b) (psi2 (jointLinkSites b) χ R) (gg1 (jD1 b X) (mC M)) l = wqd (fun e : Link ℤ => e.1) (psi2 linkSites χ R) (gg1 (oD1 X) Nc) l' := by
  have sp : ∀ x : Fin 2 → JLab N, (∀ r, ∃ q : FLab N, cl q = x r) → ∃ z, lz Sum.inr z = x := fun x h => by
    choose z hz using h; exact ⟨z, funext hz⟩
  constructor
  · refine (cs_ret Sum.inr_injective 0 fun x hx => sp x fun r => ?_).1.trans (cs_congr fun z _ => ?_)
    · by_contra q
      exact hx (by show gg2 _ _ x * _ = 0; rw [((gg_supp hb M x r).1 q).1, zero_mul])
    · rw [hl z]
      exact congrArg (· * l' z) (gg_coarse hb hM z).1
  · refine (cs_ret Sum.inr_injective 0 fun x hx => sp x fun r => ?_).1.trans (cs_congr fun z _ => ?_)
    · by_contra q
      exact hx (by show _ • (gg1 _ _ x * _) = 0; rw [((gg_supp hb M x r).1 q).2, zero_mul, smul_zero])
    · rw [hl z]
      exact congrArg (fun y => psi2 linkSites χ R (fun r => (z r).1) • (y * l' z)) (gg_coarse hb hM z).2

section Main

variable {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀) (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N)

/-- The ghosts of one lattice. -/
@[expose] def oneGh (X : Lie N) (χ : ℝ → ℝ) (R : ℝ) (G : TKer N (Link ℤ) (Link ℤ)) (Nc : TKer N (Pt ℤ) (Link ℤ)) : T3 :=
  (-(1 / 2) : ℝ) • qd (fun e : Link ℤ => e.1) (gg2 (oD2 X) (tl Nc.lab)) (ln G.lab) +
    (1 / 2 : ℝ) • wqd (fun e : Link ℤ => e.1) (psi2 linkSites χ R) (gg1 (oD1 X) (tl Nc.lab)) (ln G.lab)

/-- `𝒱_R(ϑ)` through the tadpole as a power series. -/
theorem calV_pai (χ : ℝ → ℝ) (J : JointData N) (R ϑ : ℝ)
    (hSc : Sc (jCellPt K.b) (0 : Fin 2) fun x : Fin 2 → JLab N =>
      tdp (jointSpace K W0 X W1 H) (J.pairTheta K X R ϑ).1.lab (J.pairTheta K X R ϑ).2.lab (x 0) * kf (TKer.jblock J.Go 0 0 0) x *
        tdp (jointSpace K W0 X W1 H) (J.pairTheta K X R ϑ).1.lab (J.pairTheta K X R ϑ).2.lab (x 1)) (n : Fin 3) :
    J.calV K W0 X W1 H χ R ϑ n = (jointSpace K W0 X W1 H).functional (J.pairTheta K X R ϑ).1.lab (J.pairTheta K X R ϑ).2.lab (chiR χ R) n -
      1 / 2 * (pai (jCellPt K.b) (kf (TKer.jblock J.Go 0 0 0)) (tdp (jointSpace K W0 X W1 H) (J.pairTheta K X R ϑ).1.lab (J.pairTheta K X R ϑ).2.lab)
        (tdp (jointSpace K W0 X W1 H) (J.pairTheta K X R ϑ).1.lab (J.pairTheta K X R ϑ).2.lab)) n := by
  have p := pair_pai (T := (jointSpace K W0 X W1 H).tadpole (J.pairTheta K X R ϑ).1.lab (J.pairTheta K X R ϑ).2.lab) (YMFlow.Lib.Misc.K_b_pos K) hSc n
  exact congrArg (fun y : ℝ => (jointSpace K W0 X W1 H).functional (J.pairTheta K X R ϑ).1.lab (J.pairTheta K X R ϑ).2.lab (chiR χ R) n - 1 / 2 * y) p

section Plus

variable {W0 W1 H}
variable {J : JointData N} {R : ℝ}

theorem plus_symm (hF : IsFundSol W0.toLocalTerms X J.Gc J.Sc) (hR : 2 ≤ R)
    (hg : GKer K.b X (TKer.jblock J.Go 0 0 0) (TKer.jrow (DcircPlus K X J.So) 0))
    (hS : (XiC (J.Itil K X)).PairSymm X (jointLinkSites K.b) linkSites) (hE : (XiC (J.Itil K X)).ExpDecay X (jointLinkSites K.b) linkSites) (a b : JLab N) :
    ln (J.pairPlus K X R).1.lab ![a, b] = ln (J.pairPlus K X R).1.lab ![b, a] := by
  have sG : ∀ a b, GP (J.Gc R) ![a, b] = GP (J.Gc R) ![b, a] := kf_blk_symm' (hF.1 R hR).1
  show ln (Gplus J.Go (J.Itil K X) (J.Gc R)).lab ![a, b] = ln (Gplus J.Go (J.Itil K X) (J.Gc R)).lab ![b, a]
  rw [line_plus (Go := J.Go) hF hS hE hR]
  exact congrArg₂ (· + ·) (app_symm sG a b) (hg.gs a b)

theorem plus_tad (hr : Tp X (jointLinkSites K.b) (app (fun _ => LP (J.Itil K X)) (GP (J.Gc R))))
    (hg : GKer K.b X (TKer.jblock J.Go 0 0 0) (TKer.jrow (DcircPlus K X J.So) 0))
    (hG : ln (J.pairPlus K X R).1.lab = fun x => app (fun _ => LP (J.Itil K X)) (GP (J.Gc R)) x + kf (TKer.jblock J.Go 0 0 0) x)
    (hs : ∀ a b, ln (J.pairPlus K X R).1.lab ![a, b] = ln (J.pairPlus K X R).1.lab ![b, a]) (a : FLab N) :
    tdp (jointSpace K W0 X W1 H) (J.pairPlus K X R).1.lab (J.pairPlus K X R).2.lab (Lib.Graphs.jl a) =
      pG W0 W1 H K X (TKer.jblock J.Go 0 0 0) (TKer.jrow (DcircPlus K X J.So) 0) (Lib.Graphs.jl a) +
        (1 / 2 : ℝ) • tad (phV K X W0) (app (fun _ => LP (J.Itil K X)) (GP (J.Gc R))) (Lib.Graphs.jl a) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have e : gt (jD1 K.b X) (tl (J.pairPlus K X R).2.lab) (Lib.Graphs.jl a) = gt (jD1 K.b X) (tl (TKer.jrow (DcircPlus K X J.So) (0 : TKer N (Pt ℤ) (Link ℤ))).lab) (Lib.Graphs.jl a) :=
    (gt_fl hb _ a).trans (congrArg (fun M => gt (jD1 K.b X) M (Lib.Graphs.jl a)) (mF_plus J.So J.Go J.I ((J.Sc R).mul (Dker0 X).adj)))
  exact tdp_split hg hr hG hs (Lib.Graphs.jl a) e

end Plus

/-- **`𝒱_R(1)`.** -/
theorem calV_one {χ : ℝ → ℝ} (hχ : IsCutoff χ) {J : JointData N} {R : ℝ} (hR : 2 ≤ R) (hF : IsFundSol W0.toLocalTerms X J.Gc J.Sc) (hSo : IsGappedLapInv K X J.So)
    (hg : GKer K.b X (TKer.jblock J.Go 0 0 0) (TKer.jrow (DcircPlus K X J.So) 0))
    (hS : (XiC (J.Itil K X)).PairSymm X (jointLinkSites K.b) linkSites) (hE : (XiC (J.Itil K X)).ExpDecay X (jointLinkSites K.b) linkSites)
    (h0 : ∀ (n : Fin 3) (y y' : Pt ℤ), Itilde0 K X J.So J.Go J.I n (coarseZ K.b y) y' = if n = 0 ∧ y = y' then 1 else 0)
    (hA : (jointSpace K W0 X W1 H).AbsConv (J.pairPlus K X R).1.lab (J.pairPlus K X R).2.lab (chiR χ R)) (n : Fin 3) :
    J.calV K W0 X W1 H χ R 1 n =
      (mat (jCellPt K.b) (phV K X W0) (phQ K X W0) (wG W1 H K X (TKer.jrow (DcircPlus K X J.So) 0))
        (gg1 (jD1 K.b X) (tl (TKer.jrow (DcircPlus K X J.So) (0 : TKer N (Pt ℤ) (Link ℤ))).lab))
        (pG W0 W1 H K X (TKer.jblock J.Go 0 0 0) (TKer.jrow (DcircPlus K X J.So) 0)) (kf (TKer.jblock J.Go 0 0 0))
        (psi3 (jointLinkSites K.b) χ R) (psi2 (jointLinkSites K.b) χ R) (app (fun _ => LP (J.Itil K X)) (GP (J.Gc R)))) n +
      (oneGh X χ R (J.Gc R) ((J.Sc R).mul (Dker0 X).adj)) n := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have hr := tp_app (stOk_joint hb) (LP_vx hS hE) (GP_tp hb hF hR)
  have hG : ln (J.pairPlus K X R).1.lab = fun x => app (fun _ => LP (J.Itil K X)) (GP (J.Gc R)) x + kf (TKer.jblock J.Go 0 0 0) x :=
    line_plus (Go := J.Go) hF hS hE hR
  have hs := plus_symm hF hR hg hS hE
  have vV : Vx X (jointLinkSites K.b) (phV K X W0 : (Fin 3 → JLab N) → T3) := phV_vx W0 2
  obtain ⟨hP, hSc⟩ := pai_fl (Q := fun i => pG W0 W1 H K X (TKer.jblock J.Go 0 0 0) (TKer.jrow (DcircPlus K X J.So) 0) i +
      (1 / 2 : ℝ) • tad (phV K X W0) (app (fun _ => LP (J.Itil K X)) (GP (J.Gc R))) i) hb (plus_tad (W1 := W1) (H := H) hr hg hG hs)
    ((pG_vx W0 W1 H hg).add ((tad_fold (cp := jCellPt K.b) (stOk_joint hb) vV hr).2.const (1 / 2)))
    (ker_vx (sok_jointLink hb) (finCell_jointLink hb) hg.gm hg.gc hg.ge)
  have gh := ghosts_plus (Go := J.Go) (I := J.I) hSo ((J.Sc R).mul (Dker0 X).adj)
  have e := end_mat W0 W1 H (χ := χ) (R := R) hχ hg hr hG hs hA (fun x => (gh x).1) (fun x => (gh x).2) hP n
  have c := calV_pai (K := K) (X := X) W0 W1 H χ J R 1
  rw [pairTheta_one] at c
  refine (c hSc n).trans (e.trans (congrArg (_ + ·) ?_))
  have g := ghosts_ret (X := X) hb (np_coarse (Go := J.Go) (I := J.I) hSo h0 ((J.Sc R).mul (Dker0 X).adj)) (gplus_cc J.Go (J.Itil K X) (J.Gc R)) χ R
  exact congrArg₂ (fun u v : T3 => ((-(1 / 2) : ℝ) • u + (1 / 2 : ℝ) • v) n) g.1 g.2

end Main

end YMFlow.M3.Proofs.Ends
