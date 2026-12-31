module

public import YMFlow.M3.Proofs.Ends.Box
public import YMFlow.M3.Proofs.Ends.PlusMat
public import YMFlow.Lib.Ward.RP1

/-!
# l.ends, helper: `𝒱_R(0)` as a matrix functional

`calV_minus`: `𝒱_R(0)` is the matrix functional `mat` with the identity on the coarse links as the gapped line and the line `Ξ_f𝒢_fΞ_f*`, plus `b⁴` times the
ghosts of one lattice for `X/b²` at the length `bR`. The tadpoles vanish (B:605).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {X : Lie N}

theorem ln_minus_fl (Gf : TKer N (Link ℤ) (Link ℤ)) (z : Fin 2 → FLab N) : ln (Gminus K X Gf).lab (lz Sum.inl z) = ln Gf.lab z := by
  refine T3.ext fun n => ?_
  have e1 : ((XiF K X).mul (Gf.mul (XiF K X).adj)) n (.inl (z 0).1) (.inl (z 1).1) = Gf n (z 0).1 (z 1).1 :=
    (one_mul_apply (Gf.mul (XiF K X).adj) n (z 0).1 (.inl (z 1).1)).trans (mul_one_adj_apply Gf n (z 0).1 (z 1).1)
  show (((XiF K X).mul (Gf.mul (XiF K X).adj)) n (.inl (z 0).1) (.inl (z 1).1) + 0) (z 0).2 (z 1).2 = _
  rw [add_zero, e1]
  rfl

theorem mF_minus (Nf : TKer N (Pt ℤ) (Link ℤ)) : mF (tl (Nminus Nf).lab) = tl (Nminus Nf).lab := by
  funext φ k
  obtain ⟨e | e, α⟩ := k <;> rfl

theorem gg_minus (Nf : TKer N (Pt ℤ) (Link ℤ)) (z : Fin 2 → FLab N) :
    gg2 (jD2 K.b X) (tl (Nminus Nf).lab) (lz Sum.inl z) = gg2 (oD2 (fineX K.b X)) (tl Nf.lab) z ∧
      gg1 (jD1 K.b X) (tl (Nminus Nf).lab) (lz Sum.inl z) = gg1 (oD1 (fineX K.b X)) (tl Nf.lab) z := by
  have g := gg_fine (b := K.b) (X := X) (tl (Nminus Nf).lab) z
  rw [mF_minus] at g
  exact g

theorem gg_minus_supp (Nf : TKer N (Pt ℤ) (Link ℤ)) (x : Fin 2 → JLab N) (h : ¬∃ z, lz Sum.inl z = x) :
    gg2 (jD2 K.b X) (tl (Nminus Nf).lab) x = 0 ∧ gg1 (jD1 K.b X) (tl (Nminus Nf).lab) x = 0 := by
  have : ∃ r, ¬∃ q : FLab N, Lib.Graphs.jl q = x r := by
    by_contra q
    push Not at q
    choose z hz using q
    exact h ⟨z, funext hz⟩
  obtain ⟨r, hr⟩ := this
  have g := (gg_supp (X := X) (YMFlow.Lib.Misc.K_b_pos K) (tl (Nminus Nf).lab) x r).2 hr
  rwa [mF_minus] at g

section Main

variable {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} {W0 : LocalAction N c₀ Cj₀} {W1 : LocalAction N c₁ Cj₁} {H : HaarChart N} {χ : ℝ → ℝ} {R : ℝ}
  {Gf : TKer N (Link ℤ) (Link ℤ)} {Nf : TKer N (Pt ℤ) (Link ℤ)}

/-- **The ghosts at `ϑ = 0`** are those of `b⁴` cells of one lattice. -/
theorem ghosts_minus (hP : IsPair W0.toLocalTerms (fineX K.b X) Gf Nf)
    (hA : (jointSpace K W0 X W1 H).AbsConv (Gminus K X Gf).lab (Nminus Nf).lab (chiR χ R))
    (hs : ∀ a b, ln (Gminus K X Gf).lab ![a, b] = ln (Gminus K X Gf).lab ![b, a])
    (hA1 : (oneLattice W0.toLocalTerms W1.toLocalTerms H (fineX K.b X)).AbsConv Gf.labFF Nf.labGF (chiR χ (K.b * R))) :
    (-(1 / 2) : ℝ) • qd (jCellPt K.b) (gg2 (jD2 K.b X) (tl (Nminus Nf).lab)) (ln (Gminus K X Gf).lab) +
        (1 / 2 : ℝ) • wqd (jCellPt K.b) (psi2 (jointLinkSites K.b) χ R) (gg1 (jD1 K.b X) (tl (Nminus Nf).lab)) (ln (Gminus K X Gf).lab) =
      ((K.b : ℝ) ^ 4) • oneGh (fineX K.b X) χ (K.b * R) Gf Nf := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  obtain ⟨fJ, -⟩ := func_cs (Sp := jointSpace K W0 X W1 H) (dS := jointLinkSites K.b) (cellMap_joint hb) hA (ghSm hb (tl (Nminus Nf).lab)) hs
    (ψ' := psi3 (jointLinkSites K.b) χ R) (ψ₂ := psi2 (jointLinkSites K.b) χ R) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  obtain ⟨f1, -⟩ := func_cs (Sp := oneLattice W0.toLocalTerms W1.toLocalTerms H (fineX K.b X)) (dS := linkSites) cellMap_one hA1 (ghSm_one (fineX K.b X) _)
    (ln_symm hP.1) (ψ' := psi3 linkSites χ (K.b * R)) (ψ₂ := psi2 linkSites χ (K.b * R)) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  have cG : Cv (fineX K.b X) linkSites (ln Gf.lab) := kf_cv sok_link hP.2.1
  obtain ⟨c2, c1⟩ := gg_cv_one (X := fineX K.b X) (Nf := Nf) hP.2.2.2.2.2.1
  have r2 := cs_ret (cp := jCellPt K.b) (N := N) Sum.inl_injective (0 : Fin 2)
    (D := fun x => gg2 (jD2 K.b X) (tl (Nminus Nf).lab) x * ln (Gminus K X Gf).lab x) fun x hx => by
      by_contra q
      exact hx (by rw [(gg_minus_supp Nf x q).1, zero_mul])
  have r1 := cs_ret (cp := jCellPt K.b) (N := N) Sum.inl_injective (0 : Fin 2)
    (D := fun x => psi2 (jointLinkSites K.b) χ R (fun r => (x r).1) • (gg1 (jD1 K.b X) (tl (Nminus Nf).lab) x * ln (Gminus K X Gf).lab x)) fun x hx => by
      by_contra q
      exact hx (by rw [(gg_minus_supp Nf x q).2, zero_mul, smul_zero])
  have e2 : (fun z : Fin 2 → FLab N => gg2 (jD2 K.b X) (tl (Nminus Nf).lab) (lz Sum.inl z) * ln (Gminus K X Gf).lab (lz Sum.inl z)) =
      fun z => gg2 (oD2 (fineX K.b X)) (tl Nf.lab) z * ln Gf.lab z := funext fun z => by rw [(gg_minus Nf z).1, ln_minus_fl]
  have e1 : (fun z : Fin 2 → FLab N => psi2 (jointLinkSites K.b) χ R (fun r => (lz Sum.inl z r : JLab N).1) •
      (gg1 (jD1 K.b X) (tl (Nminus Nf).lab) (lz Sum.inl z) * ln (Gminus K X Gf).lab (lz Sum.inl z))) =
      fun z => psi2 linkSites χ (K.b * R) (fun r => (z r).1) • (gg1 (oD1 (fineX K.b X)) (tl Nf.lab) z * ln Gf.lab z) := funext fun z => by
    rw [(gg_minus Nf z).2, ln_minus_fl]
    exact congrArg (· • (gg1 (oD1 (fineX K.b X)) (tl Nf.lab) z * ln Gf.lab z)) (psi2_fine χ hb R fun r => (z r).1)
  rw [e2] at r2
  rw [e1] at r1
  have b2 := cs_box hb (0 : Fin 2) (c2.inv cG) f1.d (r2.2.1 fJ.d)
  have b1 := cs_box hb (0 : Fin 2) ((c1.inv cG).smul (psi2_inv sok_link (χ := χ) (K.b * R))) f1.g (r1.2.1 fJ.g)
  have k2 : qd (jCellPt K.b) (gg2 (jD2 K.b X) (tl (Nminus Nf).lab)) (ln (Gminus K X Gf).lab) =
      ((K.b : ℝ) ^ 4) • qd (fun e : Link ℤ => e.1) (gg2 (oD2 (fineX K.b X)) (tl Nf.lab)) (ln Gf.lab) := r2.1.trans b2
  have k1 : wqd (jCellPt K.b) (psi2 (jointLinkSites K.b) χ R) (gg1 (jD1 K.b X) (tl (Nminus Nf).lab)) (ln (Gminus K X Gf).lab) =
      ((K.b : ℝ) ^ 4) • wqd (fun e : Link ℤ => e.1) (psi2 linkSites χ (K.b * R)) (gg1 (oD1 (fineX K.b X)) (tl Nf.lab)) (ln Gf.lab) := r1.1.trans b1
  rw [k1, k2]
  unfold oneGh
  module

/-- **`𝒱_R(0)`.** -/
theorem calV_minus (hχ : IsCutoff χ) {J : JointData N} (hR : 2 ≤ R) (hF : IsFundSol W0.toLocalTerms (fineX K.b X) (J.Gf K.b) (J.Sf K.b))
    (hg : GKer K.b X (gO N) 0) (hS : (XiF K X).PairSymm X (jointLinkSites K.b) (fineLinkSites K.b))
    (hE : (XiF K X).ExpDecay X (jointLinkSites K.b) (fineLinkSites K.b))
    (hA : (jointSpace K W0 X W1 H).AbsConv (J.pairMinus K X R).1.lab (J.pairMinus K X R).2.lab (chiR χ R))
    (hA1 : (oneLattice W0.toLocalTerms W1.toLocalTerms H (fineX K.b X)).AbsConv (J.Gf K.b (K.b * R)).labFF
      ((J.Sf K.b (K.b * R)).mul (Dker0 (fineX K.b X)).adj).labGF (chiR χ (K.b * R)))
    (h0 : ∀ i n, (jointSpace K W0 X W1 H).tadpole (J.pairMinus K X R).1.lab (J.pairMinus K X R).2.lab i n = 0) (n : Fin 3) :
    J.calV K W0 X W1 H χ R 0 n =
      (mat (jCellPt K.b) (phV K X W0) (phQ K X W0) (wG W1 H K X 0) (gg1 (jD1 K.b X) (tl (0 : TKer N (Pt ℤ) JLink).lab)) (pG W0 W1 H K X (gO N) 0) (kf (gO N))
        (psi3 (jointLinkSites K.b) χ R) (psi2 (jointLinkSites K.b) χ R) (app (fun _ => XF K X) (GM (J.Gf K.b (K.b * R))))) n +
      (K.b : ℝ) ^ 4 * (oneGh (fineX K.b X) χ (K.b * R) (J.Gf K.b (K.b * R)) ((J.Sf K.b (K.b * R)).mul (Dker0 (fineX K.b X)).adj)) n := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have hR' := two_le_bR hb hR
  have hr := tp_app (stOk_joint hb) (XF_vx hS hE) (GM_tp hb hF hR)
  have hG : ln (J.pairMinus K X R).1.lab = fun x => app (fun _ => XF K X) (GM (J.Gf K.b (K.b * R))) x + kf (gO N) x := line_minus hF hS hE hR
  have sG : ∀ a b, GM (J.Gf K.b (K.b * R)) ![a, b] = GM (J.Gf K.b (K.b * R)) ![b, a] := kf_blk_symm (hF.1 _ hR').1
  have hs : ∀ a b, ln (J.pairMinus K X R).1.lab ![a, b] = ln (J.pairMinus K X R).1.lab ![b, a] := fun a b => by
    rw [hG]
    exact congrArg₂ (· + ·) (app_symm sG a b) (hg.gs a b)
  have hP : IsPair W0.toLocalTerms (fineX K.b X) (J.Gf K.b (K.b * R)) ((J.Sf K.b (K.b * R)).mul (Dker0 (fineX K.b X)).adj) :=
    isPair_fund hF W1.toLocalTerms hR'
  have p0 : tdp (jointSpace K W0 X W1 H) (J.pairMinus K X R).1.lab (J.pairMinus K X R).2.lab = fun _ => 0 :=
    funext fun i => T3.ext fun n => h0 i n
  have z0 : ∀ (g : (Fin 2 → JLab N) → T3), (fun x : Fin 2 → JLab N => (0 : T3) * g x * 0) = fun _ => 0 := fun g => funext fun x => mul_zero _
  have pz : ∀ g : (Fin 2 → JLab N) → T3, pai (jCellPt K.b) g (fun _ => 0) (fun _ => 0) = 0 := fun g => by
    unfold pai
    rw [z0]
    exact (tsum_congr fun _ => ite_self _).trans tsum_zero
  have c := calV_pai (K := K) (X := X) W0 W1 H χ J R 0
  rw [pairTheta_zero, p0] at c
  have c' := c (by
    rw [z0]
    exact sm_fin (Set.finite_empty) fun a ha => absurd rfl ha) n
  rw [pz] at c'
  have hQ : pai (jCellPt K.b) (kf (gO N)) (fun _ => 0) (fun _ => 0) =
      pai (jCellPt K.b) (kf (gO N)) (fun i => pG W0 W1 H K X (gO N) 0 i + (1 / 2 : ℝ) • tad (phV K X W0) (app (fun _ => XF K X) (GM (J.Gf K.b (K.b * R)))) i)
        fun i => pG W0 W1 H K X (gO N) 0 i + (1 / 2 : ℝ) • tad (phV K X W0) (app (fun _ => XF K X) (GM (J.Gf K.b (K.b * R)))) i := by
    have k : ∀ q : FLab N, (0 : T3) = pG W0 W1 H K X (gO N) 0 (cl q) +
        (1 / 2 : ℝ) • tad (phV K X W0) (app (fun _ => XF K X) (GM (J.Gf K.b (K.b * R)))) (cl q) := fun q => by
      have h := tdp_split (W0 := W0) (W1 := W1) (H := H) (Nk := (J.pairMinus K X R).2) hg hr hG hs (cl q) ((ghost_cl _ q).trans (gt_zero (cl q)).symm)
      rw [p0] at h
      exact h
    refine pai_congr fun x hx => ?_
    obtain ⟨q, rfl⟩ := gO_ne hx
    exact ⟨k q, k q⟩
  have e := end_mat W0 W1 H (χ := χ) (R := R) (Nk := (J.pairMinus K X R).2) (δ₁ := gg2 (jD2 K.b X) (tl (J.pairMinus K X R).2.lab))
    (γ₁ := gg1 (jD1 K.b X) (tl (J.pairMinus K X R).2.lab)) hχ hg hr hG hs hA (fun x => by rw [gg2_zero, zero_add]) (fun x => by rw [gg1_zero, zero_add]) hQ n
  rw [pz] at e
  have g := ghosts_minus (χ := χ) (R := R) (W1 := W1) (H := H) hP hA hs hA1
  refine c'.trans (e.trans (congrArg (_ + ·) ?_))
  exact congrArg (fun y : T3 => y n) g

end Main

end YMFlow.M3.Proofs.Ends
