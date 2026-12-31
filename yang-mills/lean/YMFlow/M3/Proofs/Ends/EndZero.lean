module

public import YMFlow.M3.Proofs.Ends.MinusMat
public import YMFlow.M3.Proofs.Ends.EndOne

/-!
# l.ends, helper: the end `ϑ = 0` (B:603-605, B:616)

`2[t²]𝒱_R(𝒢₋,𝒩₋) = 𝔈(bR) + O(R⁻¹(1 + log R)^C)` for a fixed `X`.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {X : Lie N}

section Low

variable {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ}

theorem oV_vx (W0 : LocalTerms N c₀ Cj₀) : Vx X linkSites (oV W0 X) := Vx.of_vok (V := fun _ => oV W0 X) (vok_phiVert W0 X 2) sok_link finCell_link

theorem oQ_vx (W0 : LocalTerms N c₀ Cj₀) : Vx X linkSites (oQ W0 X) := by
  have h := (Vx.of_vok (V := fun (_ : Unit) (x : Fin 4 → FLab N) => T3.mk (phiVert W0 X x)) (vok_phiVert W0 X 3) sok_link finCell_link).equiv
    (finSumFinEquiv (m := 2) (n := 2)).symm
  have e : oQ W0 X = fun x : Fin 2 ⊕ Fin 2 → FLab N => T3.mk (phiVert W0 X fun r : Fin 4 => x ((finSumFinEquiv (m := 2) (n := 2)).symm r)) :=
    funext fun x => congrArg (fun c : Fin 4 → FLab N => T3.mk (phiVert W0 X c)) (funext fun r => by fin_cases r <;> rfl)
  rw [e]
  exact h

/-- **The retained graphs at `ϑ = 0`** are `b⁴` times those of one lattice for `X/b²`. -/
theorem low_zero (W0 : LocalAction N c₀ Cj₀) (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N) {τ : ℝ} (hτ : CpTau K X τ) (hg : GKer K.b X (gO N) 0)
    {Gf : TKer N (Link ℤ) (Link ℤ)} {Nf : TKer N (Pt ℤ) (Link ℤ)} (hP : IsPair W0.toLocalTerms (fineX K.b X) Gf Nf) {χ : ℝ → ℝ} (hχ : IsCutoff χ)
    {R : ℝ} (hR : 0 < K.b * R) :
    low (jCellPt K.b) (app (fun _ => tr (XF K X)) (phV K X W0)) (app (fun _ => tr (XF K X)) (F4r (phV K X W0) (phQ K X W0) (kf (gO N))))
      (app (fun _ => tr (XF K X)) (W2r (phV K X W0) (phQ K X W0) (wG W1 H K X 0) (gg1 (jD1 K.b X) (tl (0 : TKer N (Pt ℤ) JLink).lab))
        (pG W0 W1 H K X (gO N) 0) (kf (gO N)))) (psi3 (jointLinkSites K.b) χ R) (GM Gf) =
      ((K.b : ℝ) ^ 4) • low (fun e : Link ℤ => e.1) (oV W0.toLocalTerms (fineX K.b X)) (oQ W0.toLocalTerms (fineX K.b X))
        (oW W1.toLocalTerms H (fineX K.b X)) (psi3 linkSites χ (K.b * R)) (ln Gf.lab) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have e3 := funext fun z => retz3 (K := K) (X := X) W0 hτ z
  have e4 := funext fun z => retz4 (K := K) (X := X) W0 hτ hg z
  have e2 := funext fun z => retz2 (K := K) (X := X) W0 W1 H hτ hg z
  have e5 := funext fun s => psi3_fine χ hb R s
  rw [fC_ret Sum.inl_injective (GM_supp Gf), e3, e4, e2, e5]
  exact low_box hb (oV_vx _) (oQ_vx _) (oW_vx _ H) (ker_tp sok_link hP.2.1 hP.2.2.1 hP.2.2.2.2.1) (cutOk_psi3 sok_link hχ hR)

end Low

/-- **The end `ϑ = 0`.** -/
theorem end_zero (hTV : TwoVertices.Stmt N) (hSl : Slow.Stmt N ε K) (hW : Ward.Stmt N ε K) (hJ : Joint.Stmt N ε K) (hSc : Scaling.Stmt N ε K)
    {q : ℕ} (hq : 2 ≤ q) (Fd : M2.PertFlow K q) {χ : ℝ → ℝ} (hχ : IsCutoff χ) (J : JointData N) (hX : ‖X‖ = 1)
    (hV : J.Valid K (Fd.Winf 0) X) (H : HaarChart N) : ∃ C : ℝ, ∀ R, 2 ≤ R →
      |2 * J.calV K (Fd.Winf 0) X (Fd.Winf 1) H χ R 0 2 - energyFn (Fd.Winf 0) (Fd.Winf 1) H X χ J.Gc J.Sc (K.b * R)| ≤ errR C R := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have hV' := hV
  obtain ⟨hF, hG⟩ := hV
  obtain ⟨τ, hτ⟩ := cpTau (K := K) hX
  obtain ⟨cg, -, hJ'⟩ := hJ q hq Fd
  obtain ⟨-, -, -, -, -, -, h7, h8⟩ := hJ' X hX
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hSf, hEf, hS, hE, -⟩ := h7 J hG
  obtain ⟨-, -, -, -, -, -, hQ, -⟩ := hSl q hq Fd X hX J hG
  have hg := gker_minus (K := K) hS hE
  have hF' : IsFundSol (Fd.Winf 0).toLocalTerms (fineX K.b X) (J.Gf K.b) (J.Sf K.b) := ((hSc q (by omega) Fd X hX.le K.b hb).1 J.Gc J.Sc hF).1
  have vV : Vx X (jointLinkSites K.b) (phV K X (Fd.Winf 0) : (Fin 3 → JLab N) → T3) := phV_vx (Fd.Winf 0) 2
  have s5 : S5 K.b X (phV K X (Fd.Winf 0)) (XF K X) Sum.inl (fineLinkSites K.b) (fun τ => ∃ p, τ = .inl (true, p))
      fun R => (J.Gc (K.b * R)).fluxScale K.b :=
    { hb := hb, hX := hX, hV := vV, hL := XF_vx hSf hEf
      rV := fun x s α => (vok_jointPhiVert K X (Fd.Winf 0) 2).rot () x s α
      rL := XF_rt hSf
      rep := rep_minus hEf hQ
      c0 := cell3_zero (Fd.Winf 0)
      ret := ret_fine
      lin := line_fine hSc (by omega) Fd hX.le hb hF }
  obtain ⟨C, hC⟩ := core hTV hχ s5 (gok_joint (Fd.Winf 0) (Fd.Winf 1) H hτ hg) (G := fun R => GM (J.Gf K.b (K.b * R))) (fun R hR => GM_tp hb hF' hR)
    (fun R hR => kf_blk_symm (hF'.1 _ (two_le_bR hb hR)).1) (GM_gb hb hF') XF_off fun R _ e e' α β => rfl
  have hgap := gap_minus (Fd.Winf 0) (Fd.Winf 1) H hτ hg
  refine ⟨2 * max C 0, fun R hR => ?_⟩
  have hR' := two_le_bR hb hR
  have hA := (absConv_ends hW hJ hq Fd hχ J hX hV' H hR).1
  rw [pairTheta_zero] at hA
  have hpair : IsPair (Fd.Winf 0).toLocalTerms X (J.Gc (K.b * R)) ((J.Sc (K.b * R)).mul (Dker0 X).adj) := isPair_fund hF (Fd.Winf 1).toLocalTerms hR'
  have hP : IsPair (Fd.Winf 0).toLocalTerms (fineX K.b X) (J.Gf K.b (K.b * R)) ((J.Sf K.b (K.b * R)).mul (Dker0 (fineX K.b X)).adj) :=
    isPair_fund hF' (Fd.Winf 1).toLocalTerms hR'
  have hA1 : (oneLattice (Fd.Winf 0).toLocalTerms (Fd.Winf 1).toLocalTerms H (fineX K.b X)).AbsConv (J.Gf K.b (K.b * R)).labFF
      ((J.Sf K.b (K.b * R)).mul (Dker0 (fineX K.b X)).adj).labGF (chiR χ (K.b * R)) := by
    have h := absConv_fineX (Fd.Winf 0).toLocalTerms (Fd.Winf 1).toLocalTerms H K.b (((hW q hq Fd X hX H).2.1 χ hχ _ hR').1 _ _ hpair)
    have e : (J.Sf K.b (K.b * R)).mul (Dker0 (fineX K.b X)).adj = ((J.Sc (K.b * R)).mul (Dker0 X).adj).fluxScale K.b := by
      unfold JointData.Sf
      rw [YMFlow.Lib.Gaussian.Dker0_fineX, YMFlow.Lib.Gaussian.fluxScale_adj, YMFlow.Lib.Gaussian.fluxScale_mul]
    rw [e]
    exact h
  have hm := (h8 J hV' R hR).2.2.2.2.2.2.2.2.1
  have hc : ∀ (p : FLab N) (n : Fin 3), (jointSpace K (Fd.Winf 0) X (Fd.Winf 1) H).tadpole (J.pairMinus K X R).1.lab (J.pairMinus K X R).2.lab (cl p) n = 0 :=
    fun p n => tadpole_joint_coarse K X (Fd.Winf 0) (Fd.Winf 1) H hm.2.1 hm.2.2.1 hm.2.2.2.2.1 hm.2.2.2.2.2.1 hm.2.2.2.2.2.2.1 hm.2.2.2.2.2.2.2.2.1
      hm.2.2.2.1 hm.2.2.2.2.2.2.2.1 p.1 p.2 n
  have h0 : ∀ i n, (jointSpace K (Fd.Winf 0) X (Fd.Winf 1) H).tadpole (J.pairMinus K X R).1.lab (J.pairMinus K X R).2.lab i n = 0 := fun i n => by
    obtain ⟨e | e, α⟩ := i
    · exact tad_minus_zero hW hq Fd hX H hτ J R hpair (ll_of_expDecay hEf) (gg_gf hb hF' hR) hA hc (e, α) n
    · exact hc (e, α) n
  have e1 := calV_minus hχ hR hF' hg hSf hEf hA hA1 h0 2
  have e2 := one_fun (Fd.Winf 0).toLocalTerms (Fd.Winf 1).toLocalTerms H hP hA1 2
  have e3 := low_zero (Fd.Winf 0) (Fd.Winf 1) H hτ hg hP hχ (R := R) (by linarith)
  have e4 := energy_fine (Fd.Winf 0) (Fd.Winf 1) H (b := K.b) hb X χ J.Gc J.Sc R
  have h := hC R hR
  rw [e3, hgap, zero_add, T3.smul_apply] at h
  have l0 := Lib.Taylor.one_le_one_add_log hR
  have hm' : errR C R ≤ errR (max C 0) R := errR_mono hR (le_max_right _ _) (le_max_left _ _)
  have hd : 2 * errR (max C 0) R ≤ errR (2 * max C 0) R := by
    unfold errR
    have m0 := le_max_right C 0
    have : (1 + Real.log R) ^ max C 0 ≤ (1 + Real.log R) ^ (2 * max C 0) := Real.rpow_le_rpow_of_exponent_le l0 (by linarith)
    calc _ = 2 * max C 0 * R⁻¹ * (1 + Real.log R) ^ max C 0 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (h.trans hm') two_pos.le).trans hd)
  rw [← abs_two, ← abs_mul, abs_two]
  refine le_of_eq (congrArg _ ?_)
  have e5 : energyFn (Fd.Winf 0) (Fd.Winf 1) H X χ J.Gc J.Sc (K.b * R) = 2 * ((K.b : ℝ) ^ 4 * functionalF (Fd.Winf 0).toLocalTerms (Fd.Winf 1).toLocalTerms H
      (fineX K.b X) χ (K.b * R) (J.Gf K.b (K.b * R)) ((J.Sf K.b (K.b * R)).mul (Dker0 (fineX K.b X)).adj) 2) := e4
  rw [e5, e1, e2]
  ring

end YMFlow.M3.Proofs.Ends
