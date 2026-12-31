module

public import YMFlow.M3.Proofs.Compare.Tpd

/-!
# l.compare, Step 1 (B:722) for the joint data

`𝔭_ϑ = 𝔭₋ + 𝒦𝔟(ϑℳ₁)` (l.ward), so `𝔭_ϑ = 𝔭_θ + (ϑ - θ)𝒦𝔟(ℳ₁)` (`tad_affine`), and the derivative of the term
`⟨𝔭_ϑ,𝒢∘𝔭_ϑ⟩` of `𝒱_R` at `θ` is `2⟨𝔭_θ,𝔟(ℳ₁)⟩` per cell (`step1_deriv`), the right side of (e.var) in l.ward.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ} {Fd : M2.PertFlow K q} {X : Lie N} {J : JointData N}

/-- The tadpole of `(𝒢_ϑ,𝒩_ϑ)` (l.ward), for the generator `ℳ` of l.generator. -/
theorem tad_formula (hW : Ward.Stmt N ε K) (hJ : Joint.Stmt N ε K) (hq : 2 ≤ q) (hX : ‖X‖ = 1)
    (hV : J.Valid K (Fd.Winf 0) X) {R : ℝ} (hR : 2 ≤ R) (H : HaarChart N) {M : TKer N (Pt ℤ) JLink}
    (hs : M.PairSymm X (finePtSites K.b) (jointLinkSites K.b))
    (eG : (J.pairPlus K X R).1 - (J.pairMinus K X R).1 =
      -((jointDker K.b X (l := 0) ![]).mul M) - M.adj.mul (jointDker K.b X (l := 0) ![]).adj)
    (eN : (J.pairPlus K X R).2 - (J.pairMinus K X R).2 = M.mul (jointKker K (Fd.Winf 0) X)) (ϑ : ℝ) (i : JLab N)
    (n : Fin 3) :
    (jointSpace K (Fd.Winf 0) X (Fd.Winf 1) H).tadpole (J.pairTheta K X R ϑ).1.lab (J.pairTheta K X R ϑ).2.lab i n =
      (jointSpace K (Fd.Winf 0) X (Fd.Winf 1) H).tadpole (J.pairMinus K X R).1.lab (J.pairMinus K X R).2.lab i n +
        ϑ * ∑' j : JLab N, coefProd ![fun m => (jointKker K (Fd.Winf 0) X).lab m i j,
          wardBg (jointSpace K (Fd.Winf 0) X (Fd.Winf 1) H).toLoopGauge M.lab j] n := by
  obtain ⟨e1, e2⟩ := comb_eq_var eG eN ϑ
  obtain ⟨_, -, h⟩ := hJ q hq Fd
  have hm := ((h X hX).2.2.2.2.2.2.2 J hV R hR).2.2.2.2.2.2.2.2.1
  have hw := ((hW q hq Fd X hX H).2.2.2.2.2 _ _ hm).2.2 (ϑ • M) (pairSymm_smul ϑ hs)
  have ht := (hw.2.2.2.1 i n).2.2.2.2
  show (jointSpace K (Fd.Winf 0) X (Fd.Winf 1) H).tadpole ((1 - ϑ) • (J.pairMinus K X R).1 +
      ϑ • (J.pairPlus K X R).1).lab ((1 - ϑ) • (J.pairMinus K X R).2 + ϑ • (J.pairPlus K X R).2).lab i n = _
  rw [e1, e2, ht, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun j => ?_
  rw [T3.coefProd_two, T3.coefProd_two]
  have e : (T3.mk (wardBg (jointSpace K (Fd.Winf 0) X (Fd.Winf 1) H).toLoopGauge (ϑ • M).lab j)) =
      ϑ • T3.mk (wardBg (jointSpace K (Fd.Winf 0) X (Fd.Winf 1) H).toLoopGauge M.lab j) :=
    funext fun m => wardBg_smul _ M ϑ j m
  rw [e, mul_smul_comm]
  rfl

/-- **The tadpole of `(𝒢_ϑ,𝒩_ϑ)` is affine in `ϑ`** with the slope `𝒦𝔟(ℳ)`, over the slots. -/
theorem tad_affine (hW : Ward.Stmt N ε K) (hJ : Joint.Stmt N ε K) (hq : 2 ≤ q) (hX : ‖X‖ = 1)
    (hV : J.Valid K (Fd.Winf 0) X) {R : ℝ} (hR : 2 ≤ R) (H : HaarChart N) {M : TKer N (Pt ℤ) JLink}
    (hs : M.PairSymm X (finePtSites K.b) (jointLinkSites K.b))
    (eG : (J.pairPlus K X R).1 - (J.pairMinus K X R).1 =
      -((jointDker K.b X (l := 0) ![]).mul M) - M.adj.mul (jointDker K.b X (l := 0) ![]).adj)
    (eN : (J.pairPlus K X R).2 - (J.pairMinus K X R).2 = M.mul (jointKker K (Fd.Winf 0) X)) (ϑ θ : ℝ) :
    tadV K X (Fd.Winf 0) (Fd.Winf 1) H (J.pairTheta K X R ϑ).1 (J.pairTheta K X R ϑ).2 = fun x =>
      tadV K X (Fd.Winf 0) (Fd.Winf 1) H (J.pairTheta K X R θ).1 (J.pairTheta K X R θ).2 x +
        (ϑ - θ) • av (emb Sum.inl Sum.inl (jointKker K (Fd.Winf 0) X)) (bV K.b X M) x := by
  obtain ⟨hM, hMc, hMi, hMp⟩ := hs
  funext x
  obtain ⟨l | p, α⟩ := x
  · rw [tadV_inl, tadV_inl]
    funext n
    rw [T3.add_ap, T3.smul_ap, av_Kj (Fd.Winf 1) H hM hMc hMp, T3.mk_apply, T3.mk_apply,
      tad_formula hW hJ hq hX hV hR H ⟨hM, hMc, hMi, hMp⟩ eG eN ϑ, tad_formula hW hJ hq hX hV hR H ⟨hM, hMc, hMi, hMp⟩ eG eN θ]
    ring
  · rw [tadV_inr, tadV_inr]
    have : av (emb Sum.inl Sum.inl (jointKker K (Fd.Winf 0) X)) (bV K.b X M) (Sum.inr p, α) = 0 := by
      unfold av
      refine (tsum_congr fun y => ?_).trans tsum_zero
      rw [emb_off_l _ (fun ⟨s, hs⟩ => by cases hs), zero_mul]
    rw [this, smul_zero, add_zero]


/-- **Step 1** (B:722, B:549-551): the derivative in `ϑ` of the term `⟨𝔭_ϑ,𝒢∘𝔭_ϑ⟩` of `𝒱_R` is `2⟨𝔭_θ,𝔟(ℳ)⟩` per cell. -/
theorem step1_deriv (hW : Ward.Stmt N ε K) (hJ : Joint.Stmt N ε K) (hq : 2 ≤ q) (hX : ‖X‖ = 1)
    (hV : J.Valid K (Fd.Winf 0) X) {R : ℝ} (hR : 2 ≤ R) (H : HaarChart N) {M : TKer N (Pt ℤ) JLink}
    (hs : M.PairSymm X (finePtSites K.b) (jointLinkSites K.b))
    (eG : (J.pairPlus K X R).1 - (J.pairMinus K X R).1 =
      -((jointDker K.b X (l := 0) ![]).mul M) - M.adj.mul (jointDker K.b X (l := 0) ![]).adj)
    (eN : (J.pairPlus K X R).2 - (J.pairMinus K X R).2 = M.mul (jointKker K (Fd.Winf 0) X)) (θ : ℝ) (n : Fin 3) :
    let S := jointSpace K (Fd.Winf 0) X (Fd.Winf 1) H
    HasDerivAt (fun ϑ => ∑' p : (((Dir → Fin K.b) × Dir) × LieIdx N) × FLab N,
        coefProd ![fun m => S.tadpole (J.pairTheta K X R ϑ).1.lab (J.pairTheta K X R ϑ).2.lab
            ((Sum.inl (fineCellLab K.b p.1).1, (fineCellLab K.b p.1).2)) m,
          fun m => J.Go m (fineCellLab K.b p.1).1 p.2.1 (fineCellLab K.b p.1).2 p.2.2,
          fun m => S.tadpole (J.pairTheta K X R ϑ).1.lab (J.pairTheta K X R ϑ).2.lab (Sum.inl p.2.1, p.2.2) m] n)
      (2 * ∑' c, coefProd ![fun m => S.tadpole (J.pairTheta K X R θ).1.lab (J.pairTheta K X R θ).2.lab (S.cell c) m,
        wardBg S.toLoopGauge M.lab (S.cell c)] n) θ := by
  intro S
  have hb := YMFlow.Lib.Misc.K_b_pos K
  set U : ℝ → Vx N := fun ϑ => tadV K X (Fd.Winf 0) (Fd.Winf 1) H (J.pairTheta K X R ϑ).1 (J.pairTheta K X R ϑ).2
  set A : Mx N := emb jf jf J.Go
  obtain ⟨cg, -, hJX⟩ := hJ q hq Fd
  obtain ⟨⟨hQQ, hKj⟩, ⟨-, -, hQD⟩, -, -, -, -, h7, h8⟩ := hJX X hX
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hI1, -, -, -, -, hXP, hXD, -⟩ := h7 J hV.2
  obtain ⟨-, -, s1, s2, -, -, -, -, -, hPp⟩ := h8 J hV R hR
  obtain ⟨hF, -, hGo, -⟩ := id hV
  obtain ⟨-, -, hGcM, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hGcC, -⟩ := hF.1 R hR
  have pf := fun ϑ => theta_isPair hJ hq hX hV hR ϑ
  have gU : ∀ ϑ, Vg (wJ K.b) (U ϑ) := fun ϑ => by
    obtain ⟨-, hGm, hGc, -, hGp, hNm, hNc, -, hNp, -⟩ := pf ϑ
    exact vg_tadV hGm hGc hGp hNm hNc hNp
  have cU : ∀ ϑ, Cv1 X K.b (U ϑ) := fun ϑ => by
    obtain ⟨-, hGm, hGc, -, hGp, hNm, hNc, -, hNp, -⟩ := pf ϑ
    exact cv1_tadV hGm hGc hGp hNm hNc hNp
  have hGd := hGo.2.1
  have key : ∀ ϑ, (∑' p : (((Dir → Fin K.b) × Dir) × LieIdx N) × FLab N,
      coefProd ![fun m => S.tadpole (J.pairTheta K X R ϑ).1.lab (J.pairTheta K X R ϑ).2.lab
          ((Sum.inl (fineCellLab K.b p.1).1, (fineCellLab K.b p.1).2)) m,
        fun m => J.Go m (fineCellLab K.b p.1).1 p.2.1 (fineCellLab K.b p.1).2 p.2.2,
        fun m => S.tadpole (J.pairTheta K X R ϑ).1.lab (J.pairTheta K X R ϑ).2.lab (Sum.inl p.2.1, p.2.2) m] n) =
      cs K.b (U ϑ) (av A (U ϑ)) n := fun ϑ => by
    obtain ⟨-, hGm, hGc, hGi, hGp, hNm, hNc, hNi, hNp, -⟩ := pf ϑ
    rw [← tp_cs hb (tadV_off hGm hGc hGp hNm hNc hNp hGi hNi) (gU ϑ) hGd n]
    refine tsum_congr fun p => ?_
    rw [show tadV K X (Fd.Winf 0) (Fd.Winf 1) H (J.pairTheta K X R ϑ).1 (J.pairTheta K X R ϑ).2 (fcS K.b p.1) = T3.mk fun n => S.tadpole (J.pairTheta K X R ϑ).1.lab (J.pairTheta K X R ϑ).2.lab
        ((Sum.inl (fineCellLab K.b p.1).1, (fineCellLab K.b p.1).2)) n from tadV_inl _ _ _ _ _ _ _ _ _,
      show tadV K X (Fd.Winf 0) (Fd.Winf 1) H (J.pairTheta K X R ϑ).1 (J.pairTheta K X R ϑ).2 (jf p.2.1, p.2.2) = T3.mk fun n => S.tadpole (J.pairTheta K X R ϑ).1.lab (J.pairTheta K X R ϑ).2.lab
        (Sum.inl p.2.1, p.2.2) n from tadV_inl _ _ _ _ _ _ _ _ _]
    rfl
  set v := av (emb Sum.inl Sum.inl (jointKker K (Fd.Winf 0) X)) (bV K.b X M)
  have hU : ∀ ϑ, U ϑ = fun x => U θ x + (ϑ - θ) • v x := fun ϑ => tad_affine hW hJ hq hX hV hR H hs eG eN ϑ θ
  have vβ := vok_wardBg K X hs.1 hs.2.1 hs.2.2.2
  have gv : Vg (wJ K.b) v := vg_av hb ed_Kj (vg_vv hb vβ)
  have ev : v = fun x => U (θ + 1) x - U θ x := funext fun x => by rw [hU (θ + 1)]; simp
  have cv : Cv1 X K.b v := by rw [ev]; exact cv1_sub (cU (θ + 1)) (cU θ)
  have eA : ED K.b A := ed_emb jf_inj jf_inj (fun _ => rfl) (fun _ => rfl) (bnd_expDecay hGd)
  have cA : Cv2 X K.b A := cv2_emb hb jf_inj jf_inj (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (cm_Go hPp (fun _ => trivial) hXP hGcM hGcC s1 s2).1
  have sA : tp A = A := by
    rw [emb_tp jf_inj jf_inj]
    congr 1
    funext m e e'
    show (J.Go m e' e).transpose = J.Go m e e'
    rw [hGo.1 m e e', Matrix.transpose_transpose]
  have hd := hasDerivAt_cs hb eA cA sA hU (gU θ) gv (cU θ) cv n
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall key)).congr_deriv ?_
  obtain ⟨-, hGm, hGc, hGi, hGp, hNm, hNc, hNi, hNp, -⟩ := pf θ
  have hw := ((hW q hq Fd X hX H).2.2.2.2.2 _ _ (pf θ)).2.1.1
  rw [step1_cs (Fd.Winf 1) H hKj hQQ hQD hV hI1 hXP hXD hPp (fun _ => trivial) hGm hGc hGp hNm hNc hNp hGi hNi hw
    hs.1 hs.2.1 hs.2.2.2, ← cell_cs hb (fun p α => tadV_inr _ _ _ _ _ _ _ p α) (vg_vv hb vβ) n]
  congr 1
  refine tsum_congr fun c => ?_
  rw [tadV_inl]
  have e := wardBg_trc K X (Fd.Winf 0) (Fd.Winf 1) H hs.1 hs.2.1 hs.2.2.2 (jointCell K.b c)
  show coefProd ![_, fun m => trc (kSlots (T := JSite) Sum.inr Sum.inl (tl M.lab)) (dB K.b X)
    (fun _ => (Sum.inl (jointCell K.b c).1, (jointCell K.b c).2)) m] n = _
  rw [← e]
  rfl

end YMFlow.M3.Proofs.Compare
