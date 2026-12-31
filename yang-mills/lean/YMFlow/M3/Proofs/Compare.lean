module

public import YMFlow.M3.Proofs.Compare.NlB
public import YMFlow.M3.Proofs.Compare.Asm
public import YMFlow.M3.Proofs.Compare.Reduce
public import YMFlow.M3.Proofs.Compare.Tad
public import YMFlow.M3.Proofs.Compare.GsSize

/-!
# l.compare (Lemma B.9, B:713-755)

`𝒱_R(1) - 𝒱_R(0)` is the derivative `dV` at a point `θ(R) ∈ [0,1]` (Step 1). The derivative is a sum of local graphs, in which the cutoff is
felt only at distance `R`, of two graphs with a difference of two cutoffs, and of three graphs with the commutator of a cutoff and `𝒟` or `𝒦`.
All are `O(R⁻¹(1 + log R)^C)`, the last by l.twovertices and the leading part `𝓘₀ℳ_c` of l.generator.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.M3.TwoVertices YMFlow.Lib.Ward

variable {N : ℕ}

private theorem sG_comb (s t : ℝ) (A B : TKer N JLink JLink) : sG (s • A + t • B) = s • sG A + t • sG B := by
  funext n x y
  rcases x with x | x <;> rcases y with y | y <;> simp [sG, sblk]

private theorem sN_comb (s t : ℝ) (A B : TKer N (Pt ℤ) JLink) : sN (s • A + t • B) = s • sN A + t • sN B := by
  funext n x y
  rcases x with x | x <;> rcases y with y | y <;> simp [sN, sblk]

private theorem sN_comb_adj (s t : ℝ) (A B : TKer N (Pt ℤ) JLink) : (sN (s • A + t • B)).adj = s • (sN A).adj + t • (sN B).adj := by
  rw [sN_comb]
  funext n x y
  simp [TKer.adj, Matrix.transpose_add, Matrix.transpose_smul]

section Size

variable {X : Lie N} {b : ℕ}

private abbrev HS (b : ℕ) (X : Lie N) (L : ℝ → TKer N JSite JSite) (Sz : ℝ → ℝ) : Prop :=
  TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b) L Sz

/-- A convex combination with coefficients which depend on `R`. -/
private theorem hs_theta {L L' F : ℝ → TKer N JSite JSite} {Sz : ℝ → ℝ} (h : HS b X L Sz) (h' : HS b X L' Sz) {θ : ℝ → ℝ}
    (h0 : ∀ R, 0 ≤ θ R) (h1 : ∀ R, θ R ≤ 1) (e : ∀ R, F R = (1 - θ R) • L R + θ R • L' R) : HS b X F Sz := by
  rw [funext e]
  exact hs_add (hs_smul h (fun R => 1 - θ R) fun R _ => abs_le.2 ⟨by linarith [h1 R], by linarith [h0 R]⟩)
    (hs_smul h' θ fun R _ => abs_le.2 ⟨by linarith [h0 R], h1 R⟩)

/-- The size of a family `𝕊G̊_R𝕊* + O₀`. -/
private theorem hs_G (hb : 0 < b) {G : ℝ → TKer N JLink JLink}
    (hG : IsClassO X (JSpace.joint.sites b) (JSpace.joint.sites b) (JSpace.joint.typ b) (JSpace.joint.typ b) 0 fun R => G R - sGsKer b X R) :
    HS b X (fun R => sG (G R)) fun R => R ^ (-2 : ℝ) := by
  have h1 : HS b X (fun R => sG (G R - sGsKer b X R)) fun R => R ^ (-2 : ℝ) :=
    hs_mono (hasSize_sG hb hG) (fun R hR => Real.rpow_nonneg (by linarith) _) zero_le_one fun R hR => by
      rw [one_mul]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h := hs_add h1 (hasSize_sGs hb X)
  have e : (fun R => sG (G R - sGsKer b X R) + sG (sGsKer b X R)) = fun R => sG (G R) := funext fun R => by rw [sG_sub, sub_add_cancel]
  rwa [e] at h

private theorem hs_congr {L L' : ℝ → TKer N JSite JSite} {Sz : ℝ → ℝ} (h : HS b X L Sz) (e : ∀ R, 2 ≤ R → L' R = L R) : HS b X L' Sz := by
  obtain ⟨hS, ⟨Fn, hFn, hsf⟩, C, hC⟩ := h
  exact ⟨hS, ⟨Fn, fun R hR => by rw [e R hR]; exact hFn R hR, hsf⟩, C, fun R hR => by rw [e R hR]; exact hC R hR⟩

private theorem kr_unG {G : ℝ → TKer N JLink JLink} {p : ℝ} (h : HS b X (fun R => sG (G R)) fun R => R ^ p) :
    KR (jointLinkSites b) (jointLinkSites b) G := by
  obtain ⟨C, k, hC, m, h⟩ := kr_of_hasSize h ⟨1, p, zero_le_one, fun R _ => (one_mul _).ge⟩
  exact ⟨C, k, hC, m, fun R hR n s s' α β => h R hR n (.inl s) (.inl s') α β⟩

private theorem kr_unN {F : ℝ → TKer N (Pt ℤ) JLink} {p : ℝ} (h : HS b X (fun R => sN (F R)) fun R => R ^ p) :
    KR (finePtSites b) (jointLinkSites b) F := by
  obtain ⟨C, k, hC, m, h⟩ := kr_of_hasSize h ⟨1, p, zero_le_one, fun R _ => (one_mul _).ge⟩
  exact ⟨C, k, hC, m, fun R hR n s s' α β => h R hR n (.inr s) (.inl s') α β⟩

private theorem hs_exp {L : ℝ → TKer N JSite JSite} {p q : ℝ} (h : HS b X L fun R => R ^ p) (e : p = q) : HS b X L fun R => R ^ q := by
  subst e; exact h

end Size

/-- **The derivative at points `θ(R)`** is `O(R⁻¹(1 + log R)^C)` (Steps 2-4). -/
private theorem dV_or {ε : ℝ} {K : Construction N ε} {q : ℕ} {Fd : M2.PertFlow K q} {X : Lie N} {J : JointData N} (hGen : Generator.Stmt N ε K)
    (hW : Ward.Stmt N ε K) (hTV : TwoVertices.Stmt N) (hJ : Joint.Stmt N ε K) (hq : 2 ≤ q) (hX : ‖X‖ = 1) (hV : J.Valid K (Fd.Winf 0) X)
    (H : HaarChart N) {χ : ℝ → ℝ} (hχ : IsCutoff χ) : ∃ M : ℝ → TKer N (Pt ℤ) JLink,
      (∀ R, 2 ≤ R → (M R).PairSymm X (finePtSites K.b) (jointLinkSites K.b) ∧
        (J.pairPlus K X R).1 - (J.pairMinus K X R).1 = varG K X (M R) ∧
        (J.pairPlus K X R).2 - (J.pairMinus K X R).2 = varN K (Fd.Winf 0) X (M R) ∧
        ∃ B : ℝ, ∀ (j : Fin 3) s s' α β, enorm4 ((finePtSites K.b).pos s - (jointLinkSites K.b).pos s') ≤ 2 * R →
          |taylorCoeff j (fun t => (M R).frame X (finePtSites K.b) (jointLinkSites K.b) t s s' α β)| ≤ B) ∧
      ∀ θ : ℝ → ℝ, (∀ R, 0 ≤ θ R) → (∀ R, θ R ≤ 1) → OR fun R => dV K Fd X H J χ R (θ R) (M R) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  obtain ⟨cGm, cGp, cNm, cNp, M, hM, cM, Mc, -, cMc, cMr⟩ := hGen q hq Fd X hX J hV
  refine ⟨M, fun R hR => ⟨(hM R hR).1, (hM R hR).2.2.2.2.1, (hM R hR).2.2.2.2.2, isClassO_ball cM hR (2 * R)⟩, fun θ h0 h1 => ?_⟩
  obtain ⟨Fn, C, Cq, A, hMc⟩ := mcOk_of cMc
  have eG : ∀ R, 2 ≤ R → (J.pairPlus K X R).1 - (J.pairMinus K X R).1 = varG K X (M R) := fun R hR => (hM R hR).2.2.2.2.1
  have eN : ∀ R, 2 ≤ R → (J.pairPlus K X R).2 - (J.pairMinus K X R).2 = varN K (Fd.Winf 0) X (M R) := fun R hR => (hM R hR).2.2.2.2.2
  let G := fun R => (J.pairTheta K X R (θ R)).1
  let Nk := fun R => (J.pairTheta K X R (θ R)).2
  have sN3 : ∀ {F : ℝ → TKer N (Pt ℤ) JLink}, IsClassO X (JSpace.fineP.sites K.b) (JSpace.joint.sites K.b) (JSpace.fineP.typ K.b)
      (JSpace.joint.typ K.b) 1 F → HS K.b X (fun R => sN (F R)) (fun R => R ^ (-3 : ℝ)) ∧ HS K.b X (fun R => (sN (F R)).adj) fun R => R ^ (-3 : ℝ) :=
    fun h => ⟨hs_exp (hasSize_sN hb h) (by norm_num), hs_exp (hasSize_sNt hb h) (by norm_num)⟩
  have sG2 : HS K.b X (fun R => sG (G R)) fun R => R ^ (-2 : ℝ) := hs_theta (hs_G hb cGm) (hs_G hb cGp) h0 h1 fun R => sG_comb _ _ _ _
  have sGl : HS K.b X (fun R => sG (G R) - lineLead K.b X (gL K.b X) R) fun R => R ^ (-2 : ℝ) * R⁻¹ :=
    hs_theta (hs_glead hb cGm) (hs_glead hb cGp) h0 h1 fun R => by
      show sG ((1 - θ R) • _ + θ R • _) - _ = _
      rw [sG_comb]; module
  have sN1 : HS K.b X (fun R => sN (Nk R)) fun R => R ^ (-3 : ℝ) := hs_theta (sN3 cNm).1 (sN3 cNp).1 h0 h1 fun R => sN_comb _ _ _ _
  have sN2 : HS K.b X (fun R => (sN (Nk R)).adj) fun R => R ^ (-3 : ℝ) := hs_theta (sN3 cNm).2 (sN3 cNp).2 h0 h1 fun R => sN_comb_adj _ _ _ _
  have kM := kr_unN (sN3 cM).1
  have kMr := kr_unN (hasSize_sN hb cMr)
  have kG := kr_unG sG2
  have kN := kr_unN sN1
  have cD : IsClassO X (JSpace.joint.sites K.b) (JSpace.joint.sites K.b) (JSpace.joint.typ K.b) (JSpace.joint.typ K.b) 0
      fun R => (J.pairPlus K X R).1 - (J.pairMinus K X R).1 := by
    have h := YMFlow.Lib.Resolvent.isClassO_sub cGp cGm
    simpa only [sub_sub_sub_cancel_right] using h
  have sD : HS K.b X (fun R => sG (varG K X (M R))) fun R => R ^ (-4 : ℝ) :=
    hs_congr (hs_exp (hasSize_sG hb cD) (by norm_num)) fun R hR => by rw [eG R hR]
  have sE : HS K.b X (fun R => (sN (varN K (Fd.Winf 0) X (M R))).adj) fun R => R ^ (-3 : ℝ) :=
    hs_congr (sN3 (YMFlow.Lib.Resolvent.isClassO_sub cNp cNm)).2 fun R hR => by rw [eN R hR]
  refine ((locT_or (X := X) K (Fd.Winf 0) (Fd.Winf 1) H hχ kM kG kN).add
    (nlT_or K (Fd.Winf 0) hχ kM hTV hX hMc sG2 sGl sN1 sN2 sD sE (sN3 cM).1 (sN3 cM).2 cMr kMr)).congr fun R hR => ?_
  have pm := theta_isPair hJ hq hX hV hR 0
  have pp := theta_isPair hJ hq hX hV hR 1
  have pt := theta_isPair hJ hq hX hV hR (θ R)
  rw [show J.pairTheta K X R 0 = J.pairMinus K X R by simp [JointData.pairTheta]] at pm
  rw [show J.pairTheta K X R 1 = J.pairPlus K X R by simp [JointData.pairTheta]] at pp
  have vG : ∀ {F : TKer N JLink JLink}, F.CommMagnetic X (jointLinkSites K.b) (jointLinkSites K.b) → Cv X (jointSiteSites K.b) (lin (sG F)) :=
    fun h => cv_lin (cm_sG h)
  have vN : ∀ {F : TKer N (Pt ℤ) JLink}, F.CommMagnetic X (finePtSites K.b) (jointLinkSites K.b) → Cv X (jointSiteSites K.b) (lin (sN F)) :=
    fun h => cv_lin (cm_sN h)
  have vD' : Cv X (jointSiteSites K.b) (lin (sG (varG K X (M R)))) := by
    rw [← eG R hR, sG_sub]; exact (vG pp.2.1).sub (vG pm.2.1)
  have vE' : Cv X (jointSiteSites K.b) (lin (sN (varN K (Fd.Winf 0) X (M R)))) := by
    rw [← eN R hR, sN_sub]; exact (vN pp.2.2.2.2.2.1).sub (vN pm.2.2.2.2.2.1)
  have hw := ((hW q hq Fd X hX H).2.2.2.2.2 _ _ pt).1
  have sGa : (G R).adj = G R := by
    funext n e e'
    exact (pt.1 n e' e).symm
  have h := dv_id K X (Fd.Winf 0) (Fd.Winf 1) H hχ kM hR (kg_at kG hR) (kg_at kN hR) (vG pt.2.1) (vN pt.2.2.2.2.2.1) vD' vE' sGa (hM R hR).1.1 hw 2
  rw [dV, eG R hR, eN R hR]
  exact h

/-- **l.compare** (Lemma B.9). -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M3.Generator.Stmt N ε K) →
    (_root_.YMFlow.M3.Ward.Stmt N ε K) → (_root_.YMFlow.M3.TwoVertices.Stmt N) → (_root_.YMFlow.M3.Joint.Stmt N ε K) →
    _root_.YMFlow.M3.Compare.Stmt N ε K := by
  intro N ε K hGen hW hTV hJ q hq Fd χ hχ J
  refine reduce (χ := χ) fun X hX hV H => ?_
  obtain ⟨M, hM, hO⟩ := dV_or hGen hW hTV hJ hq hX hV H hχ
  have hex : ∀ R : ℝ, ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ (2 ≤ R → J.calV K (Fd.Winf 0) X (Fd.Winf 1) H χ R 1 2 -
      J.calV K (Fd.Winf 0) X (Fd.Winf 1) H χ R 0 2 = dV K Fd X H J χ R θ (M R)) := fun R => by
    by_cases hR : 2 ≤ R
    · obtain ⟨hs, eG, eN, B, hB⟩ := hM R hR
      obtain ⟨θ, h0, h1, e⟩ := calV_mvt hW hJ hq hX hV H hχ hR hs eG eN hB
      exact ⟨θ, h0, h1, fun _ => e⟩
    · exact ⟨0, le_rfl, zero_le_one, fun h => absurd h hR⟩
  choose θ h0 h1 e using hex
  obtain ⟨C, hC⟩ := hO θ h0 h1
  exact ⟨C, fun R hR => ⟨fun ϑ _ _ => theta_calVAbsConv hW hJ hq hX hV H hχ hR ϑ, by rw [e R hR]; exact hC R hR⟩⟩

end YMFlow.M3.Proofs.Compare
