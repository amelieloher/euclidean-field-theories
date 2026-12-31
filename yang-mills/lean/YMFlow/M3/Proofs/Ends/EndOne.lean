module

public import YMFlow.M3.Proofs.Ends.Core
public import YMFlow.M3.Proofs.Ends.EndG
public import YMFlow.M3.Proofs.Ends.PlusMat
public import YMFlow.M3.Proofs.Ends.OneLat
public import YMFlow.M3.Proofs.Ends.RetW
public import YMFlow.M3.Proofs.Ends.GapOne
public import YMFlow.M3.Proofs.Ends.GapEnd
public import YMFlow.M3.Proofs.Ends.ConvEnds
public import YMFlow.M3.Proofs.Ends.LineIn
public import YMFlow.M3.Proofs.Ends.RepIn
public import YMFlow.M3.Proofs.Ends.CellIn
public import YMFlow.Lib.Ward.RP1
public import YMFlow.Lib.Ward.RM1
public import YMFlow.Lib.Torus.Torus04

/-!
# l.ends, helper: the end `ϑ = 1` (B:605-648)

`2[t²]𝒱_R(𝒢₊,𝒩₊) = a_{∞,2} + 𝔈(R) + O(R⁻¹(1 + log R)^C)` for a fixed `X`.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {X : Lie N}

/-- `Q(U^{(t/b²)}) = U^{(t)}` near `t = 0`. -/
theorem cpTau (hX : ‖X‖ = 1) : ∃ τ, CpTau K X τ := by
  obtain ⟨t₀, ht₀, h⟩ := YMFlow.Lib.Torus.part_one K
  exact cpTau_exists K X ht₀ (h X hX)

/-- The kernel `Ξ_c` reproduces the affine fields. -/
theorem rep_plus {It : TKer N (Link ℤ) (Link ℤ)} (hE : (XiC It).ExpDecay X (jointLinkSites K.b) linkSites)
    (hI : It.ReproducesAffine (fineLinkSites K.b).pos (fun _ => (K.b : ℝ)⁻¹) Prod.snd linkSites.pos (fun _ => 1) Prod.snd) : Rep K.b (LP It) :=
  rep_of (ι := Sum.inr) (dR := linkSites) (A := XiC It) (YMFlow.Lib.Misc.K_b_pos K) Sum.inr_injective (ll_of_expDecay hE) isWt_link (LP_off It)
    (fun _ _ => rfl) (fun _ => rfl) fun c d s => by
      rcases s with e | e
      · exact hI c d e
      · have h0 : ∀ e' : Link ℤ, e' ≠ e → matAct ((TKer.one : TKer N (Link ℤ) (Link ℤ)) 0 e e') (af K.b c d (.inr e')) = 0 := fun e' q => by
          have : (TKer.one : TKer N (Link ℤ) (Link ℤ)) 0 e e' = 0 := if_neg fun h => q h.2.symm
          rw [this, zero_matAct]
        have h1 : matAct ((TKer.one : TKer N (Link ℤ) (Link ℤ)) 0 e e) (af K.b c d (.inr e)) = af K.b c d (.inr e) := by
          have : (TKer.one : TKer N (Link ℤ) (Link ℤ)) 0 e e = 1 := if_pos ⟨rfl, rfl⟩
          rw [this, YMFlow.Lib.SUChart.matAct_one]
        refine ⟨summable_of_ne_finset_zero (s := {e}) fun e' q => ?_, ?_⟩
        · show ‖matAct ((TKer.one : TKer N (Link ℤ) (Link ℤ)) 0 e e') (af K.b c d (.inr e'))‖ = 0
          rw [h0 e' fun h => q (Finset.mem_singleton.2 h), norm_zero]
        · exact (tsum_eq_single e h0).trans h1

/-- The gapped functional converges absolutely. -/
theorem conv_gapped (hGr : Graphs.Stmt N ε K) (hJ : Joint.Stmt N ε K) {q : ℕ} (hq : 2 ≤ q) (Fd : M2.PertFlow K q) (hX : ‖X‖ = 1) (H : HaarChart N)
    {J : JointData N} (hV : J.ValidGap K (Fd.Winf 0) X) :
    (fLat K (Fd.Winf 0) (Fd.Winf 1) H X).AbsConv J.Go.labFF (DcircPlus K X J.So).labGF fun _ => 1 := by
  obtain ⟨G0, hG0⟩ := exists_G0 hJ hq Fd hX
  have hP := graphsPair_gapped hX (funext fun n => funext fun e => funext fun x => gaugeNull hJ hq Fd hX n e x) hV.1 hV.2.1
  obtain ⟨⟨invZ, invT, hg⟩, -, h3⟩ := hGr q hq Fd X hX H
  exact ((h3 invZ invT hg G0 hG0).2 _ _ hP).2.2.2.1

theorem dplus_rows {So : TKer N (Pt ℤ) (Pt ℤ)} (hS : IsGappedLapInv K X So) (φ : GLab N) (k : FLab N) (h : InCoarseZ K.b φ.1) :
    tl (DcircPlus K X So).lab φ k = 0 := by
  have e : φ.1 = coarseZ K.b fun i => φ.1 i / (K.b : ℤ) := funext fun i => (Int.mul_ediv_cancel' (h i)).symm
  refine T3.ext fun n => ?_
  show DcircPlus K X So n φ.1 k.1 φ.2 k.2 = 0
  rw [e, dplus_coarse hS]
  rfl

/-- **The end `ϑ = 1`.** -/
theorem end_one (hTV : TwoVertices.Stmt N) (hSl : Slow.Stmt N ε K) (hW : Ward.Stmt N ε K) (hFE : FieldEnergyS.Stmt N ε K) (hGr : Graphs.Stmt N ε K)
    (hJ : Joint.Stmt N ε K) (hRe : Retained.Stmt N ε K) (hSc : Scaling.Stmt N ε K) (hFM : M2.FieldMaxwell.Stmt N) (hFD : M2.FieldDensity.Stmt N)
    (hFS : M2.FlowSeries.Stmt N ε K) {q : ℕ} (hq : 2 ≤ q) (Fd : M2.PertFlow K q) {χ : ℝ → ℝ} (hχ : IsCutoff χ) (J : JointData N) (hX : ‖X‖ = 1)
    (hV : J.Valid K (Fd.Winf 0) X) (H : HaarChart N) : ∃ C : ℝ, ∀ R, 2 ≤ R →
      |2 * J.calV K (Fd.Winf 0) X (Fd.Winf 1) H χ R 1 2 - (Fd.ainf 2 + energyFn (Fd.Winf 0) (Fd.Winf 1) H X χ J.Gc J.Sc R)| ≤ errR C R := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  obtain ⟨hF, hG⟩ := hV
  obtain ⟨τ, hτ⟩ := cpTau (K := K) hX
  have hg := gker_plus hGr hJ hq Fd hX H hG
  obtain ⟨cg, -, hJ'⟩ := hJ q hq Fd
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := hJ' X hX
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hS, hE, -, -, h0, -⟩ := h7 J hG
  obtain ⟨-, -, -, -, -, -, -, hAf, -⟩ := hSl q hq Fd X hX J hG
  obtain ⟨h3, h4, -, h2⟩ := hRe q hq Fd X hX J hG H
  have hL := LP_vx hS hE
  have vV : Vx X (jointLinkSites K.b) (phV K X (Fd.Winf 0) : (Fin 3 → JLab N) → T3) := phV_vx (Fd.Winf 0) 2
  have s5 : S5 K.b X (phV K X (Fd.Winf 0)) (LP (J.Itil K X)) Sum.inr linkSites (fun τ => ∃ p, τ = .inl (false, p)) J.Gc :=
    { hb := hb, hX := hX, hV := vV, hL := hL
      rV := fun x s α => (vok_jointPhiVert K X (Fd.Winf 0) 2).rot () x s α
      rL := LP_rt hS
      rep := rep_plus hE hAf
      c0 := cell3_zero (Fd.Winf 0)
      ret := ret_coarse
      lin := line_coarse hSc (by omega) Fd hX.le hF }
  obtain ⟨C, hC⟩ := core hTV hχ s5 (gok_joint (Fd.Winf 0) (Fd.Winf 1) H hτ hg) (G := fun R => GP (J.Gc R)) (fun R hR => GP_tp hb hF hR)
    (fun R hR => kf_blk_symm' (hF.1 R hR).1) (GP_gb hF) (LP_off _) fun R _ e e' α β => rfl
  have hgap := gap_plus (W0 := Fd.Winf 0) (W1 := Fd.Winf 1) (H := H) hg (fun φ k => dplus_rows hG.1 φ k) (fun a b => ln_symm hG.2.1.1 a b)
    (conv_gapped hGr hJ hq Fd hX H hG) 2
  have hend := gapped_end hFE hGr hJ hFM hFD hFS hq Fd hX H hG
  refine ⟨2 * max C 0, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hA := (absConv_ends hW hJ hq Fd hχ J hX ⟨hF, hG⟩ H hR).2
  rw [pairTheta_one] at hA
  have hP : IsPair (Fd.Winf 0).toLocalTerms X (J.Gc R) ((J.Sc R).mul (Dker0 X).adj) := isPair_fund hF (Fd.Winf 1).toLocalTerms hR
  have e1 := calV_one (Fd.Winf 0) (Fd.Winf 1) H hχ hR hF hG.1 hg hS hE h0 hA 2
  have e2 := one_fun (Fd.Winf 0).toLocalTerms (Fd.Winf 1).toLocalTerms H hP (((hW q hq Fd X hX H).2.1 χ hχ R hR).1 _ _ hP) 2
  have e3 := low_one (W1 := Fd.Winf 1) (H := H) hτ h3 h4 h2 hg hP χ R
  have e4 : energyFn (Fd.Winf 0) (Fd.Winf 1) H X χ J.Gc J.Sc R =
      2 * functionalF (Fd.Winf 0).toLocalTerms (Fd.Winf 1).toLocalTerms H X χ R (J.Gc R) ((J.Sc R).mul (Dker0 X).adj) 2 := rfl
  have h := hC R hR
  rw [e3] at h
  have l0 := Lib.Taylor.one_le_one_add_log hR
  have hm : errR C R ≤ errR (max C 0) R := errR_mono hR (le_max_right _ _) (le_max_left _ _)
  have hd : 2 * errR (max C 0) R ≤ errR (2 * max C 0) R := by
    unfold errR
    have m0 := le_max_right C 0
    have : (1 + Real.log R) ^ max C 0 ≤ (1 + Real.log R) ^ (2 * max C 0) := Real.rpow_le_rpow_of_exponent_le l0 (by linarith)
    calc _ = 2 * max C 0 * R⁻¹ * (1 + Real.log R) ^ max C 0 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (h.trans hm) two_pos.le).trans hd)
  rw [← abs_two, ← abs_mul, abs_two]
  refine le_of_eq (congrArg _ ?_)
  rw [e4, e1, e2, ← hend]
  have hgap' := hgap
  linear_combination (2 : ℝ) * hgap'

end YMFlow.M3.Proofs.Ends
