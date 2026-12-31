module

public import YMFlow.M3.Proofs.Slow.Ker

/-!
# l.slow, helper: `Ĩ` reproduces the affine fields (B:463), by uniqueness

For the coarse affine field `B` and `A = 𝓘B`, `D = ĨB - A` satisfies `ΠD = D` and `Π(𝒦_f + Q'*Q')D = 0` (x.joint (7), `Q'A = B`,
`𝒦_fA = 0`, `Π² = Π`), so `𝒦∘D = 0` and `D = ΠD = 𝒢∘𝒦∘D = 0`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Elementwise

namespace YMFlow.M3.Proofs.Slow

open YMFlow

variable {N : ℕ} {ε : ℝ} {c₀ : ℝ} {Cj₀ : ℕ → ℝ}

theorem interp_RB (K : Construction N ε) (X : Lie N) {I : TKer N (Link ℤ) (Link ℤ)} (hI : IsInterp K X I) :
    Lib.Resolvent.RB (fineLinkSites K.b).pos linkSites.pos (I 0) := by
  obtain ⟨C, hC⟩ := interp_norm_le K X hI
  obtain ⟨r, hr⟩ := hI.1
  exact RB_of_range count_linkSites hC fun e f h =>
    hr 0 e f (lt_of_lt_of_le h (YMFlow.Lib.Poly.norm_le_enorm4 _))

theorem So_RB (K : Construction N ε) (X : Lie N) {S : TKer N (Pt ℤ) (Pt ℤ)} (hS : IsGappedLapInv K X S) :
    Lib.Resolvent.RB (finePtSites K.b).pos (finePtSites K.b).pos (S 0) :=
  RB_of_expDecay hS.2.1 (count_pt (binv_pos K))

theorem Dp_RB (K : Construction N ε) (X : Lie N) {S : TKer N (Pt ℤ) (Pt ℤ)} (hS : IsGappedLapInv K X S) :
    Lib.Resolvent.RB (finePtSites K.b).pos (fineLinkSites K.b).pos ((DcircPlus K X S) 0) := by
  rw [DcircPlus, Lib.Resolvent.mul_at_zero]
  exact RB_mul (So_RB K X hS) (fineD_adj_RB K X)

theorem Pi_zero_eq (K : Construction N ε) (X : Lie N) (S : TKer N (Pt ℤ) (Pt ℤ)) :
    (PiCirc K X S) 0 = one0 - Lib.Resolvent.pp (fineD K.b X 0) ((DcircPlus K X S) 0) := by
  rw [PiCirc, Pi.sub_apply, one_zero_eq, Lib.Resolvent.mul_at_zero]

theorem Pi_RB (K : Construction N ε) (X : Lie N) {S : TKer N (Pt ℤ) (Pt ℤ)} (hS : IsGappedLapInv K X S) :
    Lib.Resolvent.RB (fineLinkSites K.b).pos (fineLinkSites K.b).pos ((PiCirc K X S) 0) := by
  rw [Pi_zero_eq]
  exact (RB.sub (RB_one _)) (RB_mul (fineD_RB K X) (Dp_RB K X hS))

theorem KfQ_zero_eq (K : Construction N ε) (W0 : LocalAction N c₀ Cj₀) (X : Lie N) :
    (KfQ K W0 X) 0 = Kker W0.toLocalTerms (fineX K.b X) 0 + Lib.Resolvent.pp ((QprimeKer K X).adj 0) (QprimeKer K X 0) := by
  rw [KfQ, Pi.add_apply, Lib.Resolvent.mul_at_zero]

theorem KfQ_RB (K : Construction N ε) (W0 : LocalAction N c₀ Cj₀) {X : Lie N} (hX : ‖X‖ = 1) :
    Lib.Resolvent.RB (fineLinkSites K.b).pos (fineLinkSites K.b).pos ((KfQ K W0 X) 0) := by
  rw [KfQ_zero_eq]
  exact (RB.add (Kf_RB K W0.toLocalTerms hX)) (RB_mul (Q0_adj_RB K X) (Q0_RB K X))

theorem Go_RB (K : Construction N ε) (W0 : LocalAction N c₀ Cj₀) (X : Lie N) {S : TKer N (Pt ℤ) (Pt ℤ)}
    {Go : TKer N (Link ℤ) (Link ℤ)} (hG : IsGcirc K W0 X S Go) :
    Lib.Resolvent.RB (fineLinkSites K.b).pos (fineLinkSites K.b).pos (Go 0) :=
  RB_of_expDecay hG.2.1 (count_link (binv_pos K))

theorem Kcirc_zero_eq (K : Construction N ε) (W0 : LocalAction N c₀ Cj₀) (X : Lie N) (S : TKer N (Pt ℤ) (Pt ℤ)) :
    (Kcirc K W0 X S) 0 = Lib.Resolvent.pp ((PiCirc K X S) 0) (Lib.Resolvent.pp ((KfQ K W0 X) 0) ((PiCirc K X S) 0)) := by
  rw [Kcirc, Lib.Resolvent.mul_at_zero, Lib.Resolvent.mul_at_zero]

theorem Kcirc_RB (K : Construction N ε) (W0 : LocalAction N c₀ Cj₀) {X : Lie N} (hX : ‖X‖ = 1)
    {S : TKer N (Pt ℤ) (Pt ℤ)} (hS : IsGappedLapInv K X S) :
    Lib.Resolvent.RB (fineLinkSites K.b).pos (fineLinkSites K.b).pos ((Kcirc K W0 X S) 0) := by
  rw [Kcirc_zero_eq]
  exact RB_mul (Pi_RB K X hS) (RB_mul (KfQ_RB K W0 hX) (Pi_RB K X hS))

theorem Itilde_zero_eq (K : Construction N ε) (X : Lie N) (S : TKer N (Pt ℤ) (Pt ℤ)) (Go I : TKer N (Link ℤ) (Link ℤ)) :
    (Itilde K X S Go I) 0 = Lib.Resolvent.pp (Go 0) ((QprimeKer K X).adj 0) + Lib.Resolvent.pp (one0 - (PiCirc K X S) 0) (I 0) := by
  rw [Itilde, Pi.add_apply, Lib.Resolvent.mul_at_zero, Lib.Resolvent.mul_at_zero, Pi.sub_apply, one_zero_eq]

theorem Itilde_RB (K : Construction N ε) (W0 : LocalAction N c₀ Cj₀) (X : Lie N) {S : TKer N (Pt ℤ) (Pt ℤ)}
    {Go I : TKer N (Link ℤ) (Link ℤ)} (hS : IsGappedLapInv K X S) (hG : IsGcirc K W0 X S Go) (hI : IsInterp K X I) :
    Lib.Resolvent.RB (fineLinkSites K.b).pos linkSites.pos ((Itilde K X S Go I) 0) := by
  rw [Itilde_zero_eq]
  exact (RB.add (RB_mul (Go_RB K W0 X hG) (Q0_adj_RB K X))) (RB_mul ((RB.sub (RB_one _)) (Pi_RB K X hS)) (interp_RB K X hI))

/-- `Π² = Π` on the fields of linear growth (from `Π𝒢∘ = 𝒢∘` and `𝒢∘𝒦∘ = Π`). -/
theorem Pi_idem (K : Construction N ε) (W0 : LocalAction N c₀ Cj₀) {X : Lie N} (hX : ‖X‖ = 1)
    {S : TKer N (Pt ℤ) (Pt ℤ)} {Go : TKer N (Link ℤ) (Link ℤ)} (hS : IsGappedLapInv K X S)
    (hG : IsGcirc K W0 X S Go) {v : Link ℤ → Lie N} (hv : Lib.Resolvent.Lin (fineLinkSites K.b).pos v) :
    Lib.Resolvent.app ((PiCirc K X S) 0) (Lib.Resolvent.app ((PiCirc K X S) 0) v) = Lib.Resolvent.app ((PiCirc K X S) 0) v := by
  have hPG : Lib.Resolvent.pp ((PiCirc K X S) 0) (Go 0) = Go 0 := by
    have := congrFun hG.2.2.2.2.2.1 0; rwa [Lib.Resolvent.mul_at_zero] at this
  have hGK : Lib.Resolvent.pp (Go 0) ((Kcirc K W0 X S) 0) = (PiCirc K X S) 0 := by
    have := congrFun hG.2.2.2.2.2.2.2 0; rwa [Lib.Resolvent.mul_at_zero] at this
  have hG' := Go_RB K W0 X hG
  have hKc := Kcirc_RB K W0 hX hS
  have hKv := app_lin hKc hv
  have e1 : Lib.Resolvent.app ((PiCirc K X S) 0) v = Lib.Resolvent.app (Go 0) (Lib.Resolvent.app ((Kcirc K W0 X S) 0) v) := by
    rw [← app_mul hG' hKc hv, hGK]
  rw [e1, ← app_mul (Pi_RB K X hS) hG' hKv, hPG]

/-- **`ĨB = 𝓘B` for the coarse affine fields `B`.** -/
theorem Itil_app_affine {q : ℕ} (K : Construction N ε) (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ = 1)
    (J : JointData N) (hJ : J.ValidGap K (Fd.Winf 0) X)
    (h1 : (TKer.one - PiCirc K X J.So).mul (J.Itil K X) = (TKer.one - PiCirc K X J.So).mul J.I)
    (h2 : (PiCirc K X J.So).mul ((KfQ K (Fd.Winf 0) X).mul (J.Itil K X)) = (QprimeKer K X).adj)
    (c : Dir → Lie N) (d : Dir → Dir → Lie N) :
    Lib.Resolvent.app ((J.Itil K X) 0) (affineField linkSites.pos (fun _ => 1) Prod.snd c d) =
      affineField (fineLinkSites K.b).pos (fun _ => (K.b : ℝ)⁻¹) Prod.snd c d := by
  obtain ⟨hS, hG, hI⟩ := hJ
  set W0 := Fd.Winf 0
  set B := affineField linkSites.pos (fun _ => (1 : ℝ)) Prod.snd c d
  set A := affineField (fineLinkSites K.b).pos (fun _ => (K.b : ℝ)⁻¹) Prod.snd c d
  have hB : Lib.Resolvent.Lin linkSites.pos B := Lib.Resolvent.lin_affineField _ _ _ c d
  have hA : Lib.Resolvent.Lin (fineLinkSites K.b).pos A := Lib.Resolvent.lin_affineField _ _ _ c d
  have hP := Pi_RB K X hS
  have hM := KfQ_RB K W0 hX
  have hIt : Lib.Resolvent.RB (fineLinkSites K.b).pos linkSites.pos ((J.Itil K X) 0) := Itilde_RB K W0 X hS hG hI
  have hI' := interp_RB K X hI
  have hQa := Q0_adj_RB K X
  have hQ := Q0_RB K X
  have hOP : Lib.Resolvent.RB (fineLinkSites K.b).pos (fineLinkSites K.b).pos (one0 - (PiCirc K X J.So) 0) := (RB.sub (RB_one _)) hP
  have hIB : Lib.Resolvent.app (J.I 0) B = A := funext fun f => by rw [← apply_zero_eq]; exact (hI.2.2.2.2 c d f).2
  have hQA : Lib.Resolvent.app (QprimeKer K X 0) A = B := funext fun f => app_Q0_affine K X c d f
  have hMA : Lib.Resolvent.app ((KfQ K W0 X) 0) A = Lib.Resolvent.app ((QprimeKer K X).adj 0) B := by
    rw [KfQ_zero_eq, app_add_ker (Kf_RB K _ hX) (RB_mul hQa hQ) hA, app_Kf_affine Fd hX c d,
      app_mul hQa hQ hA, hQA, zero_add]
  have h1' : Lib.Resolvent.pp (one0 - (PiCirc K X J.So) 0) ((J.Itil K X) 0) = Lib.Resolvent.pp (one0 - (PiCirc K X J.So) 0) (J.I 0) := by
    have := congrFun h1 0; rwa [Lib.Resolvent.mul_at_zero, Lib.Resolvent.mul_at_zero, Pi.sub_apply, one_zero_eq] at this
  have h2' : Lib.Resolvent.pp ((PiCirc K X J.So) 0) (Lib.Resolvent.pp ((KfQ K W0 X) 0) ((J.Itil K X) 0)) = (QprimeKer K X).adj 0 := by
    have := congrFun h2 0; rwa [Lib.Resolvent.mul_at_zero, Lib.Resolvent.mul_at_zero] at this
  have hItB := app_lin hIt hB
  have hD : Lib.Resolvent.Lin (fineLinkSites K.b).pos (Lib.Resolvent.app ((J.Itil K X) 0) B - A) := (Lin.sub hItB) hA
  -- `ΠD = D`
  have e1 : Lib.Resolvent.app ((PiCirc K X J.So) 0) (Lib.Resolvent.app ((J.Itil K X) 0) B - A) = Lib.Resolvent.app ((J.Itil K X) 0) B - A := by
    have h : Lib.Resolvent.app (Lib.Resolvent.pp (one0 - (PiCirc K X J.So) 0) ((J.Itil K X) 0)) B =
        Lib.Resolvent.app (Lib.Resolvent.pp (one0 - (PiCirc K X J.So) 0) (J.I 0)) B := by rw [h1']
    rw [app_mul hOP hIt hB, app_mul hOP hI' hB, hIB] at h
    have h' : Lib.Resolvent.app (one0 - (PiCirc K X J.So) 0) (Lib.Resolvent.app ((J.Itil K X) 0) B - A) = 0 := by
      rw [app_sub_fld hOP hItB hA, h, sub_self]
    rw [app_sub_ker (RB_one _) hP hD, app_one, sub_eq_zero] at h'
    exact h'.symm
  -- `ΠMD = 0`
  have hMIt := app_lin hM hItB
  have hPM : Lib.Resolvent.app ((PiCirc K X J.So) 0) (Lib.Resolvent.app ((KfQ K W0 X) 0) (Lib.Resolvent.app ((J.Itil K X) 0) B)) =
      Lib.Resolvent.app ((QprimeKer K X).adj 0) B := by
    rw [← app_mul hM hIt hB, ← app_mul hP (RB_mul hM hIt) hB, h2']
  have e2 : Lib.Resolvent.app ((PiCirc K X J.So) 0) (Lib.Resolvent.app ((KfQ K W0 X) 0) (Lib.Resolvent.app ((J.Itil K X) 0) B - A)) = 0 := by
    rw [app_sub_fld hM hItB hA, hMA, app_sub_fld hP hMIt (app_lin hQa hB), hPM, ← hPM,
      Pi_idem K W0 hX hS hG hMIt, sub_self]
  -- `𝒦∘D = 0`, `D = 0`
  have e3 : Lib.Resolvent.app ((Kcirc K W0 X J.So) 0) (Lib.Resolvent.app ((J.Itil K X) 0) B - A) = 0 := by
    rw [Kcirc_zero_eq, app_mul hP (RB_mul hM hP) hD, app_mul hM hP hD, e1, e2]
  have hGK : Lib.Resolvent.pp (J.Go 0) ((Kcirc K W0 X J.So) 0) = (PiCirc K X J.So) 0 := by
    have := congrFun hG.2.2.2.2.2.2.2 0; rwa [Lib.Resolvent.mul_at_zero] at this
  have e4 : Lib.Resolvent.app ((J.Itil K X) 0) B - A = 0 := by
    rw [← e1, ← hGK, app_mul (Go_RB K W0 X hG) (Kcirc_RB K W0 hX hS) hD, e3, app_zero_fld]
  exact sub_eq_zero.mp e4

end YMFlow.M3.Proofs.Slow
