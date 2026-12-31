module

public import YMFlow.M3.Proofs.Compare.Gok
public import YMFlow.Lib.Resolvent.PK3
public import YMFlow.Lib.Torus.Torus09

/-!
# l.compare: covariance of the kernels of the joint construction

A kernel which commutes with the magnetic translations is covariant as a function of two slots (`cv_kslots`);
products of such kernels commute with the magnetic translations (`cm_mul`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {b : ℕ}

theorem cv_kslots (hb : 0 < b) {X : Lie N} {S S' : Type} {dS : SiteData S} {dS' : SiteData S'} {j : S → JSite}
    {j' : S' → JSite} (hj : Function.Injective j) (hj' : Function.Injective j')
    (pj : ∀ s, (jointSiteSites b).pos (j s) = dS.pos s) (pj' : ∀ s, (jointSiteSites b).pos (j' s) = dS'.pos s)
    (sj : ∀ u s, (jointSiteSites b).shift u (j s) = j (dS.shift u s))
    (sj' : ∀ u s, (jointSiteSites b).shift u (j' s) = j' (dS'.shift u s)) {F : TKer N S S'}
    (hM : F.CommMagnetic X dS dS') : Cv X (jointSiteSites b) (kSlots j j' (tl F.lab)) :=
  fun u s α => kSlots_cv (sok_jointSite hb) hj hj' pj pj' sj sj' hM u s α

theorem emb_eq_kslots {S S' : Type} {j : S → JSite} {j' : S' → JSite} (F : TKer N S S') (s : Fin 2 → JSlot N) :
    emb j j' F (s 0) (s 1) = kSlots j j' (tl F.lab) s := by
  show kSlots j j' (tl F.lab) ![s 0, s 1] = _
  congr 1
  funext r; fin_cases r <;> rfl

/-- Products of kernels which commute with the magnetic translations. -/
theorem cm_mul {X : Lie N} {S S₀ S' : Type} {dS : SiteData S} {dS₀ : SiteData S₀} {dS' : SiteData S'}
    (hS : SOk dS) (hS₀ : SOk dS₀) (hS' : SOk dS') {J : TKer N S S₀} {F : TKer N S₀ S'}
    (hJM : J.CommMagnetic X dS dS₀) (hJC : J.CommColourX X) (hFM : F.CommMagnetic X dS₀ dS')
    (hFC : F.CommColourX X) (hs : J.MulSummable F) : (J.mul F).CommMagnetic X dS dS' ∧ (J.mul F).CommColourX X := by
  have hC := YMFlow.Lib.Resolvent.commColourX_mul hJC hFC hs
  refine ⟨YMFlow.Lib.Resolvent.commMagnetic_of_fc hS.pos hS'.pos hC fun j u s s'' => ?_, hC⟩
  let e : S₀ ≃ S₀ := ⟨dS₀.shift u, dS₀.shift (-u), hS₀.neg u, fun s => by simpa using hS₀.neg (-u) s⟩
  exact YMFlow.Lib.Resolvent.fc_mul_shift hS.pos hS₀.pos hS'.pos hJM hJC hFM hFC hs u e (fun _ => rfl) j s s''

theorem sok_fineLink (hb : 0 < b) : SOk (fineLinkSites b) where
  neg u e := Sum.inl_injective ((sok_jointLink hb).neg u (.inl e))
  pos u e := (sok_jointLink hb).pos u (.inl e)

/-- **`𝒢∘` commutes with the magnetic translations and with `ad_X`**: the fine block of `𝒢₊` minus `ĨG_cĨ*`. -/
theorem cm_Go {ε : ℝ} {K : Construction N ε} {X : Lie N} {J : JointData N} {R : ℝ} {L : Pt ℤ → Prop}
    {Kj : TKer N JLink JLink} {D : TKer N JLink (Pt ℤ)} {Ig : TKer N (Pt ℤ) (Pt ℤ)}
    (hP : IsPairS X L (jointLinkSites K.b) (finePtSites K.b) Kj D Ig (J.pairPlus K X R).1 (J.pairPlus K X R).2)
    (hL : ∀ u, L u) (hXi : (XiC (J.Itil K X)).PairSymm X (jointLinkSites K.b) linkSites)
    (hGcM : (J.Gc R).CommMagnetic X linkSites linkSites) (hGcC : (J.Gc R).CommCentraliser X)
    (s1 : (J.Gc R).MulSummable (XiC (J.Itil K X)).adj)
    (s2 : (XiC (J.Itil K X)).MulSummable ((J.Gc R).mul (XiC (J.Itil K X)).adj)) :
    J.Go.CommMagnetic X (fineLinkSites K.b) (fineLinkSites K.b) ∧ J.Go.CommColourX X := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  set It := J.Itil K X
  have hIM : It.CommMagnetic X (fineLinkSites K.b) linkSites := fun u hu n e f α β => hXi.1 u hu n (.inl e) f α β
  have hIC : It.CommColourX X := fun n e f => hXi.2.1 n (.inl e) f
  have hGC := YMFlow.Lib.SUChart.commColourX_of_commCentraliser hGcC
  have s1' : (J.Gc R).MulSummable It.adj := fun a c f e α β => s1 a c f (.inl e) α β
  have hGI := cm_mul sok_link sok_link (sok_fineLink hb) hGcM hGC
    (YMFlow.Lib.Resolvent.commMagnetic_adj (sok_fineLink hb).pos sok_link.pos hIM hIC)
    (YMFlow.Lib.Resolvent.commColourX_adj hIC) s1'
  have s2' : It.MulSummable ((J.Gc R).mul It.adj) := fun a c e e' α β => s2 a c (.inl e) (.inl e') α β
  have hP3 := cm_mul (sok_fineLink hb) sok_link (sok_fineLink hb) hIM hIC hGI.1 hGI.2 s2'
  have hF : (J.Go + It.mul ((J.Gc R).mul It.adj)).CommMagnetic X (fineLinkSites K.b) (fineLinkSites K.b) :=
    fun u _ n e e' α β => hP.2.1 u (hL u) n (.inl e) (.inl e') α β
  have hFC : (J.Go + It.mul ((J.Gc R).mul It.adj)).CommColourX X := fun n e e' => hP.2.2.1 n (.inl e) (.inl e')
  have e : J.Go = (J.Go + It.mul ((J.Gc R).mul It.adj)) - It.mul ((J.Gc R).mul It.adj) := (add_sub_cancel_right _ _).symm
  rw [e]
  exact ⟨YMFlow.Lib.Torus.commMagnetic_sub hF hP3.1, YMFlow.Lib.Misc.commColourX_sub hFC hP3.2⟩

end YMFlow.M3.Proofs.Compare
