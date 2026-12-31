module

public import YMFlow.M3.Proofs.Ends.End
public import YMFlow.M3.Proofs.Ends.JVert
public import YMFlow.M3.Proofs.Ends.TadMinus

/-!
# l.ends, helper: the gapped data of the joint space

For a gapped pair `(𝒢°,𝒩°)` (covariant and exponentially decaying kernels on the joint links) the vertices of the joint space, the vertex `𝒲'' - Tr(𝒩°𝒟_{ij})`,
the ghost vertex `Tr(𝒩°𝒟_i𝒩°𝒟_j)` and the tadpole of the pair satisfy `GOk` (`gok_joint`). `end_mat`: the functional of a pair whose line is `r + 𝒢°`.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {X : Lie N} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ}

/-- The gapped kernels. -/
structure GKer (b : ℕ) (X : Lie N) (Gg : TKer N JLink JLink) (No : TKer N (Pt ℤ) JLink) : Prop where
  gm : Gg.CommMagnetic X (jointLinkSites b) (jointLinkSites b)
  gc : Gg.CommColourX X
  ge : Gg.ExpDecay X (jointLinkSites b) (jointLinkSites b)
  gs : ∀ a a', kf Gg ![a, a'] = kf Gg ![a', a]
  nm : No.CommMagnetic X (finePtSites b) (jointLinkSites b)
  nc : No.CommColourX X
  ne : No.ExpDecay X (finePtSites b) (jointLinkSites b)

theorem poly_of_exp {S S' : Type} {dS : SiteData S} {dS' : SiteData S'} (hw : IsWt (wS (N := N) dS)) (hw' : IsWt (wS (N := N) dS')) {F : TKer N S S'}
    (h : F.ExpDecay X dS dS') : F.PolyGrowth dS dS' := polyGrowth_of_gg ((ll_of_expDecay h).gg hw hw') (fun _ => le_rfl) fun _ => le_rfl

variable (W0 : LocalAction N c₀ Cj₀) (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N)

/-- `𝒲'' - Tr(𝒩°𝒟_{ij})`. -/
@[expose] def wG (K : Construction N ε) (X : Lie N) (No : TKer N (Pt ℤ) JLink) (x : Fin 2 → JLab N) : T3 :=
  wV K X W1 H x + (-1 : ℝ) • gg2 (jD2 K.b X) (tl No.lab) x

/-- The tadpole of the gapped pair. -/
@[expose] def pG (K : Construction N ε) (X : Lie N) (Gg : TKer N JLink JLink) (No : TKer N (Pt ℤ) JLink) (i : JLab N) : T3 :=
  tdp (jointSpace K W0 X W1 H) Gg.lab No.lab i

variable {Gg : TKer N JLink JLink} {No : TKer N (Pt ℤ) JLink}

theorem pG_vx (h : GKer K.b X Gg No) : Vx X (jointLinkSites K.b) fun x : Fin 1 → JLab N => pG W0 W1 H K X Gg No (x 0) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have v := vok_tadpole_joint K X W0 W1 H h.gm h.gc (poly_of_exp (isWt_joint hb) (isWt_joint hb) h.ge) h.nm h.nc
    (poly_of_exp (YMFlow.Lib.Resolvent.isWt_finePt hb) (isWt_joint hb) h.ne)
  exact Vx.of_vok (V := fun (_ : Unit) (x : Fin 1 → JLab N) => pG W0 W1 H K X Gg No (x 0)) v (sok_jointLink hb) (finCell_jointLink hb)

theorem gok_joint {τ : ℝ} (hτ : CpTau K X τ) (h : GKer K.b X Gg No) :
    GOk X (jointLinkSites K.b) (phV K X W0) (phQ K X W0) (wG W1 H K X No) (gg1 (jD1 K.b X) (tl No.lab)) (pG W0 W1 H K X Gg No) (kf Gg) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have hN := kN_vx hb h.nm h.nc h.ne
  exact
    { v3 := phV_vx W0 2
      v4 := phQ_vx W0
      w2 := (wV_vx W1 H 1).add ((gg2_vx hb hN (isWt_jointSite hb)).const (-1))
      g2 := gg1_vx hb hN (isWt_jointSite hb)
      p1 := pG_vx W0 W1 H h
      gg := ker_vx (sok_jointLink hb) (finCell_jointLink hb) h.gm h.gc h.ge
      s3 := fun σ z => phV_perm W0 hτ (m := 2) σ z
      s4 := fun σ z => phQ_perm W0 hτ σ z
      sg := h.gs }

/-! ## The tadpole of a pair -/

section Split

variable {W0 W1 H}
variable {G : TKer N JLink JLink} {Nk : TKer N (Pt ℤ) JLink} {r : (Fin 2 → JLab N) → T3}

/-- **The tadpole of the pair is that of the gapped pair plus `½Tr(rΦ''')`**, at the labels where the ghosts of `𝒩` are those of `𝒩°`. -/
theorem tdp_split (h : GKer K.b X Gg No) (hr : Tp X (jointLinkSites K.b) r) (hG : ln G.lab = fun x => r x + kf Gg x)
    (hs : ∀ a b, ln G.lab ![a, b] = ln G.lab ![b, a]) (i : JLab N)
    (hi : gt (jD1 K.b X) (tl Nk.lab) i = gt (jD1 K.b X) (tl No.lab) i) :
    tdp (jointSpace K W0 X W1 H) G.lab Nk.lab i = pG W0 W1 H K X Gg No i + (1 / 2 : ℝ) • tad (phV K X W0) r i := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have vV : Vx X (jointLinkSites K.b) (phV K X W0 : (Fin 3 → JLab N) → T3) := phV_vx W0 2
  have vg := ker_vx (sok_jointLink hb) (finCell_jointLink hb) h.gm h.gc h.ge
  have s1 := (tad_fold (cp := jCellPt K.b) (stOk_joint hb) vV hr).1 i
  have s2 := (tad_fold (cp := jCellPt K.b) (stOk_joint hb) vV vg.tp).1 i
  have s3 : Sm fun y : Fin 2 → JLab N => phV K X W0 ![i, y 0, y 1] * ln G.lab y := by
    rw [hG]; simp only [mul_add]; exact s1.add s2
  have sn : ∀ M : GLab N → JLab N → T3, Sm fun p : GLab N × JLab N => M p.1 p.2 * jD1 K.b X i p.2 p.1 := fun M =>
    sm_fin ((sJ_fin hb i.1).prod (lab_fin i.1)) fun p hp => by
      obtain ⟨h1, h2⟩ := dker_supp hb _ _ _ (right_ne_zero_of_mul hp)
      have a0 : i.1 = p.2.1 := h1 0
      exact ⟨show i.1 ∈ sJ K.b p.1.1 from a0 ▸ h2, a0.symm⟩
  have e1 := tdp_eq (Sp := jointSpace K W0 X W1 H) (Nk := Nk.lab) hs i s3 (sn _)
  have e2 := tdp_eq (Sp := jointSpace K W0 X W1 H) (G := Gg.lab) (Nk := No.lab) h.gs i s2 (sn _)
  have e3 : tad (phV K X W0) (ln G.lab) i = tad (phV K X W0) r i + tad (phV K X W0) (kf Gg) i := by
    unfold tad
    rw [hG]
    simp only [mul_add]
    exact s1.summable.tsum_add s2.summable
  have e1' : tdp (jointSpace K W0 X W1 H) G.lab Nk.lab i = T3.mk ((jointSpace K W0 X W1 H).wV 1 ![i]) + (1 / 2 : ℝ) • tad (phV K X W0) (ln G.lab) i -
      gt (jD1 K.b X) (tl Nk.lab) i := e1
  have e2' : pG W0 W1 H K X Gg No i = T3.mk ((jointSpace K W0 X W1 H).wV 1 ![i]) + (1 / 2 : ℝ) • tad (phV K X W0) (kf Gg) i -
      gt (jD1 K.b X) (tl No.lab) i := e2
  rw [e1', e2', e3, hi, smul_add]
  abel

end Split

/-! ## The functional of a pair -/

/-- **The functional of a pair with the line `r + 𝒢°`** and the ghosts split into those of `𝒩°` and `δ₁`, `γ₁`, with a pairing of tadpoles. -/
theorem end_mat {G : TKer N JLink JLink} {Nk : TKer N (Pt ℤ) JLink} {r : (Fin 2 → JLab N) → T3} {δ₁ γ₁ : (Fin 2 → JLab N) → T3} {P : JLab N → T3} {χ : ℝ → ℝ} {R : ℝ}
    (hχ : IsCutoff χ) (h : GKer K.b X Gg No) (hr : Tp X (jointLinkSites K.b) r) (hG : ln G.lab = fun x => r x + kf Gg x)
    (hs : ∀ a b, ln G.lab ![a, b] = ln G.lab ![b, a]) (hA : (jointSpace K W0 X W1 H).AbsConv G.lab Nk.lab (chiR χ R))
    (hd : ∀ x, gg2 (jD2 K.b X) (tl Nk.lab) x = gg2 (jD2 K.b X) (tl No.lab) x + δ₁ x) (hg : ∀ x, gg1 (jD1 K.b X) (tl Nk.lab) x = gg1 (jD1 K.b X) (tl No.lab) x + γ₁ x)
    (hP : pai (jCellPt K.b) (kf Gg) P P = pai (jCellPt K.b) (kf Gg) (fun i => pG W0 W1 H K X Gg No i + (1 / 2 : ℝ) • tad (phV K X W0) r i)
      fun i => pG W0 W1 H K X Gg No i + (1 / 2 : ℝ) • tad (phV K X W0) r i) (n : Fin 3) :
    (jointSpace K W0 X W1 H).functional G.lab Nk.lab (chiR χ R) n - 1 / 2 * (pai (jCellPt K.b) (kf Gg) P P) n =
      (mat (jCellPt K.b) (phV K X W0) (phQ K X W0) (wG W1 H K X No) (gg1 (jD1 K.b X) (tl No.lab)) (pG W0 W1 H K X Gg No) (kf Gg)
        (psi3 (jointLinkSites K.b) χ R) (psi2 (jointLinkSites K.b) χ R) r) n +
      ((-(1 / 2) : ℝ) • qd (jCellPt K.b) δ₁ (ln G.lab) + (1 / 2 : ℝ) • wqd (jCellPt K.b) (psi2 (jointLinkSites K.b) χ R) γ₁ (ln G.lab)) n := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have hN := kN_vx hb h.nm h.nc h.ne
  obtain ⟨hF, hf⟩ := func_cs (Sp := jointSpace K W0 X W1 H) (dS := jointLinkSites K.b) (cellMap_joint hb) hA (ghSm hb (tl Nk.lab)) hs
    (ψ' := psi3 (jointLinkSites K.b) χ R) (ψ₂ := psi2 (jointLinkSites K.b) χ R) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  have ed : gg2 (sD2 (jointSpace K W0 X W1 H)) (tl Nk.lab) = fun x => gg2 (jD2 K.b X) (tl No.lab) x + δ₁ x := funext hd
  have eg : gg1 (sD1 (jointSpace K W0 X W1 H)) (tl Nk.lab) = fun x => gg1 (jD1 K.b X) (tl No.lab) x + γ₁ x := funext hg
  rw [ed, eg] at hF
  rw [hf n, ed, eg]
  rw [hG] at hF ⊢
  have hm := fC_mat (p := pG W0 W1 H K X Gg No) (stJ K) (wV_vx W1 H 1) (gg2_vx hb hN (isWt_jointSite hb)) (gg1_vx hb hN (isWt_jointSite hb))
    (ker_vx (sok_jointLink hb) (finCell_jointLink hb) h.gm h.gc h.ge) hr (psi2_inv (sok_jointLink hb) R) (psi2_le hχ R) hF hP
  have hm' := congrArg (fun y : T3 => y n) hm
  simp only [T3.add_apply, T3.smul_apply] at hm' ⊢
  have key : ∀ a c : ℝ, a - 1 / 2 * c = a + -(1 / 2) * c := fun a c => by ring
  exact (key _ _).trans hm'

end YMFlow.M3.Proofs.Ends
