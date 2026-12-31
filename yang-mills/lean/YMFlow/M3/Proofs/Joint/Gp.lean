module

public import YMFlow.M3.Proofs.Joint.Sym
public import YMFlow.M3.Proofs.Joint.Minus

/-!
# x.joint, helper: kernels with the symmetries of a pair

The class `Gp` (the symmetries of a pair and polynomial growth) between the five spaces of labels: it is closed under
sums and adjoints and under products with the local kernels `Gs` (`Gd` and the inversion); associativity of a growing
kernel between two local ones; the families of l.kernels on the two lattices are in `Gp`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open YMFlow YMFlow.Lib.Ward

variable {N : ℕ} {X : Lie N} {b : ℕ} {κ κ₀ κ' κ'' : JSpace}

/-- A local kernel which commutes with the inversion. -/
structure Gs (X : Lie N) (b : ℕ) (κ κ' : JSpace) (F : TKer N κ.Ty κ'.Ty) : Prop where
  d : YMFlow.Lib.Resolvent.Gd X b κ κ' F
  i : F.CommInversion (κ.sites b) (κ'.sites b)

/-- A kernel with the symmetries of a pair and polynomial growth. -/
structure Gp (X : Lie N) (b : ℕ) (κ κ' : JSpace) (F : TKer N κ.Ty κ'.Ty) : Prop where
  mag : F.CommMagnetic X (κ.sites b) (κ'.sites b)
  col : F.CommColourX X
  inv : F.CommInversion (κ.sites b) (κ'.sites b)
  gr : GG (wS (κ.sites b)) (wS (κ'.sites b)) (tl F.lab)

theorem Gs.gp (hb : 1 ≤ b) {F : TKer N κ.Ty κ'.Ty} (h : Gs X b κ κ' F) : Gp X b κ κ' F :=
  ⟨h.d.mag, h.d.col, h.i, (Gd.loc (h := h.d)).gg (isWt_sites hb κ) (isWt_sites hb κ')⟩

theorem Gs.adj (hb : 1 ≤ b) {F : TKer N κ.Ty κ'.Ty} (h : Gs X b κ κ' F) : Gs X b κ' κ F.adj :=
  ⟨(Gd.adj (hF := h.d)) hb, Lib.Resolvent.ci_adj h.i⟩

theorem Gs.mul (hb : 1 ≤ b) {F : TKer N κ.Ty κ₀.Ty} {G : TKer N κ₀.Ty κ'.Ty} (hF : Gs X b κ κ₀ F)
    (hG : Gs X b κ₀ κ' G) : Gs X b κ κ' (F.mul G) := ⟨(Gd.mul (hF := hF.d)) hb hG.d, ci_mul hF.i hG.i⟩

theorem Gs.sub {F G : TKer N κ.Ty κ'.Ty} (hF : Gs X b κ κ' F) (hG : Gs X b κ κ' G) : Gs X b κ κ' (F - G) :=
  ⟨(Gd.sub (hF := hF.d)) hG.d, Lib.Resolvent.ci_sub hF.i hG.i⟩

theorem Gs.one (hb : 1 ≤ b) (κ : JSpace) [DecidableEq κ.Ty] : Gs X b κ κ (TKer.one : TKer N κ.Ty κ.Ty) :=
  ⟨gd_one hb κ, one_ci κ⟩

/-! ## Products -/

theorem Gs.nn_gp (hb : 1 ≤ b) {F : TKer N κ.Ty κ₀.Ty} {G : TKer N κ₀.Ty κ'.Ty} (hF : Gs X b κ κ₀ F)
    (hG : Gp X b κ₀ κ' G) : NN F G := fun p q =>
  nn_ll_gg (isWt_sites hb κ) (isWt_sites hb κ₀) (isWt_sites hb κ') (Gd.loc (h := hF.d)) hG.gr p q

theorem Gp.nn_gs (hb : 1 ≤ b) {F : TKer N κ.Ty κ₀.Ty} {G : TKer N κ₀.Ty κ'.Ty} (hF : Gp X b κ κ₀ F)
    (hG : Gs X b κ₀ κ' G) : NN F G := fun p q =>
  nn_gg_ll (isWt_sites hb κ) (isWt_sites hb κ₀) (isWt_sites hb κ') hF.gr (Gd.loc (h := hG.d)) p q

theorem Gs.mul_gp (hb : 1 ≤ b) {F : TKer N κ.Ty κ₀.Ty} {G : TKer N κ₀.Ty κ'.Ty} (hF : Gs X b κ κ₀ F)
    (hG : Gp X b κ₀ κ' G) : Gp X b κ κ' (F.mul G) := by
  have hs := hF.nn_gp hb hG
  have h := YMFlow.Lib.Resolvent.comm_mul hb hF.d.mag hF.d.col hG.mag hG.col hs.mulSummable
  refine ⟨h.1, h.2, ci_mul hF.i hG.inv, ?_⟩
  rw [NN.mul_lab hs]
  exact (Gd.loc (h := hF.d)).mm_gg (isWt_sites hb κ) (isWt_sites hb κ₀) (isWt_sites hb κ') hG.gr

theorem Gp.mul_gs (hb : 1 ≤ b) {F : TKer N κ.Ty κ₀.Ty} {G : TKer N κ₀.Ty κ'.Ty} (hF : Gp X b κ κ₀ F)
    (hG : Gs X b κ₀ κ' G) : Gp X b κ κ' (F.mul G) := by
  have hs := hF.nn_gs hb hG
  have h := YMFlow.Lib.Resolvent.comm_mul hb hF.mag hF.col hG.d.mag hG.d.col hs.mulSummable
  refine ⟨h.1, h.2, ci_mul hF.inv hG.i, ?_⟩
  rw [NN.mul_lab hs]
  exact hF.gr.mm_ll (isWt_sites hb κ) (isWt_sites hb κ₀) (isWt_sites hb κ') (Gd.loc (h := hG.d))

theorem Gp.add (hb : 1 ≤ b) {F G : TKer N κ.Ty κ'.Ty} (hF : Gp X b κ κ' F) (hG : Gp X b κ κ' G) :
    Gp X b κ κ' (F + G) :=
  ⟨YMFlow.Lib.Resolvent.commMagnetic_add hF.mag hG.mag, YMFlow.Lib.Resolvent.commColourX_add hF.col hG.col,
    Lib.Resolvent.ci_add hF.inv hG.inv, by rw [YMFlow.Lib.Resolvent.tl_add]; exact hF.gr.add (isWt_sites hb κ) (isWt_sites hb κ') hG.gr⟩

/-- Local – growing – local. -/
theorem assoc_sps (hb : 1 ≤ b) {F : TKer N κ.Ty κ₀.Ty} {G : TKer N κ₀.Ty κ'.Ty} {H : TKer N κ'.Ty κ''.Ty}
    (hF : Gs X b κ κ₀ F) (hG : Gp X b κ₀ κ' G) (hH : Gs X b κ' κ'' H) : (F.mul G).mul H = F.mul (G.mul H) :=
  YMFlow.Lib.Resolvent.assoc_of (hF.nn_gp hb hG) (hG.nn_gs hb hH) ((hF.mul_gp hb hG).nn_gs hb hH) (hF.nn_gp hb (hG.mul_gs hb hH))
    fun p q => trip_dgd (isWt_sites hb κ₀) (isWt_sites hb κ') ((Gd.loc (h := hF.d)).row (isWt_sites hb κ) p) hG.gr
      ((Gd.loc (h := hH.d)).col (isWt_sites hb κ'') q)

/-- Growing – local – local. -/
theorem assoc_pss (hb : 1 ≤ b) {F : TKer N κ.Ty κ₀.Ty} {G : TKer N κ₀.Ty κ'.Ty} {H : TKer N κ'.Ty κ''.Ty}
    (hF : Gp X b κ κ₀ F) (hG : Gs X b κ₀ κ' G) (hH : Gs X b κ' κ'' H) : (F.mul G).mul H = F.mul (G.mul H) :=
  YMFlow.Lib.Resolvent.assoc_of (hF.nn_gs hb hG) ((Gd.nn (hF := hG.d)) hb hH.d) ((hF.mul_gs hb hG).nn_gs hb hH) (hF.nn_gs hb (hG.mul hb hH))
    fun p q => trip_gld (isWt_sites hb κ₀) (isWt_sites hb κ') (hF.gr.row (isWt_sites hb κ) p) (Gd.loc (h := hG.d))
      ((Gd.loc (h := hH.d)).col (isWt_sites hb κ'') q)

/-- Local – local – growing. -/
theorem assoc_ssp (hb : 1 ≤ b) {F : TKer N κ.Ty κ₀.Ty} {G : TKer N κ₀.Ty κ'.Ty} {H : TKer N κ'.Ty κ''.Ty}
    (hF : Gs X b κ κ₀ F) (hG : Gs X b κ₀ κ' G) (hH : Gp X b κ' κ'' H) : (F.mul G).mul H = F.mul (G.mul H) :=
  YMFlow.Lib.Resolvent.assoc_of ((Gd.nn (hF := hF.d)) hb hG.d) (hG.nn_gp hb hH) ((hF.mul hb hG).nn_gp hb hH) (hF.nn_gp hb (hG.mul_gp hb hH))
    fun p q => trip_dlg (isWt_sites hb κ₀) (isWt_sites hb κ') ((Gd.loc (h := hF.d)).row (isWt_sites hb κ) p) (Gd.loc (h := hG.d)).1
      (hH.gr.col (isWt_sites hb κ'') q)

/-! ## The embeddings of the two spaces of fields -/

theorem gd_zero : YMFlow.Lib.Resolvent.Gd X b κ κ' (0 : TKer N κ.Ty κ'.Ty) := by
  refine ⟨fun u _ n s s' α β => ?_, fun n s s' => ?_, ⟨0, 1, one_pos, fun j s s' α β => ?_⟩⟩
  · have e : ∀ t, (0 : TKer N κ.Ty κ'.Ty).eval t ((κ.sites b).shift u s) ((κ'.sites b).shift u s') = 0 :=
      fun t => by simp [TKer.eval]
    simp only [e, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply, Pi.zero_apply]
    exact YMFlow.Lib.Taylor.taylorCoeff_zero_fun n
  · simp
  · have e : ∀ t, (0 : TKer N κ.Ty κ'.Ty).frame X (κ.sites b) (κ'.sites b) t s s' = 0 :=
      fun t => by simp [TKer.frame, TKer.eval]
    simp only [e, Matrix.zero_apply, YMFlow.Lib.Taylor.taylorCoeff_zero_fun, abs_zero, zero_mul, le_refl]

theorem Gs.zero : Gs X b κ κ' (0 : TKer N κ.Ty κ'.Ty) := ⟨gd_zero, fun n s s' => by simp⟩

theorem Gs.jcol {A : TKer N JSpace.fineL.Ty κ'.Ty} {B : TKer N JSpace.coarseL.Ty κ'.Ty}
    (hA : Gs X b .fineL κ' A) (hB : Gs X b .coarseL κ' B) : Gs X b .joint κ' (TKer.jcol A B) :=
  ⟨gd_jcol hA.d hB.d, ci_jcol hA.i hB.i⟩

/-- The embedding of the fine fields. -/
def Ef : TKer N JLink (Link ℤ) := TKer.jcol TKer.one 0

/-- The embedding of the coarse fields. -/
def Ec : TKer N JLink (Link ℤ) := TKer.jcol 0 TKer.one

theorem gs_Ef (hb : 1 ≤ b) : Gs X b .joint .fineL (Ef : TKer N JLink (Link ℤ)) := (Gs.one hb .fineL).jcol Gs.zero

theorem gs_Ec (hb : 1 ≤ b) : Gs X b .joint .coarseL (Ec : TKer N JLink (Link ℤ)) := Gs.zero.jcol (Gs.one hb .coarseL)

theorem mul_Ef_adj {S : Type} (F : TKer N S (Link ℤ)) : F.mul (Ef : TKer N JLink (Link ℤ)).adj = TKer.jrow F 0 := by
  unfold Ef
  rw [jcol_adj, YMFlow.Lib.Resolvent.adj_one, YMFlow.Lib.Resolvent.adj_zero', mul_jrow, YMFlow.Lib.Resolvent.mul_one', YMFlow.Lib.Resolvent.mul_zero']

theorem mul_Ec_adj {S : Type} (F : TKer N S (Link ℤ)) : F.mul (Ec : TKer N JLink (Link ℤ)).adj = TKer.jrow 0 F := by
  unfold Ec
  rw [jcol_adj, YMFlow.Lib.Resolvent.adj_one, YMFlow.Lib.Resolvent.adj_zero', mul_jrow, YMFlow.Lib.Resolvent.mul_one', YMFlow.Lib.Resolvent.mul_zero']

/-- Rows on the joint space. -/
theorem Gp.jrow (hb : 1 ≤ b) {A : TKer N κ.Ty JSpace.fineL.Ty} {B : TKer N κ.Ty JSpace.coarseL.Ty}
    (hA : Gp X b κ .fineL A) (hB : Gp X b κ .coarseL B) : Gp X b κ .joint (TKer.jrow A B) := by
  have e : TKer.jrow A B = A.mul (Ef : TKer N JLink (Link ℤ)).adj + B.mul (Ec : TKer N JLink (Link ℤ)).adj := by
    rw [mul_Ef_adj, mul_Ec_adj, jrow_add, add_zero, zero_add]
  rw [e]
  exact (hA.mul_gs hb ((gs_Ef hb).adj hb)).add hb (hB.mul_gs hb ((gs_Ec hb).adj hb))

theorem Gs.jrow (hb : 1 ≤ b) {A : TKer N κ.Ty JSpace.fineL.Ty} {B : TKer N κ.Ty JSpace.coarseL.Ty}
    (hA : Gs X b κ .fineL A) (hB : Gs X b κ .coarseL B) : Gs X b κ .joint (TKer.jrow A B) := by
  have h := ((hA.adj hb).jcol (hB.adj hb)).adj hb
  rwa [jcol_adj, YMFlow.Lib.SUChart.adj_adj_Compositions, YMFlow.Lib.SUChart.adj_adj_Compositions] at h

theorem jblock_eq_jcol (a b c d : TKer N (Link ℤ) (Link ℤ)) :
    TKer.jblock a b c d = TKer.jcol (TKer.jrow a b) (TKer.jrow c d) := by
  funext n s s'
  rcases s with s | s <;> rcases s' with s' | s' <;> rfl

/-- The fine block. -/
theorem Gs.blockF (hb : 1 ≤ b) {G : TKer N (Link ℤ) (Link ℤ)} (hG : Gs X b .fineL .fineL G) :
    Gs X b .joint .joint (TKer.jblock G 0 0 0) := by
  have e : TKer.jblock G 0 0 0 = (Ef : TKer N JLink (Link ℤ)).mul (G.mul (Ef : TKer N JLink (Link ℤ)).adj) := by
    rw [mul_Ef_adj]
    unfold Ef
    rw [jcol_mul_jrow]
    simp only [YMFlow.Lib.Resolvent.one_mul', YMFlow.Lib.Resolvent.zero_mul']
  rw [e]
  exact (gs_Ef hb).mul hb (hG.mul hb ((gs_Ef hb).adj hb))

/-- The coarse block. -/
theorem gs_blockC (hb : 1 ≤ b) : Gs X b .joint .joint (TKer.jblock 0 0 0 TKer.one : TKer N JLink JLink) := by
  have e : (TKer.jblock 0 0 0 TKer.one : TKer N JLink JLink) =
      (Ec : TKer N JLink (Link ℤ)).mul (TKer.one.mul (Ec : TKer N JLink (Link ℤ)).adj) := by
    rw [mul_Ec_adj]
    unfold Ec
    rw [jcol_mul_jrow]
    simp only [YMFlow.Lib.Resolvent.one_mul', YMFlow.Lib.Resolvent.zero_mul']
  rw [e]
  exact (gs_Ec hb).mul hb ((Gs.one hb .coarseL).mul hb ((gs_Ec hb).adj hb))

/-! ## The families of l.kernels -/

theorem gp_of_fund {S S' : JSpace} {F : TKer N S.Ty S'.Ty} (hM : F.CommMagnetic X (S.sites b) (S'.sites b))
    (hC : F.CommCentraliser X) (hI : F.CommInversion (S.sites b) (S'.sites b))
    (hP : F.PolyGrowth (S.sites b) (S'.sites b)) : Gp X b S S' F :=
  ⟨hM, YMFlow.Lib.SUChart.commColourX_of_commCentraliser hC, hI, gg_of_poly hP⟩

/-- Growth in coarse units from growth in fine units. -/
theorem gg_fine {S S' : Type} (hb : 1 ≤ b) {dS dSf : SiteData S} {dS' dSf' : SiteData S'}
    (h1 : ∀ s, dSf.pos s = (b : ℝ)⁻¹ • dS.pos s) (h2 : ∀ s, dSf'.pos s = (b : ℝ)⁻¹ • dS'.pos s) {F : TKer N S S'}
    (h : GG (wS dS) (wS dS') (tl F.lab)) : GG (wS dSf) (wS dSf') (tl F.lab) := by
  obtain ⟨K, C, hC, h⟩ := h
  refine ⟨K, C * ((b : ℝ) ^ K * (b : ℝ) ^ K), by positivity, fun p q => (h p q).trans ?_⟩
  have e1 : wS dS p ≤ b * wS dSf p := by
    unfold wS; rw [h1]; exact YMFlow.Lib.Resolvent.one_add_enorm4_le hb _
  have e2 : wS dS' q ≤ b * wS dSf' q := by
    unfold wS; rw [h2]; exact YMFlow.Lib.Resolvent.one_add_enorm4_le hb _
  have p1 := YMFlow.Lib.Resolvent.wS_nonneg dS p
  have p2 := YMFlow.Lib.Resolvent.wS_nonneg dS' q
  have p3 := p1.trans e1
  calc C * (wS dS p ^ K * wS dS' q ^ K) ≤ C * ((b * wS dSf p) ^ K * (b * wS dSf' q) ^ K) := by gcongr
    _ = _ := by rw [mul_pow, mul_pow]; ring

end YMFlow.M3.Proofs.Joint
