module

public import YMFlow.Lib.Ward.RV10
public import YMFlow.M3.Proofs.Graphs.Pair

/-!
# x.graphs, stage 4i: the symmetries of the pair

A matrix `U` on the fields and a matrix `V` on the gauge parameters which intertwine `𝒦`, `𝒟`, `𝒟*` and `J` (`Sy`)
intertwine `𝒢` and `𝒩` (`pair_comm`). The magnetic translations by the vectors of `bℤ⁴` (`sy_mag`), `ad_X` (`sy_col`)
and the inversion (`sy_inv`) are such.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward CategoryTheory
open scoped Classical

/-! ## Algebra -/

section Alg

variable {F P : WTy}

/-- **The matrices which intertwine the data intertwine the pair.** -/
theorem pair_comm {K G : F ⟶ F} {D : F ⟶ P} {J S : P ⟶ P} (h : LapInv D J S) (hK : tr' K = K) (hG : tr' G = G)
    (hDG : tr' D ≫ G = 0) (h1 : G ≫ K + D ≫ S ≫ tr' D = 𝟙 F) {U : F ⟶ F} {V : P ⟶ P} (kU : K ≫ U = U ≫ K)
    (dV : D ≫ V = U ≫ D) (dU : tr' D ≫ U = V ≫ tr' D) (jV : J ≫ V = V ≫ J) :
    G ≫ U = U ≫ G ∧ (S ≫ tr' D) ≫ U = V ≫ S ≫ tr' D := by
  have kU' : ∀ {Z : WTy} (f : F ⟶ Z), K ≫ U ≫ f = U ≫ K ≫ f := fun f => by rw [← Category.assoc, kU, Category.assoc]
  have dV' : ∀ {Z : WTy} (f : P ⟶ Z), D ≫ V ≫ f = U ≫ D ≫ f := fun f => by rw [← Category.assoc, dV, Category.assoc]
  have dU' : ∀ {Z : WTy} (f : F ⟶ Z), tr' D ≫ U ≫ f = V ≫ tr' D ≫ f := fun f => by rw [← Category.assoc, dU, Category.assoc]
  have iv : ∀ {Z : WTy} (f : P ⟶ Z), S ≫ tr' D ≫ D ≫ f = J ≫ f := fun f => by
    rw [← h.inv, Category.assoc, Category.assoc]
  have jV' : ∀ {Z : WTy} (f : P ⟶ Z), J ≫ V ≫ f = V ≫ J ≫ f := fun f => by rw [← Category.assoc, jV, Category.assoc]
  have sV : S ≫ V = V ≫ S := by
    calc S ≫ V = S ≫ V ≫ J := by rw [← jV, ← Category.assoc, h.SJ]
      _ = S ≫ V ≫ tr' D ≫ D ≫ S := by rw [LapInv.inv' h]
      _ = S ≫ tr' D ≫ D ≫ V ≫ S := by rw [dV', dU']
      _ = V ≫ S := by rw [iv, jV', LapInv.JS h]
  have hGD : G ≫ D = 0 := by have := congrArg tr' hDG; rwa [tr'_comp, hG, tr'_tr', tr'_zero] at this
  have h2 : K ≫ G + D ≫ S ≫ tr' D = 𝟙 F := by
    have := congrArg tr' h1
    rwa [tr'_add, tr'_comp, tr'_comp, tr'_comp, tr'_tr', hK, hG, h.sym, tr'_id, Category.assoc] at this
  have h3 : G ≫ K = 𝟙 F - D ≫ S ≫ tr' D := eq_sub_of_add_eq h1
  constructor
  · calc G ≫ U = G ≫ U ≫ (K ≫ G + D ≫ S ≫ tr' D) := by rw [h2, Category.comp_id]
      _ = (G ≫ K) ≫ U ≫ G + (G ≫ D) ≫ V ≫ S ≫ tr' D := by
        rw [Preadditive.comp_add, Preadditive.comp_add, ← kU', ← dV', Category.assoc, Category.assoc]
      _ = U ≫ G := by
        rw [hGD, Limits.zero_comp, add_zero, h3, Preadditive.sub_comp, Category.id_comp, Category.assoc, Category.assoc,
          dU', hDG, Limits.comp_zero, Limits.comp_zero, Limits.comp_zero, sub_zero]
  · rw [Category.assoc, dU, ← Category.assoc, sV, Category.assoc]

/-- For an orthogonal `U` and `V` the relation for `𝒟*` follows. -/
theorem dU_of_orth {D : F ⟶ P} {U : F ⟶ F} {V : P ⟶ P} (uu : tr' U ≫ U = 𝟙 F) (vv : V ≫ tr' V = 𝟙 P)
    (dV : D ≫ V = U ≫ D) : tr' D ≫ U = V ≫ tr' D := by
  have h := congrArg tr' dV
  rw [tr'_comp, tr'_comp] at h
  calc tr' D ≫ U = (V ≫ tr' V) ≫ tr' D ≫ U := by rw [vv, Category.id_comp]
    _ = V ≫ (tr' V ≫ tr' D) ≫ U := by simp only [Category.assoc]
    _ = V ≫ tr' D := by rw [h, Category.assoc, uu, Category.comp_id]

end Alg

/-! ## Block matrices -/

section Blocks

variable {N : ℕ} {S S' : Type}

/-- The blocks of an intertwining relation. -/
theorem blk_of_itw {sh : S → S} {sg : S' → S'} (hsh : Function.Injective sh)
    {R : S → Matrix (LieIdx N) (LieIdx N) T3} {R' : S' → Matrix (LieIdx N) (LieIdx N) T3}
    {A : S × LieIdx N → S' × LieIdx N → T3} (h : Itw (Um sh R) (Um sg R') A A) (s : S) (s' : S') :
    blk A (sh s) (sg s') * R' s' = R s * blk A s s' := by
  funext a b
  have h1 := congrFun (congrFun h (sh s, a)) (s', b)
  rw [mm_Um, Um_mm hsh] at h1
  exact h1

/-- The matrix of an orthogonal block matrix. -/
def mO {w : S × LieIdx N → ℝ} (hw : IsWt w) {U : S × LieIdx N → S × LieIdx N → T3} {su} (h : Ort w U su) :
    WTy.of w hw ⟶ WTy.of w hw := ⟨U, h.ll⟩

theorem mO_l {w : S × LieIdx N → ℝ} (hw : IsWt w) {U : S × LieIdx N → S × LieIdx N → T3} {su} (h : Ort w U su) :
    tr' (mO hw h) ≫ mO hw h = 𝟙 _ := hom_ext h.l

theorem mO_r {w : S × LieIdx N → ℝ} (hw : IsWt w) {U : S × LieIdx N → S × LieIdx N → T3} {su} (h : Ort w U su) :
    mO hw h ≫ tr' (mO hw h) = 𝟙 _ := hom_ext h.r

/-- **The magnetic covariance from the blocks.** -/
theorem mag_of_blk (X : Lie N) {L : Pt ℤ → Prop} {dS : SiteData S} {dS' : SiteData S'} {F : TKer N S S'}
    (h : ∀ u, L u → ∀ s s', blk (tl F.lab) (dS.shift u s) (dS'.shift u s') * Rm X dS' u s' = Rm X dS u s * blk (tl F.lab) s s') :
    F.CommMagneticBy X L dS dS' := fun u hu n s s' α β => by
  have h1 : eM X u (dS.pos s) * blk (tl F.lab) (dS.shift u s) (dS'.shift u s') * (eM X u (dS'.pos s')).transpose =
      blk (tl F.lab) s s' := by
    have h2 := h u hu s s'
    unfold Rm at h2
    rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, eM_mul_transpose, Matrix.one_mul]
  have p : ∀ (y : Dir → ℝ) a b, ContDiffAt ℝ 2 (fun t => YMFlow.Lib.Taylor.phT X t u y a b) 0 := fun y a b =>
    (contDiff_phT X u y a b).contDiffAt
  have q : ∀ a b, ContDiffAt ℝ 2 (fun t => F.eval t (dS.shift u s) (dS'.shift u s') a b) 0 := fun a b =>
    (contDiff_eval F _ _ a b).contDiffAt
  have h3 := congrFun (congrFun h1 α) β
  have e : tT (fun t => ∑ d, (∑ c, YMFlow.Lib.Taylor.phT X t u (dS.pos s) α c * F.eval t (dS.shift u s) (dS'.shift u s') c d) *
      YMFlow.Lib.Taylor.phT X t u (dS'.pos s') β d) = tl F.lab (s, α) (s', β) := by
    rw [tT_sum _ _ fun d => (ContDiffAt.sum fun c _ => (p _ α c).mul (q c d)).mul (p _ β d)]
    refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_) h3
    rw [tT_mul (ContDiffAt.sum fun c _ => (p _ α c).mul (q c d)) (p _ β d), tT_sum _ _ fun c => (p _ α c).mul (q c d)]
    refine congrArg₂ (· * ·) (Finset.sum_congr rfl fun c _ => ?_) rfl
    rw [tT_mul (p _ α c) (q c d), tT_eval]
    rfl
  refine Eq.trans ?_ (congrArg (fun a : T3 => a n) e)
  rw [tT_apply]
  refine congrArg (taylorCoeff n) (funext fun t => ?_)
  rw [magPhase_eq, magPhase_neg_eq, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun d _ => by rw [Matrix.mul_apply]; rfl

end Blocks

/-! ## The symmetries -/

section Sym

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N)

/-- The matrices `U`, `V` intertwine the data of the fine lattice. -/
structure Sy (U : Fw N ⟶ Fw N) (V : Gw N ⟶ Gw N) : Prop where
  k : mK K W0 X ≫ U = U ≫ mK K W0 X
  d : mD K.b X ≫ V = U ≫ mD K.b X
  du : tr' (mD K.b X) ≫ U = V ≫ tr' (mD K.b X)
  j : mJ N K.b ≫ V = V ≫ mJ N K.b

theorem eK_joint (e e' : Link ℤ) (α β : LieIdx N) :
    eK K W0 X (e, α) (e', β) = T3.mk (jointPhiVert K W0 X fun r => ((![.inl e, .inl e'] : Fin 2 → JLink) r, ![α, β] r)) := by
  unfold eK
  rw [fine_joint]
  refine congrArg (fun is => T3.mk (jointPhiVert K W0 X is)) (funext fun r => ?_)
  fin_cases r <;> rfl

/-- The sites of the fine lattice under the translation by a vector of `bℤ⁴`. -/
theorem coarse_of {b : ℕ} {v : Pt ℤ} (hv : InCoarseZ b v) : ∃ u : Pt ℤ, coarseZ b u = v := by
  choose u hu using hv
  exact ⟨u, funext fun i => (hu i).symm⟩

theorem eK_shift (u : Pt ℤ) (e e' : Link ℤ) (α β : LieIdx N) :
    eK K W0 X (linkSites.shift (coarseZ K.b u) e, α) (linkSites.shift (coarseZ K.b u) e', β) =
      ∑ a, ∑ b, (eM (fineX K.b X) (coarseZ K.b u) (midpt e) a α * eM (fineX K.b X) (coarseZ K.b u) (midpt e') b β) *
        eK K W0 X (e, a) (e', b) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have h := (vok_jointPhiVert K X W0 1).cv () u ![.inl e, .inl e'] ![α, β]
  rw [sum_fin2] at h
  simp only [eK_joint]
  refine Eq.trans (congrArg (fun is => T3.mk (jointPhiVert K W0 X is)) (funext fun r => ?_)) (h.trans
    (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_))
  · fin_cases r <;> rfl
  · rw [Fin.prod_univ_two]
    have e1 : ∀ (f : Link ℤ) (a α : LieIdx N), eM (fineX K.b X) (coarseZ K.b u) (midpt f) a α =
        tT fun t => YMFlow.Lib.Taylor.phT X t u ((jointLinkSites K.b).pos (.inl f)) a α := fun f a α => by
      show (tT fun t => _) = _
      exact congrArg tT (funext fun t => by rw [phT_fine hb]; rfl)
    rw [e1, e1]
    rfl

theorem eK_rot (e e' : Link ℤ) (α β : LieIdx N) :
    ∑ γ, adMat X α γ • eK K W0 X (e, γ) (e', β) = ∑ γ, adMat X γ β • eK K W0 X (e, α) (e', γ) := by
  refine T3.ext fun n => ?_
  have h : ∀ (x : ℝ) (α : Fin 2 → LieIdx N), ∑ β : Fin 2 → LieIdx N, (∏ r, YMFlow.Lib.SUChart.Ex X x (β r) (α r)) *
      eK K W0 X (e, β 0) (e', β 1) n = eK K W0 X (e, α 0) (e', α 1) n := fun x α => by
    have h1 := congrArg (fun a : T3 => a n) ((vok_jointPhiVert K X W0 1).rot () x ![.inl e, .inl e'] α)
    simp only [T3.finset_sum_apply, T3.smul_apply] at h1
    have q : ∀ α : Fin 2 → LieIdx N, (T3.mk (jointPhiVert K W0 X fun r => ((![.inl e, .inl e'] : Fin 2 → JLink) r, α r))) =
        eK K W0 X (e, α 0) (e', α 1) := fun α => by
      rw [eK_joint]
      refine congrArg (fun is => T3.mk (jointPhiVert K W0 X is)) (funext fun r => ?_)
      fin_cases r <;> rfl
    simpa only [q] using h1
  have h2 := ad_of_rot (X := X) (g := fun β : Fin 2 → LieIdx N => eK K W0 X (e, β 0) (e', β 1) n) h ![α, β]
  rw [Fin.sum_univ_two] at h2
  have ha : ∀ a b, adMat X a b = -adMat X b a := fun a b => by
    have := congrFun (congrFun (YMFlow.Lib.SUChart.adMat_transpose X) b) a
    simpa using this
  simp only [T3.finset_sum_apply, T3.smul_apply]
  simp only [Function.update_self, Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, one_ne_zero, zero_ne_one,
    not_false_eq_true, Function.update_of_ne] at h2
  simp only [ha α, neg_mul, Finset.sum_neg_distrib]
  linarith

theorem eK_inv (e e' : Link ℤ) (α β : LieIdx N) :
    eK K W0 X (linkSites.inv e, α) (linkSites.inv e', β) = eK K W0 X (e, α) (e', β) := by
  have h := inv_jointPhiVert K X W0 1 ![.inl e, .inl e'] ![α, β]
  rw [Fin.prod_univ_two] at h
  simp only [eK_joint]
  refine Eq.trans (congrArg (fun is => T3.mk (jointPhiVert K W0 X is)) (funext fun r => ?_)) (h.trans ?_)
  · fin_cases r <;> rfl
  · rw [show (jointLinkSites K.b).invSign ((![.inl e, .inl e'] : Fin 2 → JLink) 0) *
      (jointLinkSites K.b).invSign ((![.inl e, .inl e'] : Fin 2 → JLink) 1) = 1 by norm_num [jointLinkSites], one_smul]

/-! ### Translations -/

theorem blk_sum (P B Q : Matrix (LieIdx N) (LieIdx N) T3) (α β : LieIdx N) :
    (P.transpose * B * Q) α β = ∑ a, ∑ b, (P a α * Q b β) * B a b := by
  rw [Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by rw [Matrix.transpose_apply]; ring

/-- The projection on the internal functions commutes with the block matrices of a map which preserves `bℤ⁴`. -/
theorem J_Um {sh : Pt ℤ → Pt ℤ} {R : Pt ℤ → Matrix (LieIdx N) (LieIdx N) T3} {V : Gw N ⟶ Gw N} (hV : V.m = Um sh R) {b : ℕ}
    (h : ∀ x, InCoarseZ b (sh x) ↔ InCoarseZ b x) : mJ N b ≫ V = V ≫ mJ N b := hom_ext (funext fun p => funext fun q => by
  rw [mJ, pr_comp, comp_pr, hV]
  by_cases e : p.1 = sh q.1
  · have : InCoarseZ b p.1 ↔ InCoarseZ b q.1 := by rw [e]; exact h _
    by_cases hq : InCoarseZ b q.1
    · rw [if_neg (not_not.2 hq), if_neg (not_not.2 (this.2 hq))]
    · rw [if_pos hq, if_pos fun h' => hq (this.1 h')]
  · rw [Um_off sh R p q e, ite_self, ite_self])

/-- The entries of `𝒟` on the internal functions. -/
theorem blk_fineD (b : ℕ) (e : Link ℤ) (x : Pt ℤ) :
    blk (tl (fineD b X).lab) e x = if InCoarseZ b x then 0 else blk (tl (Dker0 (fineX b X)).lab) e x := by
  funext α β
  refine T3.ext fun n => ?_
  show (fineD b X) n e x α β = _
  unfold fineD
  split_ifs <;> rfl

/-- **The magnetic translations by the vectors of `bℤ⁴`.** -/
theorem sy_mag (u : Pt ℤ) : Sy K W0 X (mO isWt_link (sok_link.ort isWt_link (fineX K.b X) (coarseZ K.b u)))
    (mO isWt_pt (sok_pt.ort isWt_pt (fineX K.b X) (coarseZ K.b u))) := by
  set v := coarseZ K.b u with hv
  have hvc : InCoarseZ K.b v := fun i => ⟨u i, rfl⟩
  have hd : mD K.b X ≫ mO isWt_pt (sok_pt.ort isWt_pt (fineX K.b X) v) =
      mO isWt_link (sok_link.ort isWt_link (fineX K.b X) v) ≫ mD K.b X := by
    refine hom_ext (itw_of_blk (sok_link.bij v) fun e x => ?_)
    have hx : InCoarseZ K.b (ptSites.shift v x) ↔ InCoarseZ K.b x := inCoarseZ_add hvc
    rw [mD_lab, blk_fineD, blk_fineD]
    by_cases h : InCoarseZ K.b x
    · rw [if_pos h, if_pos (hx.2 h), Matrix.zero_mul, Matrix.mul_zero]
    · rw [if_neg h, if_neg fun q => h (hx.1 q)]
      have hm : (Dker0 (fineX K.b X)).CommMagnetic (fineX K.b X) linkSites ptSites :=
        YMFlow.Lib.Resolvent.commMagnetic_adj YMFlow.Lib.Torus.shiftPos_pt YMFlow.Lib.Torus.shiftPos_link
          (YMFlow.Lib.SUChart.commMagnetic_adj _) (YMFlow.Lib.SUChart.commColourX_adj _)
      exact blk_of_itw (sok_link.bij v).1 (mag_itw _ hm trivial (sok_link.bij v)) e x
  refine ⟨hom_ext (itw_of_blk (sok_link.bij v) fun e e' => ?_), hd, dU_of_orth (mO_l _ _) (mO_r _ _) hd,
    J_Um rfl fun x => inCoarseZ_add hvc⟩
  have h1 : blk (mK K W0 X).m (linkSites.shift v e) (linkSites.shift v e') =
      (eM (fineX K.b X) v (midpt e)).transpose * blk (mK K W0 X).m e e' * eM (fineX K.b X) v (midpt e') := by
    funext α β
    rw [blk_sum]
    exact eK_shift K W0 X u e e' α β
  rw [h1]
  show _ * (eM (fineX K.b X) v (midpt e')).transpose = (eM (fineX K.b X) v (midpt e)).transpose * _
  rw [Matrix.mul_assoc, eM_mul_transpose, Matrix.mul_one]

/-! ### Colours -/

/-- The block matrix of `ad_X`. -/
def cR (X : Lie N) : Matrix (LieIdx N) (LieIdx N) T3 := Matrix.of fun a b => adMat X a b • (1 : T3)

theorem ll_cR {S : Type} (dS : SiteData S) : LL (wS dS) (wS dS) (Um id fun _ => cR X) := by
  refine ll_of_dist (m := 0) fun k => ⟨3 * ∑ a, ∑ b, |adMat X a b|, by positivity, fun p q => ?_⟩
  rw [pow_zero, mul_one]
  by_cases h : p.1 = q.1
  · have h1 : Um id (fun _ => cR X) p q = adMat X p.2 q.2 • (1 : T3) := if_pos h
    have h2 : dd (dS.pos p.1) (dS.pos q.1) = 1 := by
      rw [h]; unfold dd; rw [sub_self]; simp [enorm4, esq]
    rw [h1, h2, one_pow, mul_one]
    refine (n3_smul_one _).trans ?_
    have h3 : |adMat X p.2 q.2| ≤ ∑ b, |adMat X p.2 b| :=
      Finset.single_le_sum (f := fun b => |adMat X p.2 b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
    have h4 : ∑ b, |adMat X p.2 b| ≤ ∑ a, ∑ b, |adMat X a b| :=
      Finset.single_le_sum (f := fun a => ∑ b, |adMat X a b|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ _)
    linarith
  · rw [Um_off id _ p q h, n3_zero, zero_mul]; positivity

/-- `ad_X` on the fields. -/
def mCF : Fw N ⟶ Fw N := ⟨Um id fun _ => cR X, ll_cR X linkSites⟩

/-- `ad_X` on the gauge parameters. -/
def mCG : Gw N ⟶ Gw N := ⟨Um id fun _ => cR X, ll_cR X ptSites⟩

theorem tp_cR {S : Type} : tp (Um (id : S → S) fun _ => cR X) = fun p q => -Um (id : S → S) (fun _ => cR X) p q := by
  funext p q
  show Um id (fun _ => cR X) q p = _
  by_cases h : p.1 = q.1
  · have h1 : Um id (fun _ => cR X) p q = adMat X p.2 q.2 • (1 : T3) := if_pos h
    have h2 : Um id (fun _ => cR X) q p = adMat X q.2 p.2 • (1 : T3) := if_pos h.symm
    have h3 : adMat X q.2 p.2 = -adMat X p.2 q.2 := by
      have := congrFun (congrFun (YMFlow.Lib.SUChart.adMat_transpose X) p.2) q.2
      simpa using this
    rw [h1, h2, h3, neg_smul]
  · rw [Um_off id _ p q h, Um_off id _ q p fun q' => h q'.symm, neg_zero]

/-- A kernel commutes with `ad_X` when its blocks do. -/
theorem cR_blk {S S' : Type} {A : S × LieIdx N → S' × LieIdx N → T3} (Y : Lie N) (s : S) (s' : S') :
    blk A s s' * cR Y = cR Y * blk A s s' ↔ ∀ n : Fin 3, (Matrix.of fun α β => A (s, α) (s', β) n) * adMat Y =
      adMat Y * Matrix.of fun α β => A (s, α) (s', β) n := by
  have h1 : ∀ α β (n : Fin 3), (blk A s s' * cR Y) α β n = ((Matrix.of fun α β => A (s, α) (s', β) n) * adMat Y) α β := fun α β n => by
    rw [Matrix.mul_apply, Matrix.mul_apply, T3.finset_sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    show (A (s, α) (s', a) * adMat Y a β • (1 : T3)) n = _
    rw [mul_smul_comm, mul_one, T3.smul_apply, mul_comm]; rfl
  have h2 : ∀ α β (n : Fin 3), (cR Y * blk A s s') α β n = (adMat Y * Matrix.of fun α β => A (s, α) (s', β) n) α β := fun α β n => by
    rw [Matrix.mul_apply, Matrix.mul_apply, T3.finset_sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    show (adMat Y α a • (1 : T3) * A (s, a) (s', β)) n = _
    rw [smul_one_mul_T3, T3.smul_apply]; rfl
  constructor
  · intro h n
    funext α β
    rw [← h1, ← h2, h]
  · intro h
    funext α β
    refine T3.ext fun n => ?_
    rw [h1, h2, h n]

/-- **The conjugation by `exp(sX)`.** -/
theorem sy_col : Sy K W0 X (mCF (fineX K.b X)) (mCG (fineX K.b X)) := by
  have hd : mD K.b X ≫ mCG (fineX K.b X) = mCF (fineX K.b X) ≫ mD K.b X := by
    refine hom_ext (itw_of_blk (sh := id) (sg := id) (R := fun _ => cR (fineX K.b X)) (R' := fun _ => cR (fineX K.b X))
      (A' := tl (fineD K.b X).lab) (A := tl (fineD K.b X).lab) Function.bijective_id fun e x => ?_)
    show blk (tl (fineD K.b X).lab) e x * _ = _ * blk (tl (fineD K.b X).lab) e x
    rw [blk_fineD]
    split_ifs
    · rw [Matrix.zero_mul, Matrix.mul_zero]
    · exact (cR_blk _ _ _).2 fun n => (YMFlow.Lib.Resolvent.commColourX_adj (YMFlow.Lib.SUChart.commColourX_adj _) n e x).symm
  refine ⟨hom_ext (itw_of_blk (sh := id) (sg := id) (R := fun _ => cR (fineX K.b X)) (R' := fun _ => cR (fineX K.b X))
    (A' := eK K W0 X) (A := eK K W0 X) Function.bijective_id fun e e' => ?_), hd, ?_,
    J_Um (sh := id) (R := fun _ => cR (fineX K.b X)) rfl fun x => Iff.rfl⟩
  · show blk (eK K W0 X) e e' * _ = _ * blk (eK K W0 X) e e'
    refine (cR_blk _ _ _).2 fun n => ?_
    unfold fineX
    rw [YMFlow.Lib.SUChart.adMat_smul, Matrix.mul_smul, Matrix.smul_mul]
    refine congrArg _ ?_
    funext α β
    have h := congrArg (fun a : T3 => a n) (eK_rot K W0 X e e' α β)
    simp only [T3.finset_sum_apply, T3.smul_apply] at h
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact (Finset.sum_congr rfl fun a _ => mul_comm _ _).trans h.symm
  · have h := congrArg tr' hd
    rw [tr'_comp, tr'_comp] at h
    have e1 : tr' (mCG (fineX K.b X)) = -mCG (fineX K.b X) := hom_ext (by rw [neg_m]; exact tp_cR _)
    have e2 : tr' (mCF (fineX K.b X)) = -mCF (fineX K.b X) := hom_ext (by rw [neg_m]; exact tp_cR _)
    rw [e1, e2, Preadditive.neg_comp, Preadditive.comp_neg, neg_inj] at h
    exact h.symm

end Sym

end YMFlow.M3.Proofs.Graphs
