module

public import YMFlow.M3.Proofs.Kernels.KFrame
public import YMFlow.Lib.Resolvent.RS1

/-!
# l.kernels, helper: the identities and the symmetries of `𝒢` and `𝒮`

From the properties of the frame coefficients `g` on `Us` (`GData`) to the kernels `GK g`, `SK g`: the identities
(e.kernelid), the summability conditions and the symmetries.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius

namespace YMFlow.M3.Proofs.Kernels

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ} {S S' S'' : Type}

/-- `𝒢`. -/
def GK (X : Lie N) (g : ℕ → Us → Us → LieEnd N) : TKer N (Link ℤ) (Link ℤ) :=
  Lib.Resolvent.frameK X linkSites linkSites fun n e e' => g n (eL e) (eL e')

/-- `𝒮`. -/
def SK (X : Lie N) (g : ℕ → Us → Us → LieEnd N) : TKer N (Pt ℤ) (Pt ℤ) :=
  Lib.Resolvent.frameK X ptSites ptSites fun n x x' => g n (eP x) (eP x')

/-- The properties of the frame coefficients. -/
structure GData (W : LocalTerms N c Cj) (X : Lie N) (g : ℕ → Us → Us → LieEnd N) : Prop where
  tr : ∀ n u u', g n u' u = (g n u u').transpose
  com : ∀ n u u', Commute (g n u u') (adMat X)
  sh : ∀ n z u u', g n (padS.shift z u) (padS.shift z u') = g n u u'
  iv : ∀ n u u', g n (padS.inv u) (padS.inv u') = g n u u'
  gro : Gro g
  pg : ∀ m ≤ 2, ∀ u u'', Lib.Resolvent.conv X padS padS padS (pU W X) g m u u'' = if m = 0 ∧ u = u'' then 1 else 0
  gv : ∀ m ≤ 2, ∀ u u'', Lib.Resolvent.conv X padS padS padS g (vU N) m u u'' = Lib.Resolvent.conv X padS padS padS (vU N) g m u u''
  cent : ∀ k : SU N, adSU k X = X → ∀ n u u', Commute (adSUMat k) (g n u u')
  perm : ∀ (π : Equiv.Perm Dir) u u', g 0 (padS.perm π u) (padS.perm π u') = g 0 u u'
  refl : ∀ (k : Dir) u u', (padS.reflSign k u * padS.reflSign k u') • g 0 (padS.refl k u) (padS.refl k u') = g 0 u u'
  col : ∀ u u', ∃ r : ℝ, g 0 u u' = r • (1 : LieEnd N)

/-! ## Finite range of `𝒟` -/

/-! ## The identities -/

section Ident

variable {W : LocalTerms N c Cj} {X : Lie N} {g : ℕ → Us → Us → LieEnd N}

/-- `𝒫`. -/
abbrev PK (W : LocalTerms N c Cj) (X : Lie N) : TKer N (Link ℤ) (Link ℤ) := Kker W X + (Dker0 X).mul (Dker0 X).adj

lemma pU_com (W : LocalTerms N c Cj) (hX : ‖X‖ ≤ 1) (k : ℕ) (u u' : Us) : Commute (pU W X k u u') (adMat X) :=
  ((cmP_adMat W hX).pU hX k u u').symm

lemma rowM_pU (W : LocalTerms N c Cj) (hX : ‖X‖ ≤ 1) : RowM (pU W X) := rowM_of_momK (tik_pU W hX) (momK_pU W hX)

lemma PK_adj (hX : ‖X‖ ≤ 1) : (PK W X).adj = PK W X := by
  rw [PK, P_frame W hX, adj_frame _ _ fun k s s' => pU_com W hX k _ _]
  congr 1; funext n e e'
  exact (pU_transpose W hX n (eL e') (eL e)).symm

lemma LK_adj (X : Lie N) : ((Dker0 X).adj.mul (Dker0 X)).adj = (Dker0 X).adj.mul (Dker0 X) := by
  rw [Lib.SUChart.adj_mul_Kernels, Lib.SUChart.adj_adj_Compositions]

lemma GData.G_adj (H : GData W X g) : (GK X g).adj = GK X g := by
  rw [GK, adj_frame _ _ fun k s s' => H.com k _ _]
  congr 1; funext n e e'
  exact (H.tr n (eL e') (eL e)).symm

lemma GData.S_adj (H : GData W X g) : (SK X g).adj = SK X g := by
  rw [SK, adj_frame _ _ fun k s s' => H.com k _ _]
  congr 1; funext n e e'
  exact (H.tr n (eP e') (eP e)).symm

lemma pos_L (e : Link ℤ) : linkSites.pos e = padS.pos (eL e) := (pos_eL e).symm

lemma pos_P (x : Pt ℤ) : ptSites.pos x = padS.pos (eP x) := (pos_eP x).symm

/-- `𝒫𝒢 = 1`. -/
theorem GData.PG (H : GData W X g) (hX : ‖X‖ ≤ 1) : (PK W X).MulSummable (GK X g) ∧ (PK W X).mul (GK X g) = TKer.one := by
  rw [PK, P_frame W hX, GK]
  obtain ⟨h1, h2⟩ := Lib.Resolvent.frameK_mul linkSites linkSites linkSites (f := fun n e e' => pU W X n (eL e) (eL e'))
    (g := fun n e e' => g n (eL e) (eL e')) (fun k s s' => pU_com W hX k _ _)
    ((FSum.res (h := (fsum_row (rowM_pU W hX) H.gro))) pos_L eL_inj)
  refine ⟨h1, h2.trans ?_⟩
  rw [← one_frame X linkSites]
  refine frameK_congr X _ _ fun m hm => ?_
  funext e e''
  rw [conv_res X pos_L pos_L pos_L eL_inj (fun s s'' a b u hu => by
    obtain ⟨x, rfl⟩ := range_eL hu
    rw [eL, pU_LP, Matrix.zero_mul]), H.pg m hm]
  simp only [eL_inj.eq_iff]

/-- `𝒟*𝒟𝒮 = 1`. -/
theorem GData.LS (H : GData W X g) (hX : ‖X‖ ≤ 1) : ((Dker0 X).adj.mul (Dker0 X)).MulSummable (SK X g) ∧
    ((Dker0 X).adj.mul (Dker0 X)).mul (SK X g) = TKer.one := by
  rw [L_frame W X, SK]
  obtain ⟨h1, h2⟩ := Lib.Resolvent.frameK_mul ptSites ptSites ptSites (f := fun n e e' => pU W X n (eP e) (eP e'))
    (g := fun n e e' => g n (eP e) (eP e')) (fun k s s' => pU_com W hX k _ _)
    ((FSum.res (h := (fsum_row (rowM_pU W hX) H.gro))) pos_P eP_inj)
  refine ⟨h1, h2.trans ?_⟩
  rw [← one_frame X ptSites]
  refine frameK_congr X _ _ fun m hm => ?_
  funext e e''
  rw [conv_res X pos_P pos_P pos_P eP_inj (fun s s'' a b u hu => by
    obtain ⟨x, i, rfl⟩ := range_eP hu
    rw [eP, pU_PL, Matrix.zero_mul]), H.pg m hm]
  simp only [eP_inj.eq_iff]

lemma vU_P (n : ℕ) (x : Pt ℤ) (u : Us) : vU N n (x, none) u = 0 := by
  obtain ⟨y, _ | i⟩ := u <;> rfl

lemma vU_L (n : ℕ) (x : Us) (y : Pt ℤ) (i : Dir) : vU N n x (y, some i) = 0 := by
  obtain ⟨y, _ | i⟩ := x <;> rfl

lemma vU_com (X : Lie N) (n : ℕ) (u u' : Us) : Commute (vU N n u u') (adMat X) := (commute_vU _ n u u').symm

lemma rowM_vU : RowM (vU N) := rowM_of_momK tik_vU momK_vU

lemma colM_vU : ColM (vU N) := fun a _ u M => by
  obtain ⟨z, _ | j⟩ := u
  · refine summable_of_ne_finset_zero (s := (Lib.Misc.sL z).image eL) fun u hu => ?_
    obtain ⟨x, _ | i⟩ := u
    · rw [vU_P, norm_zero, zero_mul]
    · rw [vU_zero, norm_zero, zero_mul]
      by_contra hs
      refine hu (Finset.mem_image.2 ⟨(x, i), Lib.Taylor.mem_Sx ?_, rfl⟩)
      exact (Lib.Resolvent.sg_ne hs).imp Eq.symm Eq.symm
  · simp only [vU_L, norm_zero, zero_mul]; exact summable_zero

/-- `𝒢𝒟 = 𝒟𝒮`. -/
theorem GData.GD (H : GData W X g) : (GK X g).mul (Dker0 X) = (Dker0 X).mul (SK X g) := by
  rw [D_frame, SK, GK]
  have h2 := (Lib.Resolvent.frameK_mul linkSites linkSites ptSites (f := fun n e e' => g n (eL e) (eL e'))
    (g := fun n e x => vU N n (eL e) (eP x)) (fun k s s' => H.com k _ _)
    ((FSum.res (h := (fsum_col H.gro colM_vU))) pos_L eL_inj)).2
  have h4 := (Lib.Resolvent.frameK_mul linkSites ptSites ptSites (f := fun n e x => vU N n (eL e) (eP x))
    (g := fun n e e' => g n (eP e) (eP e')) (fun k s s' => vU_com X k _ _)
    ((FSum.res (h := (fsum_row rowM_vU H.gro))) pos_P eP_inj)).2
  rw [h2, h4]
  refine frameK_congr X _ _ fun m hm => ?_
  funext e x
  rw [conv_res X pos_L pos_L pos_P eL_inj (fun s s'' a b u hu => by
    obtain ⟨x, rfl⟩ := range_eL hu
    rw [vU_P, Matrix.mul_zero]), conv_res X pos_L pos_P pos_P eP_inj (fun s s'' a b u hu => by
    obtain ⟨x, i, rfl⟩ := range_eP hu
    rw [vU_L, Matrix.zero_mul]), H.gv m hm]

/-- `(𝒮𝒟*)𝒟 = 1`. -/
theorem GData.SDD (H : GData W X g) (hX : ‖X‖ ≤ 1) : ((SK X g).mul (Dker0 X).adj).mul (Dker0 X) = TKer.one := by
  rw [Lib.Resolvent.assoc_of_col (Lib.Resolvent.rowFin_D X).adj (Lib.Resolvent.colFin_D X)]
  have h := congrArg TKer.adj (H.LS hX).2
  rwa [Lib.SUChart.adj_mul_Kernels, LK_adj, H.S_adj, Lib.Resolvent.adj_one] at h

/-- `𝒢𝒦 + 𝒟(𝒮𝒟*) = 1`. -/
theorem GData.GK_DN (H : GData W X g) (hX : ‖X‖ ≤ 1) : (GK X g).MulSummable (Kker W X) ∧
    (GK X g).mul (Kker W X) + (Dker0 X).mul ((SK X g).mul (Dker0 X).adj) = TKer.one := by
  have hs : (GK X g).MulSummable (PK W X) := by
    have := Lib.Resolvent.MulSummable.adj (H.PG hX).1
    rwa [H.G_adj, PK_adj hX] at this
  have hD : (GK X g).MulSummable ((Dker0 X).mul (Dker0 X).adj) :=
    Lib.Resolvent.summable_of_col ((Lib.Resolvent.colFin_D X).mul (Lib.Resolvent.rowFin_D X).adj)
  have hK := MulSummable.sub_right hs hD
  refine ⟨hK, ?_⟩
  have h := congrArg TKer.adj (H.PG hX).2
  rw [Lib.SUChart.adj_mul_Kernels, PK_adj hX, H.G_adj, Lib.Resolvent.adj_one, PK, Lib.Resolvent.mul_addF hK hD, ← Lib.Resolvent.assoc_of_col (Lib.Resolvent.colFin_D X) (Lib.Resolvent.rowFin_D X).adj, H.GD,
    Lib.Resolvent.assoc_of_row (Lib.Resolvent.rowFin_D X) (Lib.Resolvent.rowFin_D X).adj] at h
  exact h

end Ident

end YMFlow.M3.Proofs.Kernels
