module

public import YMFlow.M3.Proofs.Kernels.Symm

/-!
# l.kernels, helper: the symmetries of `Gs`

`Gs_{o'o}(-d)_{βα} = Gs_{oo'}(d)_{αβ}`, `Gs(-d) = Gs(d)`, and `M Gs = Gs M` for the colour matrices `M` commuting with
`p` and `ad_X`.
-/

@[expose] public section

noncomputable section

open Set Complex

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {N : ℕ} {χ : ℝ → ℝ}

/-- The structural properties of `p`. -/
structure SymP (X : Lie N) (p : ℕ → Us → Us → LieEnd N) : Prop where
  near : NearP X p
  tik : ∀ n, TIK padL padL (p n)
  mom : ∀ n, MomK padL padL (p n)
  com : ∀ n, ComO (AmU X) (symF p n)
  tr : ∀ n u u', p n u' u = (p n u u').transpose
  iv : ∀ n u u', p n (padS.inv u) (padS.inv u') = p n u u'

/-- The structural properties of `𝒫 ⊕ 𝒟*𝒟`. -/
theorem symP_pU {ε : ℝ} {K : Construction N ε} {q : ℕ} (hK : M2.KmAll.Stmt N ε K) (hI : M2.Image.Stmt N ε K)
    (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ ≤ 1) : SymP X (pU (Fd.Winf 0).toLocalTerms X) where
  near := nearP_pU hK hI Fd hX
  tik := tik_pU _ hX
  mom := momK_pU _ hX
  com n := by rw [AmU_eq]; exact comO_pU _ hX (cmP_adMat _ hX) n
  tr := pU_transpose _ hX
  iv := pU_inv _ hX

variable {X : Lie N} {p : ℕ → Us → Us → LieEnd N} {F h : EntF N}

lemma SymP.ev (S : SymP X p) (n : ℕ) : EvM (ghat X p n) := evM_gF (fun n => evM_symU (S.tik n) (S.iv n)) n

lemma AmU_transpose (X : Lie N) : (AmU X).transpose = -AmU X := by
  ext ⟨o, α⟩ ⟨o', β⟩
  show (if o' = o then ((adMat X β α : ℝ) : ℂ) else 0) = -(if o = o' then ((adMat X α β : ℝ) : ℂ) else 0)
  by_cases h : o = o'
  · rw [if_pos h, if_pos h.symm, adMat_anti X α β]; push_cast; ring
  · rw [if_neg h, if_neg (Ne.symm h), neg_zero]

lemma SymP.gtr (S : SymP X p) {n : ℕ} (hn : n ≤ 2) {k : Dir → ℝ} (hk : k ∈ Om) (P P' : Ui N) :
    ghat X p n k P' P = ghat X p n k P P' := by
  have := gF_transpose (AmU_transpose X) S.near.sd (sm_symF S.mom) S.com (fun n k _ => by
    show (symU (p n) k).transpose = symU (p n) k
    rw [symU_transpose (S.tik n) (S.tr n)]
    exact evM_symU (S.tik n) (S.iv n) k) hn hk
  exact congrFun (congrFun this P) P'

lemma sum_tenM_left (M : LieEnd N) (B : Matrix (Ui N) (Ui N) ℂ) (P P' : Ui N) :
    (tenM (fun _ => 1) M * B) P P' = ∑ γ, (M P.2 γ : ℂ) * B (P.1, γ) P' := by
  rw [tenM_mul]; simp only [one_mul]

lemma sum_tenM_right (M : LieEnd N) (B : Matrix (Ui N) (Ui N) ℂ) (P P' : Ui N) :
    (B * tenM (fun _ => 1) M) P P' = ∑ γ, (M γ P'.2 : ℂ) * B P (P'.1, γ) := by
  rw [mul_tenM]; exact Finset.sum_congr rfl fun γ _ => by rw [one_mul, mul_comm]

lemma SymP.gcm (S : SymP X p) {M : LieEnd N} (hM : Commute M (adMat X))
    (hp : ∀ n, ComO (tenM (fun _ => 1) M) (symF p n)) (n : ℕ) {k : Dir → ℝ} (hk : k ∈ Om) (P P' : Ui N) :
    ∑ γ, (M P.2 γ : ℂ) * ghat X p n k (P.1, γ) P' = ∑ γ, (M γ P'.2 : ℂ) * ghat X p n k P (P'.1, γ) := by
  have hA : Commute (tenM (fun _ => 1) M) (AmU X) := by rw [AmU_eq]; exact tenM_comm _ hM
  have := (comO_gF hA S.near.sd hp n k hk).eq
  rw [← sum_tenM_left, ← sum_tenM_right, this]

/-! ## The symmetries of `Kf` -/

lemma SymP.kf_neg (S : SymP X p) (hχ : IsCutoff χ) (C : Corr χ X p F h) {n : ℕ} (hn : n ≤ 2) (o o' : Option Dir)
    (α β : LieIdx N) {d : Dir → ℝ} (hd : d ∈ cosU o o') : Kf χ X p h n o o' α β (-d) = Kf χ X p h n o o' α β d := by
  have := C.sym hχ S.near hn (ι := Bool) (fun b => if b then 1 else -1) (fun _ => (o, α)) (fun _ => (o', β))
    (fun b => if b then negP else idP) (latInv_coset padL padL o o') (fun b d hd => by
      cases b
      · exact (lin_idP d).symm ▸ hd
      · exact (lin_negP d).symm ▸ neg_mem_cosU' hd) (fun k _ => by
      simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, lin_idP, lin_negP]
      rw [S.ev n k]; ring) (fun d _ => by
      simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, lin_idP, lin_negP, LG_neg]; ring) d hd
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, lin_idP, lin_negP] at this
  linear_combination this

lemma SymP.kf_tr (S : SymP X p) (hχ : IsCutoff χ) (C : Corr χ X p F h) {n : ℕ} (hn : n ≤ 2) (o o' : Option Dir)
    (α β : LieIdx N) {d : Dir → ℝ} (hd : d ∈ cosU o o') : Kf χ X p h n o' o β α (-d) = Kf χ X p h n o o' α β d := by
  have := C.sym hχ S.near hn (ι := Bool) (fun b => if b then 1 else -1) (fun b => if b then (o', β) else (o, α))
    (fun b => if b then (o, α) else (o', β)) (fun b => if b then negP else idP) (latInv_coset padL padL o o')
    (fun b d hd => by
      cases b
      · exact (lin_idP d).symm ▸ hd
      · exact (lin_negP d).symm ▸ neg_mem_cosU hd) (fun k hk => by
      simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, lin_idP, lin_negP]
      rw [S.ev n k, S.gtr hn hk (o, α) (o', β)]; ring) (fun d _ => by
      simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, lin_idP, lin_negP, LG_neg]
      rw [LG_symm X n (o, α) (o', β)]; ring) d hd
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, lin_idP, lin_negP] at this
  linear_combination this

/-- The commutation for `Kf` from that of `ĝ_n`. -/
lemma kf_cm (hp : NearP X p) (hχ : IsCutoff χ) (C : Corr χ X p F h) {n : ℕ} (hn : n ≤ 2) {M : LieEnd N}
    (o o' : Option Dir) (α β : LieIdx N)
    (h1 : ∀ k ∈ Om, ∑ γ, (M α γ : ℂ) * ghat X p n k (o, γ) (o', β) = ∑ γ, (M γ β : ℂ) * ghat X p n k (o, α) (o', γ))
    (h2 : ∀ d : Dir → ℝ, ∑ γ, (M α γ : ℂ) * LG X n (o, γ) (o', β) d = ∑ γ, (M γ β : ℂ) * LG X n (o, α) (o', γ) d)
    {d : Dir → ℝ} (hd : d ∈ cosU o o') :
    ∑ γ, (M α γ : ℂ) * Kf χ X p h n o o' γ β d = ∑ γ, (M γ β : ℂ) * Kf χ X p h n o o' α γ d := by
  have := C.sym hχ hp hn (ι := LieIdx N ⊕ LieIdx N) (Sum.elim (fun γ => (M α γ : ℂ)) fun γ => -(M γ β : ℂ))
    (Sum.elim (fun γ => (o, γ)) fun _ => (o, α)) (Sum.elim (fun _ => (o', β)) fun γ => (o', γ)) (fun _ => idP)
    (latInv_coset padL padL o o') (fun i d hd => by
      rw [lin_idP]; cases i <;> exact hd) (fun k hk => by
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, lin_idP, neg_mul, Finset.sum_neg_distrib]
      rw [h1 k hk, add_neg_cancel]) (fun d _ => by
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, lin_idP, neg_mul, Finset.sum_neg_distrib]
      rw [h2 d, add_neg_cancel]) d hd
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, lin_idP, neg_mul, Finset.sum_neg_distrib] at this
  linear_combination this

/-! ## The symmetries of `Gs` -/

theorem SymP.gs_neg (S : SymP X p) (hχ : IsCutoff χ) (C : Corr χ X p F h) (R : ℝ) {n : ℕ} (hn : n ≤ 2)
    (o o' : Option Dir) (α β : LieIdx N) {d : Dir → ℝ} (hd : d ∈ cosU o o') :
    Gs χ X p h R n o o' α β (-d) = Gs χ X p h R n o o' α β d := by
  simp only [Gs, PL_neg, S.kf_neg hχ C hn o o' α β hd]

theorem SymP.gs_tr (S : SymP X p) (hχ : IsCutoff χ) (C : Corr χ X p F h) (R : ℝ) {n : ℕ} (hn : n ≤ 2)
    (o o' : Option Dir) (α β : LieIdx N) {d : Dir → ℝ} (hd : d ∈ cosU o o') :
    Gs χ X p h R n o' o β α (-d) = Gs χ X p h R n o o' α β d := by
  simp only [Gs, PL_neg, S.kf_tr hχ C hn o o' α β hd, PL_symm X R n (o, α) (o', β)]

theorem SymP.gs_cm (S : SymP X p) (hχ : IsCutoff χ) (C : Corr χ X p F h) (R : ℝ) {n : ℕ} (hn : n ≤ 2) {M : LieEnd N}
    (hM : Commute M (adMat X)) (hp : ∀ n, ComO (tenM (fun _ => 1) M) (symF p n))
    (o o' : Option Dir) (α β : LieIdx N) {d : Dir → ℝ} (hd : d ∈ cosU o o') :
    ∑ γ, (M α γ : ℂ) * Gs χ X p h R n o o' γ β d = ∑ γ, (M γ β : ℂ) * Gs χ X p h R n o o' α γ d := by
  simp only [Gs, mul_add, Finset.sum_add_distrib]
  rw [kf_cm S.near hχ C hn o o' α β (fun k hk => S.gcm hM hp n hk (o, α) (o', β)) (fun d => by
      obtain ⟨a, b, e, hL⟩ := LG_colour X n o o' d
      exact colour_comm hM hL α β) hd]
  obtain ⟨a, b, e, hL⟩ := PL_colour X R n o o' d
  rw [colour_comm hM hL α β]

end YMFlow.M3.Proofs.Kernels
