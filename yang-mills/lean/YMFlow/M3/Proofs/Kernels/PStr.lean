module

public import YMFlow.M3.Proofs.Kernels.PSym
public import YMFlow.Lib.Critical.RY3

/-!
# l.kernels, helper: the symmetries of `p = 𝒫 ⊕ 𝒟*𝒟` and `v = 𝒟`

The coefficients `pU n` commute with `ad_X` and with `Ad(g)` for `g` fixing `X`, are symmetric under transposition and
invariant under the inversion; the same commutations for `vU`.
-/

@[expose] public section

noncomputable section

open Set Complex

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-! ## Commutation with `ad_X` and `Ad(g)` -/

lemma commute_of_Ex {X : Lie N} {M : LieEnd N} (h : ∀ r, Lib.SUChart.Ex X r * M = M * Lib.SUChart.Ex X r) : Commute (adMat X) M := by
  refine Matrix.ext fun α β => ?_
  have h1 : HasDerivAt (fun s => (Lib.SUChart.Ex X s * M) α β) (∑ γ, (adMat X * Lib.SUChart.Ex X 0) α γ * M γ β) 0 := by
    simp only [Matrix.mul_apply (M := Lib.SUChart.Ex X _)]
    exact HasDerivAt.fun_sum fun γ _ => (Lib.Taylor.hasDerivAt_Ex_entry X α γ 0).mul_const _
  have h2 : HasDerivAt (fun s => (M * Lib.SUChart.Ex X s) α β) (∑ γ, M α γ * (adMat X * Lib.SUChart.Ex X 0) γ β) 0 := by
    simp only [Matrix.mul_apply (N := Lib.SUChart.Ex X _)]
    exact HasDerivAt.fun_sum fun γ _ => (Lib.Taylor.hasDerivAt_Ex_entry X γ β 0).const_mul _
  have e : (fun s => (Lib.SUChart.Ex X s * M) α β) = fun s => (M * Lib.SUChart.Ex X s) α β := by funext s; rw [h]
  rw [e] at h1
  have := h1.unique h2
  rw [Lib.SUChart.Ex_zero, mul_one] at this
  simpa only [Matrix.mul_apply] using this

/-- The matrices commuting with `𝒫`. -/
structure CmP (W : LocalTerms N c Cj) (X : Lie N) (M : LieEnd N) : Prop where
  hh : ∀ e e' t, Commute M (Lib.Taylor.HH W X e e' t)
  ex : ∀ r, Commute M (Lib.SUChart.Ex X r)

lemma cmP_adMat (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) : CmP W X (adMat X) where
  hh e e' t := commute_of_Ex fun r => Lib.Taylor.HH_commute W hX e e' t r
  ex r := Lib.SUChart.commute_adMat_Ex X r

lemma gauge_fix {X : Lie N} {g : SU N} (hg : adSU g X = X) (t : ℝ) :
    gaugeAct (fun _ => g) (magField X t) = magField X t := by
  funext f
  show g * magField X t f * g⁻¹ = _
  rw [Lib.Critical.magField_sA, ← Lib.SUChart.expSU_adSU, Lib.SUChart.adSU_smul, hg]

lemma adSU_inv_fix {X : Lie N} {g : SU N} (hg : adSU g X = X) : adSU g⁻¹ X = X := by
  conv_lhs => rw [← hg]
  rw [← Lib.SUChart.adSU_mul, inv_mul_cancel, Lib.SUChart.adSU_one]

lemma HH_centr (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) {g : SU N} (hg : adSU g X = X) (e e' : Link ℤ)
    (t : ℝ) : Lib.Taylor.HH W X e e' t = (adSUMat g).transpose * Lib.Taylor.HH W X e e' t * adSUMat g := by
  have hp : ∀ p, Lib.Taylor.Hp W X e e' p t = (adSUMat g).transpose * Lib.Taylor.Hp W X e e' p t * adSUMat g := fun p => by
    ext γ δ
    simp only [Lib.Taylor.Hp_eq_hmat]
    conv_lhs => rw [Lib.Taylor.hmat, ← gauge_fix (adSU_inv_fix hg) t, Lib.Taylor.hess2_gauge (Lib.Taylor.hT_gauge W p), Lib.Taylor.adSU_atLink_const,
      Lib.Taylor.adSU_atLink_const, inv_inv, ← Lib.SUChart.matAct_adSUMat, ← Lib.SUChart.matAct_adSUMat,
      Lib.Taylor.hess2_mat (Lib.Taylor.hT_dep W p) (Lib.Taylor.hT_smooth W p)]
  have h1 : Lib.Taylor.HH W X e e' t = Lib.Taylor.tsumM fun p => (adSUMat g).transpose * Lib.Taylor.Hp W X e e' p t * adSUMat g := by
    ext γ δ
    exact tsum_congr fun p => congrFun (congrFun (hp p) γ) δ
  conv_lhs => rw [h1]
  rw [Lib.Taylor.tsum_sandwich _ (fun a b => Lib.Taylor.summable_Hp W hX e e' t a b)]
  rfl

lemma adSUMat_mul_transpose (g : SU N) : adSUMat g * (adSUMat g).transpose = 1 := by
  rw [Lib.SUChart.adSUMat_transpose, ← Lib.SUChart.adSUMat_mul, mul_inv_cancel, Lib.SUChart.adSUMat_one]

lemma cmP_adSUMat (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) {g : SU N} (hg : adSU g X = X) :
    CmP W X (adSUMat g) where
  hh e e' t := by
    show adSUMat g * _ = _ * adSUMat g
    conv_lhs => rw [HH_centr W hX hg e e' t, ← Matrix.mul_assoc, ← Matrix.mul_assoc, adSUMat_mul_transpose,
      Matrix.one_mul]
  ex r := by
    show _ * _ = _ * _
    rw [← Lib.SUChart.adSUMat_expSU, ← Lib.SUChart.adSUMat_mul, ← Lib.SUChart.adSUMat_mul, Lib.SUChart.mul_expSU, Lib.SUChart.adSU_smul, hg]

lemma smM_Phi (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (e e' : Link ℤ) :
    Lib.Taylor.SmM fun t => Lib.Taylor.Phi W X t e e' := Lib.Taylor.SmM.mul (Lib.Taylor.smM_Upsilon X _ _) (Lib.Taylor.smoothM_Ptt W hX e e')

lemma commute_tcM {M : LieEnd N} {F : ℝ → LieEnd N} (hF : Lib.Taylor.SmM F) (h : ∀ t, Commute M (F t)) {n : ℕ} (hn : n ≤ 2) :
    Commute M (Lib.Taylor.tcM_Scaling n F) := by
  show M * Lib.Taylor.tcM_Scaling n F = Lib.Taylor.tcM_Scaling n F * M
  rw [← Lib.Taylor.tcM_const_mul M hF hn, ← Lib.Taylor.tcM_mul_const hF M hn]
  congr 1
  funext t
  exact h t

lemma CmP.phi {W : LocalTerms N c Cj} {X : Lie N} (hX : ‖X‖ ≤ 1) {M : LieEnd N} (h : CmP W X M) (t : ℝ)
    (e e' : Link ℤ) : Commute M (Lib.Taylor.Phi W X t e e') := by
  rw [Lib.Taylor.Phi_nf W hX]
  refine ((h.hh e e' t).mul_right (h.ex _)).add_right (Commute.sum_right _ _ _ fun x _ => ?_)
  exact (h.ex _).smul_right _

lemma CmP.pU {W : LocalTerms N c Cj} {X : Lie N} (hX : ‖X‖ ≤ 1) {M : LieEnd N} (h : CmP W X M) (n : ℕ)
    (u u' : Us) : Commute M (pU W X n u u') := by
  obtain ⟨x, o⟩ := u
  obtain ⟨x', o'⟩ := u'
  by_cases hn : n ≤ 2
  swap
  · rw [pU_hi W X hn]; exact Commute.zero_right _
  cases o with
  | none =>
    cases o' with
    | none => rw [pU_PP]; split_ifs; exacts [(Commute.one_right _).smul_right _, Commute.zero_right _]
    | some j => rw [pU_PL]; exact Commute.zero_right _
  | some i =>
    cases o' with
    | none => rw [pU_LP]; exact Commute.zero_right _
    | some j => rw [pU_LL W X hn]; exact commute_tcM (smM_Phi W hX _ _) (fun t => h.phi hX t _ _) hn

lemma commute_vU (M : LieEnd N) (n : ℕ) (u u' : Us) : Commute M (vU N n u u') := by
  unfold vU
  split
  · split_ifs; exacts [(Commute.one_right _).smul_right _, Commute.zero_right _]
  · exact Commute.zero_right _

/-! ## Transposition -/

lemma sum_ends (e e' : Link ℤ) (G : Pt ℤ → LieEnd N) :
    ∑ x ∈ ({e.1, e.tgt} : Finset (Pt ℤ)), (Lib.Taylor.sg e x * Lib.Taylor.sg e' x) • G x =
      ∑ x ∈ ({e'.1, e'.tgt} : Finset (Pt ℤ)), (Lib.Taylor.sg e x * Lib.Taylor.sg e' x) • G x := by
  have h0 : ∀ (f : Link ℤ) (x : Pt ℤ), x ∉ ({f.1, f.tgt} : Finset (Pt ℤ)) → Lib.Taylor.sg f x = 0 := fun f x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [Lib.Taylor.sg, hx.1, hx.2]
  have h : ∀ S : Finset (Pt ℤ), (∀ x, x ∉ S → Lib.Taylor.sg e x * Lib.Taylor.sg e' x = 0) → ∑ x ∈ S, (Lib.Taylor.sg e x * Lib.Taylor.sg e' x) • G x =
      ∑ᶠ x, (Lib.Taylor.sg e x * Lib.Taylor.sg e' x) • G x := fun S hS =>
    (finsum_eq_sum_of_support_subset _ fun x hx => by
      by_contra hc
      exact hx (by beta_reduce; rw [hS x hc, zero_smul])).symm
  rw [h _ fun x hx => by rw [h0 e x hx, zero_mul], h _ fun x hx => by rw [h0 e' x hx, mul_zero]]

lemma Phi_transpose (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (t : ℝ) (e e' : Link ℤ) :
    Lib.Taylor.Phi W X t e' e = (Lib.Taylor.Phi W X t e e').transpose := by
  rw [Lib.Taylor.Phi_nf W hX, Lib.Taylor.Phi_nf W hX, Matrix.transpose_add, Matrix.transpose_mul, Lib.SUChart.Ex_transpose, ← Lib.Taylor.HH_symm,
    Lib.Taylor.HH_commute W hX, Matrix.transpose_sum]
  have hr : Lib.Taylor.rho e' e = -Lib.Taylor.rho e e' := by unfold Lib.Taylor.rho; ring
  congr 1
  · congr 2; rw [hr]; ring
  · rw [sum_ends e' e]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.transpose_smul, Lib.SUChart.Ex_transpose, mul_comm (Lib.Taylor.sg e' x)]
    congr 2
    unfold Lib.Taylor.bx; rw [hr]; ring

lemma lapS_comm (x y : Pt ℤ) : lapS y x = lapS x y := by
  rw [lapS_tr, lapS_tr x y, ← lapS_neg, neg_sub]

/-- `p(u',u) = p(u,u')ᵀ`. -/
lemma pU_transpose (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (n : ℕ) (u u' : Us) :
    pU W X n u' u = (pU W X n u u').transpose := by
  obtain ⟨x, o⟩ := u
  obtain ⟨x', o'⟩ := u'
  by_cases hn : n ≤ 2
  swap
  · rw [pU_hi W X hn]; rfl
  cases o with
  | none =>
    cases o' with
    | none => rw [pU_PP, pU_PP, lapS_comm]; split_ifs <;> simp
    | some j => rw [pU_PL, pU_LP]; simp
  | some i =>
    cases o' with
    | none => rw [pU_LP, pU_PL]; simp
    | some j =>
      rw [pU_LL W X hn, pU_LL W X hn, ← Lib.Taylor.tcM_transpose]
      congr 1
      funext t
      exact Phi_transpose W hX t _ _

/-! ## The inversion -/

lemma lapS_inv (x y : Pt ℤ) : lapS (-x) (-y) = lapS x y := by
  rw [lapS_tr, lapS_tr x y, ← lapS_neg]; congr 1; abel

/-- `p` is invariant under the inversion. -/
lemma pU_inv (W : LocalAction N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (n : ℕ) (u u' : Us) :
    pU W.toLocalTerms X n (padS.inv u) (padS.inv u') = pU W.toLocalTerms X n u u' := by
  obtain ⟨x, o⟩ := u
  obtain ⟨x', o'⟩ := u'
  by_cases hn : n ≤ 2
  swap
  · rw [pU_hi _ X hn]; rfl
  cases o with
  | none =>
    cases o' with
    | none =>
      show pU _ X n (-x, none) (-x', none) = _
      rw [pU_PP, pU_PP, lapS_inv]
    | some j =>
      show pU _ X n (-x, none) (-x' - unit j, some j) = _
      rw [pU_PL, pU_PL]
  | some i =>
    cases o' with
    | none =>
      show pU _ X n (-x - unit i, some i) (-x', none) = _
      rw [pU_LP, pU_LP]
    | some j =>
      show pU _ X n (-x - unit i, some i) (-x' - unit j, some j) = _
      rw [pU_LL _ X hn, pU_LL _ X hn]
      congr 1
      funext t
      exact Lib.Taylor.Phi_inv W hX t (x, i) (x', j)

/-! ## The commutations of the symbols -/

lemma comO_pU (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) {M : LieEnd N} (h : CmP W X M) (n : ℕ) :
    ComO (tenM (fun _ => 1) M) (symF (pU W X) n) := fun k _ =>
  commute_symU (momK_pU W hX n) _ (fun u u' => by rw [one_smul, one_smul]; exact (h.pU hX n u u').eq) k

lemma comO_vU (M : LieEnd N) (n : ℕ) : ComO (tenM (fun _ => 1) M) (symF (vU N) n) := fun k _ =>
  commute_symU (momK_vU n) _ (fun u u' => by rw [one_smul, one_smul]; exact (commute_vU M n u u').eq) k

end YMFlow.M3.Proofs.Kernels
