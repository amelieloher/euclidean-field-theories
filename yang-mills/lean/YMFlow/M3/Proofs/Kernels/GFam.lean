module

public import YMFlow.M3.Proofs.Kernels.ZeroSym
public import YMFlow.M3.Proofs.Kernels.RayEx

/-!
# l.kernels, helper: the frame coefficients `gU`

`gU n (u,u') = Re Gs_n(m_u - m_{u'})` for `n ≤ 2`: symmetric, invariant under the translations and the inversion, of
polynomial growth, with `p ⊛ g = δ` and `g ⊛ v = v ⊛ g`, commuting with the colour matrices which commute with `p`.
-/

@[expose] public section

noncomputable section

open Set Complex

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

variable {N : ℕ} {χ : ℝ → ℝ}

/-- The coefficients without the restriction on the order. -/
def gA (χ : ℝ → ℝ) (X : Lie N) (p : ℕ → Us → Us → LieEnd N) (h : EntF N) (R : ℝ) (n : ℕ) (u u' : Us) : LieEnd N :=
  Matrix.of fun α β => (Gs χ X p h R n u.2 u'.2 α β (padL.pos u - padL.pos u')).re

/-- The frame coefficients of `𝒢 ⊕ 𝒮`. -/
def gU (χ : ℝ → ℝ) (X : Lie N) (p : ℕ → Us → Us → LieEnd N) (h : EntF N) (R : ℝ) (n : ℕ) (u u' : Us) : LieEnd N :=
  if n ≤ 2 then gA χ X p h R n u u' else 0

variable {X : Lie N} {p v : ℕ → Us → Us → LieEnd N} {F h : EntF N} {R : ℝ}

lemma gU_apply {n : ℕ} (hn : n ≤ 2) (u u' : Us) (α β : LieIdx N) :
    gU χ X p h R n u u' α β = (Gs χ X p h R n u.2 u'.2 α β (padL.pos u - padL.pos u')).re := by
  rw [gU, if_pos hn]; rfl

lemma pos_mem (u u' : Us) : padL.pos u - padL.pos u' ∈ cosU u.2 u'.2 := pos_sub_mem padL padL u u'

lemma conv_congr {S S' S'' : Type} (dS : SiteData S) (dS' : SiteData S') (dS'' : SiteData S'')
    {f f' : ℕ → S → S' → LieEnd N} {g g' : ℕ → S' → S'' → LieEnd N} (hf : ∀ n ≤ 2, f n = f' n)
    (hg : ∀ n ≤ 2, g n = g' n) {m : ℕ} (hm : m ≤ 2) (s : S) (s'' : S'') :
    Lib.Resolvent.conv X dS dS' dS'' f g m s s'' = Lib.Resolvent.conv X dS dS' dS'' f' g' m s s'' := by
  unfold Lib.Resolvent.conv Lib.Resolvent.convTerm
  refine tsum_congr fun s' => Finset.sum_congr rfl fun e he => ?_
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  have h1 := Finset.mem_range.1 he
  have h2 := Finset.mem_range.1 ha
  rw [hf a (by omega), hg (m - e - a) (by omega)]

lemma gU_gA {n : ℕ} (hn : n ≤ 2) : gU χ X p h R n = gA χ X p h R n := by
  funext u u'; rw [gU, if_pos hn]

/-- **`p ⊛ g = δ`.** -/
theorem conv_pg (hχ : IsCutoff χ) (C : Corr χ X p F h) (S : SymP X p) {m : ℕ} (hm : m ≤ 2) (u u'' : Us) :
    Lib.Resolvent.conv X padS padS padS p (gU χ X p h R) m u u'' = if m = 0 ∧ u = u'' then 1 else 0 := by
  rw [conv_congr padS padS padS (g' := gA χ X p h R) (fun _ _ => rfl) (fun n hn => gU_gA hn) hm]
  refine Matrix.ext fun α β => ?_
  refine (conv_entry X (dS := padS) (dS' := padS) (dS'' := padS) (g := gA χ X p h R) (Ls := padL) (Ls' := padL)
    (Ls'' := padL) (Gf := Gs χ X p h R) rfl rfl rfl S.tik (fun b s' s'' δ β => rfl) m u u'' (fun e he a ha γ δ β τ' =>
      (PG_poly hχ X S.mom S.near.sd (C.isExt R) hm u.2 u''.2 α β).1 _ (pos_mem u u'') e he a ha γ δ τ') α β).trans ?_
  refine (congrArg re (PG_exact hχ C S.near S.mom R hm u.2 u''.2 α β (pos_mem u u''))).trans ?_
  have e : (m = 0 ∧ u.2 = u''.2 ∧ α = β ∧ padL.pos u - padL.pos u'' = 0) ↔ (m = 0 ∧ u = u'') ∧ α = β := by
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨h1, Prod.ext ?_ h2⟩, h3⟩
      have h5 : ptR u.1 + offU u.2 - (ptR u''.1 + offU u''.2) = 0 := h4
      have h6 : u.2 = u''.2 := h2
      rw [h6, add_sub_add_right_eq_sub, sub_eq_zero] at h5
      funext a
      have h7 : ((u.1 a : ℤ) : ℝ) = ((u''.1 a : ℤ) : ℝ) := congrFun h5 a
      exact_mod_cast h7
    · rintro ⟨⟨h1, rfl⟩, h3⟩
      exact ⟨h1, rfl, h3, sub_self _⟩
  simp only [e]
  by_cases h1 : m = 0 ∧ u = u''
  · rw [if_pos h1]
    by_cases h2 : α = β
    · rw [if_pos ⟨h1, h2⟩, h2, Matrix.one_apply_eq, one_re]
    · rw [if_neg fun h => h2 h.2, Matrix.one_apply_ne h2, zero_re]
  · rw [if_neg h1, if_neg fun h => h1 h.1, zero_re]; rfl

/-- **`g ⊛ v = v ⊛ g`.** -/
theorem conv_gv {μ : ℂ} (hχ : IsCutoff χ) (C : Corr χ X p F h) (S : SymP X p) (hv : VData v μ)
    (hAv : ∀ n, ComO (AmU X) (symF v n))
    (hpv : ∀ n, EqOn (stp (AmU X) (symF p) (symF v) n) (stp (AmU X) (symF v) (symF p) n) Om)
    {m : ℕ} (hm : m ≤ 2) (u u'' : Us) :
    Lib.Resolvent.conv X padS padS padS (gU χ X p h R) v m u u'' = Lib.Resolvent.conv X padS padS padS v (gU χ X p h R) m u u'' := by
  rw [conv_congr padS padS padS (f' := gA χ X p h R) (g := v) (fun n hn => gU_gA hn) (fun _ _ => rfl) hm,
    conv_congr padS padS padS (f := v) (g' := gA χ X p h R) (fun _ _ => rfl) (fun n hn => gU_gA hn) hm]
  refine Matrix.ext fun α β => ?_
  have hP := GV_poly hχ X S.mom S.near.sd hv.tik hv.mom S.com hAv hpv (C.isExt R) hm u.2 u''.2 α
  have e1 := conv_entry X (dS := padS) (dS' := padS) (dS'' := padS) (g := gA χ X p h R) (Ls := padL) (Ls' := padL)
    (Ls'' := padL) (Gf := Gs χ X p h R) rfl rfl rfl hv.tik (fun b s' s'' δ β => rfl) m u u''
    (fun e he a ha γ δ β τ' => (hP β).2.1 _ (pos_mem u u'') e he a ha γ δ τ') α β
  have e2 := conv_entryR X (dS := padS) (dS' := padS) (dS'' := padS) (f := gA χ X p h R) (Ls := padL) (Ls' := padL)
    (Ls'' := padL) (Gf := Gs χ X p h R) rfl rfl rfl (fun n => tikR_of_tik (hv.tik n)) (fun b s' s'' δ β => rfl) m u u''
    (fun e he a ha γ δ β τ' => (hP β).1 _ (pos_mem u u'') e he a ha γ δ τ') α β
  refine e2.trans (Eq.trans ?_ e1.symm)
  exact congrArg re (GV_exact hχ C S.near S.mom hv S.com hAv hpv R hm u.2 u''.2 α β (pos_mem u u''))

/-! ## Symmetries -/

theorem gU_tr (hχ : IsCutoff χ) (C : Corr χ X p F h) (S : SymP X p) (n : ℕ) (u u' : Us) :
    gU χ X p h R n u' u = (gU χ X p h R n u u').transpose := by
  by_cases hn : n ≤ 2
  · refine Matrix.ext fun β α => ?_
    rw [Matrix.transpose_apply, gU_apply hn, gU_apply hn, ← S.gs_tr hχ C R hn u.2 u'.2 α β (pos_mem u u'), neg_sub]
  · simp only [gU, if_neg hn, Matrix.transpose_zero]

theorem gU_cm (hχ : IsCutoff χ) (C : Corr χ X p F h) (S : SymP X p) {M : LieEnd N} (hM : Commute M (adMat X))
    (hp : ∀ n, ComO (tenM (fun _ => 1) M) (symF p n)) (n : ℕ) (u u' : Us) : Commute M (gU χ X p h R n u u') := by
  by_cases hn : n ≤ 2
  · refine Matrix.ext fun α β => ?_
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have := congrArg re (S.gs_cm hχ C R hn hM hp u.2 u'.2 α β (pos_mem u u'))
    rw [re_sum, re_sum] at this
    simp only [re_ofReal_mul] at this
    simp only [gU_apply hn]
    rw [this]
    exact Finset.sum_congr rfl fun γ _ => mul_comm _ _
  · rw [gU, if_neg hn]; exact Commute.zero_right M

lemma pos_shift (z : Pt ℤ) (u : Us) : padL.pos (padS.shift z u) = padL.pos u + ptR z := shiftPos_padS z u

theorem gU_shift (n : ℕ) (z : Pt ℤ) (u u' : Us) :
    gU χ X p h R n (padS.shift z u) (padS.shift z u') = gU χ X p h R n u u' := by
  unfold gU gA
  rw [pos_shift, pos_shift, add_sub_add_right_eq_sub]; rfl

theorem gU_inv (hχ : IsCutoff χ) (C : Corr χ X p F h) (S : SymP X p) (n : ℕ) (u u' : Us) :
    gU χ X p h R n (padS.inv u) (padS.inv u') = gU χ X p h R n u u' := by
  by_cases hn : n ≤ 2
  · refine Matrix.ext fun α β => ?_
    have e : ∀ w : Us, padL.pos (padS.inv w) = -padL.pos w ∧ (padS.inv w).2 = w.2 := by
      rintro ⟨x, _ | i⟩
      · refine ⟨?_, rfl⟩
        show ptR (-x) + offU none = -(ptR x + offU none)
        rw [Lib.Misc.ptR_neg]; simp [offU]
      · refine ⟨?_, rfl⟩
        show ptR (-x - unit i) + offU (some i) = -(ptR x + offU (some i))
        funext a
        by_cases ha : a = i
        · subst ha; simp [offU, ptR, unit]; ring
        · simp [offU, ptR, unit, ha]
    rw [gU_apply hn, gU_apply hn, (e u).1, (e u').1, (e u).2, (e u').2, ← S.gs_neg hχ C R hn u.2 u'.2 α β (pos_mem u u')]
    congr 2; abel
  · simp only [gU, if_neg hn]

/-! ## The order zero -/

theorem gU_perm (hχ : IsCutoff χ) (C : Corr χ X p F h) (S : SymP X p) (π : Equiv.Perm Dir)
    (hi : ∀ u u', p 0 ((permLS π).act u) ((permLS π).act u') = ((permLS π).sU u * (permLS π).sU u') • p 0 u u')
    (u u' : Us) : gU χ X p h R 0 (padS.perm π u) (padS.perm π u') = gU χ X p h R 0 u u' := by
  refine Matrix.ext fun α β => ?_
  have D := actD_perm π
  have h1 := D.pos u
  have h2 := D.pos u'
  have h3 := D.ty u
  have h4 := D.ty u'
  rw [act_perm] at h1 h2 h3 h4
  rw [gU_apply (Nat.zero_le 2), gU_apply (Nat.zero_le 2), h1, h2, h3, h4, ← map_sub,
    D.gs S hχ C R hi u.2 u'.2 α β (pos_mem u u')]
  simp

theorem gU_refl (hχ : IsCutoff χ) (C : Corr χ X p F h) (S : SymP X p) (k : Dir)
    (hi : ∀ u u', p 0 ((reflLS k).act u) ((reflLS k).act u') = ((reflLS k).sU u * (reflLS k).sU u') • p 0 u u')
    (u u' : Us) : (padS.reflSign k u * padS.reflSign k u') • gU χ X p h R 0 (padS.refl k u) (padS.refl k u') =
      gU χ X p h R 0 u u' := by
  refine Matrix.ext fun α β => ?_
  have D := actD_refl k
  have h1 := D.pos u
  have h2 := D.pos u'
  have h3 := D.ty u
  have h4 := D.ty u'
  rw [act_refl] at h1 h2 h3 h4
  rw [Matrix.smul_apply, gU_apply (Nat.zero_le 2), gU_apply (Nat.zero_le 2), h1, h2, h3, h4, ← map_sub,
    D.gs S hχ C R hi u.2 u'.2 α β (pos_mem u u'), re_ofReal_mul, smul_eq_mul, ← mul_assoc]
  have e : ∀ w : Us, padS.reflSign k w = if w.2 = some k then (-1 : ℝ) else 1 := fun w => rfl
  rw [e, e]
  have e2 : ∀ (P : Prop) [Decidable P], (if P then (-1 : ℝ) else 1) * (if P then (-1 : ℝ) else 1) = 1 := fun P _ => by
    split_ifs <;> norm_num
  rw [mul_mul_mul_comm, e2, e2, one_mul, one_mul]

theorem gU_colour (hχ : IsCutoff χ) (C : Corr χ X p F h) (S : SymP X p)
    (hs : ∀ u u', ∃ r : ℝ, p 0 u u' = r • (1 : LieEnd N)) (u u' : Us) :
    ∃ r : ℝ, gU χ X p h R 0 u u' = r • (1 : LieEnd N) := by
  obtain ⟨r, hr⟩ := gs0_colour S hχ C R hs u.2 u'.2 (pos_mem u u')
  refine ⟨r.re, Matrix.ext fun α β => ?_⟩
  rw [gU_apply (Nat.zero_le 2), hr, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    apply_ite re, zero_re]

end YMFlow.M3.Proofs.Kernels
