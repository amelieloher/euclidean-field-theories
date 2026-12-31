module

public import YMFlow.M3.Proofs.Kernels.ExplT
public import YMFlow.M3.Proofs.Kernels.Bump
public import YMFlow.M3.Proofs.Kernels.GDat

/-!
# l.kernels, helper: parts (i) (for `𝒢` and `𝒮`) and (ii)

The coefficients in transport frames are `Re Gs_j = Re (EX_j + F_j)`; the differences from the kernels of the continuum
are `Re F_j`, the same for all `R`, and the dependence on `log R` is affine.
-/

@[expose] public section

noncomputable section

open Set Complex Filter Topology

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

variable {N : ℕ} {χ : ℝ → ℝ} {S S' : Type}

lemma tc_frameK (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (f : ℕ → S → S' → LieEnd N) (j : Fin 3) (s : S)
    (s' : S') (α β : LieIdx N) :
    taylorCoeff j (fun t => (Lib.Resolvent.frameK X dS dS' f).frame X dS dS' t s s' α β) = f j s s' α β := by
  have h := congrFun (congrFun (Lib.Taylor.tcM_frame_ofFrame X dS dS' (Lib.Resolvent.frameFun f) s s' (Lib.Resolvent.smM_frameFun f s s') j) α) β
  rw [Lib.Resolvent.tcM_frameFun f s s' (by omega)] at h
  exact h

/-- The difference with a polynomial in `t`. -/
lemma tc_frame_sub (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (f : ℕ → S → S' → LieEnd N) (j : Fin 3) (s : S)
    (s' : S') (α β : LieIdx N) {M : ℕ} (hM : 3 ≤ M) {c : ℝ → LieEnd N} {a : ℕ → ℂ}
    (h : ∀ t, (c t α β : ℂ) = ∑ n ∈ Finset.range M, (t : ℂ) ^ n * a n) :
    taylorCoeff j (fun t => ((Lib.Resolvent.frameK X dS dS' f).frame X dS dS' t s s' - c t) α β) = f j s s' α β - (a j).re := by
  obtain ⟨h1, h2⟩ := taylorCoeff_cpoly M h (j := j) (by omega) (by omega)
  have h3 := Lib.Taylor.taylorCoeff_sub (Lib.Taylor.smM_frame X dS dS' (Lib.Resolvent.frameK X dS dS' f) s s' α β) h2 (n := j) (by omega)
  rw [h1, tc_frameK] at h3
  exact h3

variable {X : Lie N} {p : ℕ → Us → Us → LieEnd N} {F h : EntF N}

lemma gU_diff (C : Corr χ X p F h) (R : ℝ) (j : Fin 3) (u u' : Us) (α β : LieIdx N) :
    gU χ X p h R j u u' α β - (EX X R j (u.2, α) (u'.2, β) (padL.pos u - padL.pos u')).re =
      (F j u.2 u'.2 α β (padL.pos u - padL.pos u')).re := by
  rw [gU_apply (by omega), C.Gs_eq R (by omega) _ _ _ _ (pos_mem u u'), VV, add_re, add_sub_cancel_left]

lemma ne_zero_of_enorm {x : Dir → ℝ} (hx : 1 ≤ enorm4 x) : x ≠ 0 := by
  rintro rfl
  have : enorm4 (0 : Dir → ℝ) = 0 := by simp [enorm4, esq]
  linarith

lemma exists_F (C : Corr χ X p F h) (j : Fin 3) (o o' : Option Dir) (α β : LieIdx N) : ∃ G : (Dir → ℝ) → ℝ,
    IsFundSolBound (-4) j G ∧ ∀ x, 1 ≤ enorm4 x → G x = (F j o o' α β x).re :=
  exists_fsb (by
    have := C.cl j (by omega) o o' α β
    rwa [show (((-4 : ℤ) : ℝ) + 2 * ((j : ℕ) : ℝ)) = 2 * ((j : ℕ) : ℝ) - 4 by push_cast; ring])

/-- **Part (i) for `𝒢`.** -/
theorem partI_G (C : Corr χ X p F h) (j : Fin 3) : ∃ FG : Dir → Dir → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ,
    (∀ i i' α β, IsFundSolBound (-4) j (FG i i' α β)) ∧ ∀ R, 2 ≤ R → ∀ e e' α β, 1 ≤ enorm4 (midpt e - midpt e') →
      taylorCoeff j (fun t => ((GK X (gU χ X p h R)).frame X linkSites linkSites t e e' -
        Gcirc X t R e.2 e'.2 (midpt e - midpt e')) α β) = FG e.2 e'.2 α β (midpt e - midpt e') := by
  choose FG h1 h2 using fun (i i' : Dir) (α β : LieIdx N) => exists_F C j (some i) (some i') α β
  refine ⟨FG, h1, fun R hR e e' α β hd => ?_⟩
  rw [h2 _ _ _ _ _ hd, GK, tc_frame_sub X linkSites linkSites _ j e e' α β le_rfl fun t =>
    Gcirc_poly X t (by linarith) (ne_zero_of_enorm hd) e.2 e'.2 α β]
  exact gU_diff C R j (eL e) (eL e') α β

/-- **Part (i) for `𝒮`.** -/
theorem partI_S (C : Corr χ X p F h) (j : Fin 3) : ∃ FS : LieIdx N → LieIdx N → (Dir → ℝ) → ℝ,
    (∀ α β, IsFundSolBound (-4) j (FS α β)) ∧ ∀ R, 2 ≤ R → ∀ x x' α β, 1 ≤ enorm4 (ptR x - ptR x') →
      taylorCoeff j (fun t => ((SK X (gU χ X p h R)).frame X ptSites ptSites t x x' -
        Scirc X t R (ptR x - ptR x')) α β) = FS α β (ptR x - ptR x') := by
  choose FS h1 h2 using fun (α β : LieIdx N) => exists_F C j none none α β
  refine ⟨FS, h1, fun R hR x x' α β hd => ?_⟩
  rw [h2 _ _ _ hd, SK, tc_frame_sub X ptSites ptSites _ j x x' α β le_rfl fun t =>
    Scirc_poly X t (by linarith) (ne_zero_of_enorm hd) α β]
  have h := gU_diff C R j (eP x) (eP x') α β
  have e : padL.pos (eP x) - padL.pos (eP x') = ptR x - ptR x' := by
    show padS.pos (eP x) - padS.pos (eP x') = _
    rw [pos_eP, pos_eP]
  rwa [e] at h

/-- The coefficients are affine in `log R`. -/
lemma gU_deriv (j : Fin 3) (u u' : Us) (α β : LieIdx N) (r : ℝ) (s : Set ℝ) :
    HasDerivWithinAt (fun r => gU χ X p h (Real.exp r) j u u' α β)
      (PLd X j (u.2, α) (u'.2, β) (padL.pos u - padL.pos u')).re s r := by
  have e : (fun r => gU χ X p h (Real.exp r) j u u' α β) = fun r =>
      (Kf χ X p h j u.2 u'.2 α β (padL.pos u - padL.pos u') + PL X 1 j (u.2, α) (u'.2, β) (padL.pos u - padL.pos u')).re +
        r * (PLd X j (u.2, α) (u'.2, β) (padL.pos u - padL.pos u')).re := by
    funext r
    rw [gU_apply (by omega), Gs, PL_log X _ (by omega), Real.log_exp, ← add_assoc, add_re, re_ofReal_mul]
  rw [e]
  have := ((hasDerivAt_id r).mul_const (PLd X j (u.2, α) (u'.2, β) (padL.pos u - padL.pos u')).re).const_add
    (Kf χ X p h j u.2 u'.2 α β (padL.pos u - padL.pos u') + PL X 1 j (u.2, α) (u'.2, β) (padL.pos u - padL.pos u')).re
  rw [one_mul] at this
  exact this.hasDerivWithinAt

/-- **Part (ii).** -/
theorem partII (R : ℝ) (j : Fin 3) :
    (∀ e e' α β, HasDerivWithinAt (fun r => taylorCoeff j fun t =>
        (GK X (gU χ X p h (Real.exp r))).frame X linkSites linkSites t e e' α β)
      (taylorCoeff j fun t => Gdot X t e.2 e'.2 (midpt e - midpt e') α β) (Set.Ici (Real.log 2)) (Real.log R)) ∧
    ∀ x x' α β, HasDerivWithinAt (fun r => taylorCoeff j fun t =>
        (SK X (gU χ X p h (Real.exp r))).frame X ptSites ptSites t x x' α β)
      (taylorCoeff j fun t => Sdot X t (ptR x - ptR x') α β) (Set.Ici (Real.log 2)) (Real.log R) := by
  refine ⟨fun e e' α β => ?_, fun x x' α β => ?_⟩
  · rw [(taylorCoeff_cpoly 3 (fun t => Gdot_poly X t e.2 e'.2 (midpt e - midpt e') α β) (j := j) (by omega) (by omega)).1]
    simp only [GK, tc_frameK]
    exact gU_deriv j (eL e) (eL e') α β _ _
  · rw [(taylorCoeff_cpoly 3 (fun t => Sdot_poly X t (ptR x - ptR x') α β) (j := j) (by omega) (by omega)).1]
    simp only [SK, tc_frameK]
    have h := gU_deriv (χ := χ) (X := X) (p := p) (h := h) j (eP x) (eP x') α β (Real.log R) (Set.Ici (Real.log 2))
    have e : padL.pos (eP x) - padL.pos (eP x') = ptR x - ptR x' := by
      show padS.pos (eP x) - padS.pos (eP x') = _
      rw [pos_eP, pos_eP]
    rwa [e] at h

end YMFlow.M3.Proofs.Kernels
