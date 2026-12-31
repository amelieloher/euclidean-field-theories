module

public import YMFlow.M3.Proofs.Ends.Lines
public import YMFlow.M3.Statements.Frames

/-!
# l.ends, helper: the retained lines are the continuum lines up to `O₀` (B:616, B:632)

`LineOk` for the coarse family `J.Gc` and for the fine family at the length `bR`, both from x.scaling (iii).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open scoped ContDiff

open YMFlow YMFlow.M3 YMFlow.M3.TwoVertices YMFlow.Lib.Ward

variable {N : ℕ} {ε : ℝ} {b : ℕ} {X : Lie N}

theorem gcf_zero (i i' : Dir) (α β : LieIdx N) (R : ℝ) (j : Fin 3) : gcf X i i' α β R j 0 = 0 := by
  have h1 : varsig R 0 = 0 := by unfold varsig; rw [YMFlow.Lib.Misc.enorm4_zero, zero_div, Real.log_zero]
  have h2 : esq 0 = 0 := by unfold esq; simp
  have h3 : qfrak 0 = 0 := by unfold qfrak; simp
  have h4 : ∀ i, perpV 0 i = 0 := fun i => by unfold perpV; rw [Matrix.mulVec_zero]; rfl
  unfold gcf
  fin_cases j <;> simp [h1, h2, h3, h4]

/-- The continuum line with its zero extension, as a polynomial in `t`. -/
theorem ext_poly (a t R : ℝ) (i i' : Dir) (x : Dir → ℝ) (α β : LieIdx N) :
    (a • extZero (Gcirc X t R i i') x : LieEnd N) α β = ∑ j : Fin 3, t ^ (j : ℕ) * (a * gcf X i i' α β R j x) := by
  rw [Matrix.smul_apply, smul_eq_mul]
  have h : (extZero (Gcirc X t R i i') x : LieEnd N) α β = ∑ j : Fin 3, t ^ (j : ℕ) * gcf X i i' α β R j x := by
    by_cases h : x = 0
    · have e : (extZero (Gcirc X t R i i') x : LieEnd N) = 0 := if_pos h
      rw [e, h]
      refine ((Finset.sum_eq_zero fun j _ => ?_).symm : (0 : ℝ) = _)
      rw [gcf_zero, mul_zero]
    · have e : (extZero (Gcirc X t R i i') x : LieEnd N) = Gcirc X t R i i' x := if_neg h
      rw [e, gcirc_entry]
  rw [h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The coefficients of the continuum line. -/
theorem ext_coef (dS : SiteData (Link ℤ)) (a R : ℝ) (j : Fin 3) (e e' : Link ℤ) (α β : LieIdx N) :
    taylorCoeff j (fun t => (TKer.ofFrame X dS dS fun t e e' => a • extZero (Gcirc X t R e.2 e'.2) (dS.pos e - dS.pos e')).frame X dS dS t e e' α β) =
      a * gcf X e.2 e'.2 α β R j (dS.pos e - dS.pos e') := by
  have he : ∀ α β, (fun t : ℝ => (a • extZero (Gcirc X t R e.2 e'.2) (dS.pos e - dS.pos e')) α β) =
      fun t => ∑ i : Fin 3, t ^ (i : ℕ) * (a * gcf X e.2 e'.2 α β R i (dS.pos e - dS.pos e')) := fun α β => funext fun t =>
    ext_poly a t R e.2 e'.2 _ α β
  have hs : YMFlow.Lib.Taylor.SmM fun t : ℝ => a • extZero (Gcirc X t R e.2 e'.2) (dS.pos e - dS.pos e') := fun α β =>
    (congrArg (ContDiff ℝ 2) (he α β)).mpr (ContDiff.sum fun i _ => (contDiff_id.pow _).mul contDiff_const)
  have h := YMFlow.Lib.Taylor.tcM_frame_ofFrame X dS dS (fun t e e' => a • extZero (Gcirc X t R e.2 e'.2) (dS.pos e - dS.pos e')) e e' hs j
  refine (congrFun (congrFun h α) β).trans ((congrArg (taylorCoeff j) (he α β)).trans ?_)
  rw [YMFlow.Lib.Taylor.taylorCoeff_sum _ (f := fun (i : Fin 3) t => t ^ (i : ℕ) * (a * gcf X e.2 e'.2 α β R i (dS.pos e - dS.pos e')))
    (fun i => (contDiff_id.pow _).mul contDiff_const) (by omega), Finset.sum_eq_single j]
  · rw [YMFlow.Lib.Taylor.taylorCoeff_pow_mul, if_pos rfl]
  · intro i _ hi
    rw [YMFlow.Lib.Taylor.taylorCoeff_pow_mul, if_neg fun q => hi (Fin.ext q.symm)]
  · exact fun q => absurd (Finset.mem_univ _) q

/-- **The line**, for a retained inclusion `ι` with constant length `ℓ`. -/
theorem line_in {T : Type} {ι : Link ℤ → JLink} {dR dS : SiteData (Link ℤ)} {F : ℝ → TKer N (Link ℤ) (Link ℤ)} {ty : Link ℤ → T} (mT : STyp → T)
    {a : ℝ} (hp : dR.pos = dS.pos) (hq : ∀ e, (jointSiteSites b).pos (.inl (ι e)) = dS.pos e) (hm : ∀ e, mT (sType b (.inl (ι e))) = ty e)
    (hd : ∀ e, sDir (.inl (ι e)) = some e.2) (hl : ∀ e e', sLen b (.inl (ι e)) * sLen b (.inl (ι e')) = a)
    (h : IsClassO X dS dS ty ty 0 fun R => F R - TKer.ofFrame X dS dS fun t e e' => a • extZero (Gcirc X t R e.2 e'.2) (dS.pos e - dS.pos e')) :
    LineOk b X ι dR F := by
  obtain ⟨-, C, Cq, Fn, h⟩ := h
  have key : ∀ R j e e' α β, cfR X dR F R j e e' α β - led b X R j (.inl (ι e)) (.inl (ι e')) α β =
      taylorCoeff j fun t => (F R - TKer.ofFrame X dS dS fun t e e' =>
        a • extZero (Gcirc X t R e.2 e'.2) (dS.pos e - dS.pos e')).frame X dS dS t e e' α β := fun R j e e' α β => by
    rw [YMFlow.Lib.Resolvent.taylorCoeff_frame_sub, ext_coef]
    have e1 : cfR X dR F R j e e' α β = taylorCoeff j fun t => (F R).frame X dS dS t e e' α β := by
      unfold cfR TKer.frame
      rw [hp]
    have e2 : led b X R j (.inl (ι e)) (.inl (ι e')) α β = a * gcf X e.2 e'.2 α β R j (dS.pos e - dS.pos e') := by
      unfold led jd
      rw [hl, hd, hd, hq, hq]
      rfl
    rw [e1, e2]
  have hj : ∀ e e', jd b (.inl (ι e)) (.inl (ι e')) = dS.pos e - dS.pos e' := fun e e' => by
    unfold jd; rw [hq, hq]
  refine ⟨C, Cq, fun R j τ τ' => Fn R j (mT τ) (mT τ'), fun R hR j => ⟨fun e e' α β q => ?_, fun e e' α β q => ?_, fun τ τ' α β => (h R hR j).2.2 _ _ α β⟩⟩
  · rw [key]
    rw [hj] at q
    exact (h R hR j).1 e e' α β q
  · rw [key]
    rw [hj] at q ⊢
    show _ = Fn R j (mT (sType b (.inl (ι e)))) (mT (sType b (.inl (ι e')))) α β _
    rw [hm, hm]
    exact (h R hR j).2.1 e e' α β q

/-- The types of the fine links. -/
private def tyF : STyp → Bool × Pt ℤ × Option Dir := Sum.elim (fun p => (true, p.2.1, some p.2.2)) fun x => (true, x, none)

theorem cellOff_one (x : Pt ℤ) : cellOffZ 1 x = 0 := funext fun k => by
  show x k % ((1 : ℕ) : ℤ) = 0
  simp

variable {K : Construction N ε}

/-- **The coarse line** (x.scaling (iii) with `b = 1`). -/
theorem line_coarse (hSc : Scaling.Stmt N ε K) {q : ℕ} (hq : 1 ≤ q) (Fd : M2.PertFlow K q) (hX : ‖X‖ ≤ 1)
    {G : ℝ → TKer N (Link ℤ) (Link ℤ)} {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)} (hF : IsFundSol (Fd.Winf 0).toLocalTerms X G S) :
    LineOk b X Sum.inr linkSites G := by
  have h := (((hSc q hq Fd X hX 1 le_rfl).1 G S hF).2).1
  have hp : (fineLinkSites 1).pos = linkSites.pos := funext fun e => by
    show ((1 : ℕ) : ℝ)⁻¹ • midpt e = midpt e
    rw [Nat.cast_one, inv_one, one_smul]
  have hG : (fun R : ℝ => (G ((1 : ℕ) * R)).fluxScale 1) = G := funext fun R => by
    rw [Nat.cast_one, one_mul]
    funext n
    show (((1 : ℕ) : ℝ) ^ (2 * (n : ℕ)))⁻¹ • G R n = G R n
    rw [Nat.cast_one, one_pow, inv_one, one_smul]
  refine line_in (ι := Sum.inr) (dR := linkSites) (dS := fineLinkSites 1) (ty := JSpace.fineL.typ 1) (a := (((1 : ℕ) : ℝ) ^ 2)⁻¹) (T := Bool × Pt ℤ × Option Dir) tyF hp.symm
    (fun e => (congrFun hp e).symm) (fun e => ?_) (fun e => rfl) (fun e e' => ?_) ?_
  · show (true, (0 : Pt ℤ), some e.2) = (true, cellOffZ 1 e.1, some e.2)
    rw [cellOff_one]
  · show (1 : ℝ) * 1 = _
    norm_num
  · have e : (fun R => G R - TKer.ofFrame X (fineLinkSites 1) (fineLinkSites 1) fun t e e' =>
        (((1 : ℕ) : ℝ) ^ 2)⁻¹ • extZero (Gcirc X t R e.2 e'.2) ((fineLinkSites 1).pos e - (fineLinkSites 1).pos e')) =
      fun R => (G ((1 : ℕ) * R)).fluxScale 1 - TKer.ofFrame X (fineLinkSites 1) (fineLinkSites 1) fun t e e' =>
        (((1 : ℕ) : ℝ) ^ 2)⁻¹ • extZero (Gcirc X t R e.2 e'.2) ((fineLinkSites 1).pos e - (fineLinkSites 1).pos e') := funext fun R =>
      congrArg (· - _) (congrFun hG R).symm
    rw [e]
    exact h

/-- **The fine line** at the length `bR` (x.scaling (iii)). -/
theorem line_fine (hSc : Scaling.Stmt N ε K) {q : ℕ} (hq : 1 ≤ q) (Fd : M2.PertFlow K q) (hX : ‖X‖ ≤ 1) (hb : 0 < b)
    {G : ℝ → TKer N (Link ℤ) (Link ℤ)} {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)} (hF : IsFundSol (Fd.Winf 0).toLocalTerms X G S) :
    LineOk b X Sum.inl (fineLinkSites b) fun R => (G (b * R)).fluxScale b :=
  line_in (ι := Sum.inl) (dR := fineLinkSites b) (dS := fineLinkSites b) (ty := JSpace.fineL.typ b) (a := ((b : ℝ) ^ 2)⁻¹) tyF rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun e e' => (by rw [pow_two, mul_inv] : (b : ℝ)⁻¹ * (b : ℝ)⁻¹ = ((b : ℝ) ^ 2)⁻¹))
    (((hSc q hq Fd X hX b hb).1 G S hF).2).1

/-! ## The retained links -/

theorem ret_coarse : RetOk b Sum.inr linkSites fun τ => ∃ p, τ = .inl (false, p) where
  inj := Sum.inr_injective
  typ s := by
    rcases s with (e | e) | x
    · exact ⟨fun ⟨p, h⟩ => by simp [sType, jType] at h, fun ⟨p, h⟩ => by simp at h⟩
    · exact ⟨fun _ => ⟨e, rfl⟩, fun _ => ⟨(0, e.2), rfl⟩⟩
    · exact ⟨fun ⟨p, h⟩ => by simp [sType] at h, fun ⟨p, h⟩ => by simp at h⟩
  pos _ := rfl

theorem ret_fine : RetOk b Sum.inl (fineLinkSites b) fun τ => ∃ p, τ = .inl (true, p) where
  inj := Sum.inl_injective
  typ s := by
    rcases s with (e | e) | x
    · exact ⟨fun _ => ⟨e, rfl⟩, fun _ => ⟨(cellOffZ b e.1, e.2), rfl⟩⟩
    · exact ⟨fun ⟨p, h⟩ => by simp [sType, jType] at h, fun ⟨p, h⟩ => by simp at h⟩
    · exact ⟨fun ⟨p, h⟩ => by simp [sType] at h, fun ⟨p, h⟩ => by simp at h⟩
  pos _ := rfl

end YMFlow.M3.Proofs.Ends
