module

public import YMFlow.M3.Proofs.Kernels.NCls

/-!
# l.kernels, helper: part (i) for `𝒩`

The coefficients of `𝒩_R` minus those of `N̊_R` are the real parts of `FNc`.
-/

@[expose] public section

noncomputable section

open Set Complex Filter Topology

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

variable {N : ℕ} {χ : ℝ → ℝ} {X : Lie N} {p : ℕ → Us → Us → LieEnd N} {F h : EntF N}

/-- The values on the points at the distance at least `½`. -/
lemma VV_pt (X : Lie N) (F : EntF N) (R : ℝ) {n : ℕ} (hn : n ≤ 2) (α β : LieIdx N) {y : Dir → ℝ} (hy : 1 / 2 ≤ enorm4 y) :
    VV X F R n none none α β y = Eb X n α β y + (Real.log R : ℂ) * PLd X n (none, α) (none, β) y + Fb F n α β y := by
  rw [VV, EX_log X R hn, Eb, Fb, bmp_enorm hy, one_smul, one_smul]

lemma PLd_pt0 (X : Lie N) (α β : LieIdx N) (y : Dir → ℝ) : PLd X 0 (none, α) (none, β) y = 0 := rfl

lemma PLd_pt1 (X : Lie N) (α β : LieIdx N) (y : Dir → ℝ) : PLd X 1 (none, α) (none, β) y = 0 := by
  simp only [PLd, show OmU none none = 0 from rfl, ofReal_zero, mul_zero, zero_mul]

lemma PLd_pt2 (X : Lie N) (α β : LieIdx N) (y : Dir → ℝ) :
    PLd X 2 (none, α) (none, β) y = c4 * A2 X α β / 48 * qfC y := by
  simp only [PLd, dO, Om2_none, if_true]; ring

/-- `𝔮(d+½e_i) - 𝔮(d-½e_i) = ∂_i𝔮(d)`. -/
lemma qfC_cd (i : Dir) (d : Dir → ℝ) : qfC (d + uh i) - qfC (d - uh i) = pd i qfC d := by
  rw [pd_qfC, qfC_eq, qfC_eq]
  have e : ∀ a, uh i a = if a = i then 1 / 2 else 0 := fun a => by
    show (1 / 2 : ℝ) * (Pi.single i (1 : ℝ) : Dir → ℝ) a = _
    rw [Pi.single_apply]; split_ifs <;> ring
  unfold qfrak kq
  simp only [Pi.add_apply, Pi.sub_apply, e]
  fin_cases i <;> · push_cast; simp; ring

/-- The triangle inequality for the Euclidean norm, for the shifts by `½e_i`. -/
lemma enorm_shift {d : Dir → ℝ} (hd : 1 ≤ enorm4 d) (i : Dir) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    1 / 2 ≤ enorm4 (d + σ • uh i) := by
  have h0 : 1 ≤ esq d := by
    have := Real.sq_sqrt (Lib.Misc.esq_nonneg d)
    have h2 := pow_le_pow_left₀ zero_le_one hd 2
    unfold enorm4 at h2
    linarith
  have e : ∀ a, uh i a = if a = i then 1 / 2 else 0 := fun a => by
    show (1 / 2 : ℝ) * (Pi.single i (1 : ℝ) : Dir → ℝ) a = _
    rw [Pi.single_apply]; split_ifs <;> ring
  have h1 : esq (d + σ • uh i) = esq d + σ * d i + 1 / 4 := by
    have hs : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have h3 : ∀ a, (d + σ • uh i) a ^ 2 = d a ^ 2 + (if a = i then σ * d i + 1 / 4 else 0) := fun a => by
      rw [Pi.add_apply, Pi.smul_apply, e, smul_eq_mul]
      by_cases ha : a = i
      · rw [if_pos ha, if_pos ha, ha]; linear_combination (1 / 4) * hs
      · rw [if_neg ha, if_neg ha]; ring
    unfold esq
    rw [Finset.sum_congr rfl fun a _ => h3 a, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i,
      if_pos (Finset.mem_univ i)]; ring
  have h2 : d i ^ 2 ≤ esq d := Finset.single_le_sum (f := fun a => d a ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ i)
  have h4 : 1 / 4 ≤ esq (d + σ • uh i) := by
    rw [h1]
    have : 0 ≤ esq d + σ * d i := by rcases hσ with rfl | rfl <;> nlinarith [sq_nonneg (d i - 1), sq_nonneg (d i + 1)]
    linarith
  have h5 := Real.sqrt_le_sqrt h4
  rwa [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h5

lemma enorm_add {d : Dir → ℝ} (hd : 1 ≤ enorm4 d) (i : Dir) : 1 / 2 ≤ enorm4 (d + uh i) := by
  simpa using enorm_shift hd i (Or.inl rfl)

lemma enorm_sub {d : Dir → ℝ} (hd : 1 ≤ enorm4 d) (i : Dir) : 1 / 2 ≤ enorm4 (d - uh i) := by
  simpa [sub_eq_add_neg] using enorm_shift hd i (Or.inr rfl)

lemma mem_Uo_enorm {d : Dir → ℝ} (hd : 1 ≤ enorm4 d) : d ∈ Uo := by
  have := Lib.Poly.enorm4_le d
  exact mem_Uo (by linarith)

/-- The derivative of the cut off kernel. -/
lemma cdR_Eb (X : Lie N) (n : ℕ) (α β : LieIdx N) {d : Dir → ℝ} (hd : 1 ≤ enorm4 d) (i : Dir) :
    cdR (Eb X n α β) (uh i) d = Eb X n α β (d + uh i) - Eb X n α β (d - uh i) - pd i (EX X 1 n (none, α) (none, β)) d := by
  have h1 : Eb X n α β =ᶠ[𝓝 d] EX X 1 n (none, α) (none, β) := by
    have hc : Continuous fun x : Dir → ℝ => enorm4 x := contDiff_esq'.continuous.sqrt
    filter_upwards [hc.continuousAt.eventually_const_lt (show 1 / 2 < enorm4 d by linarith)] with y hy
    rw [Eb, bmp_enorm hy.le, one_smul]
  rw [cdR, h1.fderiv_eq, uh, map_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, pd]

/-- `∂_iEX^R`. -/
lemma pd_EX (X : Lie N) (R : ℝ) {n : ℕ} (hn : n ≤ 2) (α β : LieIdx N) {d : Dir → ℝ} (hd : d ∈ Uo) (i : Dir) :
    pd i (EX X R n (none, α) (none, β)) d = pd i (EX X 1 n (none, α) (none, β)) d +
      (Real.log R : ℂ) * pd i (PLd X n (none, α) (none, β)) d := by
  have hP : ContDiffOn ℝ ∞ (PLd X n (none, α) (none, β)) Uo := by
    interval_cases n
    · exact contDiffOn_const
    · rw [show PLd X 1 (none, α) (none, β) = fun _ => 0 from funext (PLd_pt1 X α β)]; exact contDiffOn_const
    · rw [show PLd X 2 (none, α) (none, β) = fun y => c4 * A2 X α β / 48 * qfC y from funext (PLd_pt2 X α β)]
      exact (contDiff_const.mul contDiff_qfC).contDiffOn
  rw [show EX X R n (none, α) (none, β) = fun d => EX X 1 n (none, α) (none, β) d +
      (Real.log R : ℂ) * PLd X n (none, α) (none, β) d from funext (EX_log X R hn _ _),
    pd_addU (isCl_EX X 1 hn _ _).1 (contDiffOn_const.mul hP) i hd, pd_cmulU hP _ i hd]

/-- The difference of `PLd`. -/
lemma PLd_cd (X : Lie N) {n : ℕ} (hn : n ≤ 2) (α β : LieIdx N) (d : Dir → ℝ) (i : Dir) :
    PLd X n (none, α) (none, β) (d + uh i) - PLd X n (none, α) (none, β) (d - uh i) =
      pd i (PLd X n (none, α) (none, β)) d := by
  have h0 : pd i (fun _ : Dir → ℝ => (0 : ℂ)) d = 0 := by rw [pd, fderiv_fun_const]; rfl
  interval_cases n
  · exact (sub_self _).trans h0.symm
  · rw [show PLd X 1 (none, α) (none, β) = fun _ => 0 from funext (PLd_pt1 X α β), h0, sub_self]
  · rw [show PLd X 2 (none, α) (none, β) = fun y => c4 * A2 X α β / 48 * qfC y from funext (PLd_pt2 X α β)]
    have h1 : pd i (fun y => c4 * A2 X α β / 48 * qfC y) d = c4 * A2 X α β / 48 * pd i qfC d := by
      rw [pd, pd, fderiv_const_mul (contDiff_qfC.differentiable (by simp) d)]; rfl
    rw [h1, ← qfC_cd]; ring

/-- The complex form of the entries of `𝒩`. -/
def NCx (X : Lie N) (F : EntF N) (R : ℝ) (i : Dir) (j : ℕ) (α β : LieIdx N) (d : Dir → ℝ) : ℂ :=
  ∑ a ∈ Finset.range (j + 1), (-(prp (some i) d / 4)) ^ a / a.factorial *
    ∑ γ, ((adMat X ^ a) α γ : ℂ) * (VV X F R (j - a) none none γ β (d - uh i) -
      (-1) ^ a * VV X F R (j - a) none none γ β (d + uh i))

/-- The part of order zero in `κ`. -/
lemma N0_eq (X : Lie N) (F : EntF N) (R : ℝ) (i : Dir) {n : ℕ} (hn : n ≤ 2) (α β : LieIdx N) {d : Dir → ℝ}
    (hd : 1 ≤ enorm4 d) : VV X F R n none none α β (d - uh i) - VV X F R n none none α β (d + uh i) +
      pd i (EX X R n (none, α) (none, β)) d =
    -(cdR (Eb X n α β) (uh i) d + (Fb F n α β (d + uh i) - Fb F n α β (d - uh i))) := by
  rw [VV_pt X F R hn α β (enorm_add hd i), VV_pt X F R hn α β (enorm_sub hd i), cdR_Eb X n α β hd,
    pd_EX X R hn α β (mem_Uo_enorm hd), ← PLd_cd X hn]
  ring

lemma pow_zero_sum (X : Lie N) (α : LieIdx N) (G : LieIdx N → ℂ) : ∑ γ, ((adMat X ^ 0) α γ : ℂ) * G γ = G α := by
  rw [pow_zero, Finset.sum_eq_single α]
  · rw [Matrix.one_apply_eq, ofReal_one, one_mul]
  · intro b _ hb; rw [Matrix.one_apply_ne (Ne.symm hb), ofReal_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ α) h

/-- The part of order one in `κ`. -/
lemma N1_eq (X : Lie N) (F : EntF N) (R : ℝ) (i : Dir) {n : ℕ} (hn : n ≤ 1) (γ β : LieIdx N) {d : Dir → ℝ}
    (hd : 1 ≤ enorm4 d) : N1 X F i n γ β d = VV X F R n none none γ β (d - uh i) + VV X F R n none none γ β (d + uh i) -
      2 * EX X R n (none, γ) (none, β) d := by
  have hP : ∀ y, PLd X n (none, γ) (none, β) y = 0 := fun y => by
    interval_cases n
    · rfl
    · exact PLd_pt1 X γ β y
  rw [VV_pt X F R (by omega) γ β (enorm_add hd i), VV_pt X F R (by omega) γ β (enorm_sub hd i), EX_log X R (by omega), hP, hP,
    hP, N1, ← sub_eq_add_neg d (uh i), real_smul]
  have e : Eb X n γ β d = EX X 1 n (none, γ) (none, β) d := by rw [Eb, bmp_enorm (by linarith), one_smul]
  rw [e]; push_cast; ring

/-- **The remainder is `FNc`.** -/
theorem NCx_eq (X : Lie N) (F : EntF N) (R : ℝ) (i : Dir) {j : ℕ} (hj : j ≤ 2) (α β : LieIdx N) {d : Dir → ℝ}
    (hd : 1 ≤ enorm4 d) : NCx X F R i j α β d - bN X R i α β d j = FNc X F i α β j d := by
  have hk : ∀ (n : ℕ), n ≤ 1 → ∑ γ, (-(1 / 4) * (adMat X α γ : ℂ)) * N1 X F i n γ β d =
      -(1 / 4) * ∑ γ, (adMat X α γ : ℂ) * (VV X F R n none none γ β (d - uh i) + VV X F R n none none γ β (d + uh i)) +
        1 / 2 * ∑ γ, (adMat X α γ : ℂ) * EX X R n (none, γ) (none, β) d := fun n hn => by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun γ _ => by rw [N1_eq X F R i hn γ β hd]; ring
  have h0 := N0_eq X F R i hj α β hd
  interval_cases j
  · simp only [NCx, bN, FNc]
    rw [← h0, Finset.sum_range_one, pow_zero_sum]
    simp
  · simp only [NCx, bN, FNc]
    rw [← h0, hk 0 (by norm_num), Finset.sum_range_succ, Finset.sum_range_one, pow_zero_sum]
    simp only [pow_one, Nat.sub_zero, Nat.sub_self, one_ne_zero, if_false, pow_zero, Nat.factorial, Nat.cast_one, neg_mul,
      one_mul, sub_neg_eq_add]
    push_cast; ring
  · simp only [NCx, bN, FNc]
    have h2 : ∑ γ, (-(1 / 32) * ((adMat X ^ 2) α γ : ℂ)) * ((Eb X 0 γ β (d + uh i) - Eb X 0 γ β (d - uh i)) +
        (Fb F 0 γ β (d + uh i) - Fb F 0 γ β (d - uh i))) = 1 / 32 * ∑ γ, ((adMat X ^ 2) α γ : ℂ) *
          (VV X F R 0 none none γ β (d - uh i) - VV X F R 0 none none γ β (d + uh i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [VV_pt X F R (by omega) γ β (enorm_add hd i), VV_pt X F R (by omega) γ β (enorm_sub hd i), PLd_pt0, PLd_pt0]
      ring
    rw [← h0, hk 1 le_rfl, h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero_sum]
    simp only [pow_one, Nat.sub_zero, Nat.sub_self, OfNat.ofNat_ne_zero, if_false, pow_zero, Nat.factorial, neg_mul,
      one_mul, sub_neg_eq_add, show 2 - 1 = 1 from rfl, neg_one_sq]
    push_cast; ring

/-! ## Part (i) for `𝒩` -/

lemma gU_pt (C : Corr χ X p F h) (R : ℝ) {n : ℕ} (hn : n ≤ 2) (x y : Pt ℤ) (γ β : LieIdx N) :
    gU χ X p h R n (eP x) (eP y) γ β = (VV X F R n none none γ β (ptR x - ptR y)).re := by
  have e : padL.pos (eP x) - padL.pos (eP y) = ptR x - ptR y := by
    show padS.pos (eP x) - padS.pos (eP y) = _
    rw [pos_eP, pos_eP]
  have hm := pos_mem (eP x) (eP y)
  rw [gU_apply hn, C.Gs_eq R hn _ _ _ _ hm, e]; rfl

lemma ends_sub (e : Link ℤ) (x : Pt ℤ) : ptR x - ptR e.tgt = ptR x - midpt e - uh e.2 ∧
    ptR x - ptR e.1 = ptR x - midpt e + uh e.2 := by
  have h1 : midpt e = ptR e.1 + uh e.2 := rfl
  have h2 : ptR e.tgt = ptR e.1 + uh e.2 + uh e.2 := by
    funext a
    show ((e.tgt a : ℤ) : ℝ) = (e.1 a : ℝ) + (1 / 2 : ℝ) * (Pi.single e.2 (1 : ℝ) : Dir → ℝ) a +
      (1 / 2 : ℝ) * (Pi.single e.2 (1 : ℝ) : Dir → ℝ) a
    rw [Link.tgt, Pi.add_apply, Int.cast_add, Lib.Torus.unit_apply', Pi.single_apply]
    split_ifs <;> ring
  rw [h1, h2]
  constructor <;> abel

lemma nT_re {c : ℝ} {Cj : ℕ → ℝ} {W : LocalTerms N c Cj} (C : Corr χ X p F h) (R : ℝ)
    (H : GData W X (gU χ X p h R)) {j : ℕ} (hj : j ≤ 2) (e : Link ℤ) (x : Pt ℤ) (α β : LieIdx N) :
    nT X (gU χ X p h R) j e x β α = (NCx X F R e.2 j α β (ptR x - midpt e)).re := by
  rw [H.nT_entry, NCx, re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e1 : (-(prp (some e.2) (ptR x - midpt e) / 4)) ^ a / (a.factorial : ℂ) =
      (((-(perpV (ptR x - midpt e) e.2 / 4)) ^ a / a.factorial : ℝ) : ℂ) := by rw [prp_some]; push_cast; rfl
  rw [e1, re_ofReal_mul, re_sum]
  congr 1
  refine Finset.sum_congr rfl fun γ _ => ?_
  have e2 : ((-1 : ℂ)) ^ a = (((-1 : ℝ) ^ a : ℝ) : ℂ) := by push_cast; rfl
  rw [e2, re_ofReal_mul, sub_re, re_ofReal_mul, gU_pt C R (by omega), gU_pt C R (by omega), (ends_sub e x).1,
    (ends_sub e x).2]

/-- **Part (i) for `𝒩`.** -/
theorem partI_N {c : ℝ} {Cj : ℕ → ℝ} {W : LocalTerms N c Cj} (C : Corr χ X p F h)
    (H : ∀ R, GData W X (gU χ X p h R)) (j : Fin 3) : ∃ FN : Dir → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ,
    (∀ i' α β, IsFundSolBound (-5) j (FN i' α β)) ∧ ∀ R, 2 ≤ R → ∀ x e' α β, 1 ≤ enorm4 (ptR x - midpt e') →
      taylorCoeff j (fun t => (((SK X (gU χ X p h R)).mul (Dker0 X).adj).frame X ptSites linkSites t x e' -
        Ncirc X t R e'.2 (ptR x - midpt e')) α β) = FN e'.2 α β (ptR x - midpt e') := by
  have h0 : ∀ (i : Dir) (α β : LieIdx N), ∃ G : (Dir → ℝ) → ℝ, IsFundSolBound (-5) j G ∧
      ∀ x, 1 ≤ enorm4 x → G x = (FNc X F i α β j x).re := fun i α β =>
    exists_fsb ((isCl_FNc C i α β (j := j) (by omega)).cast (by push_cast; ring))
  choose FN h1 h2 using h0
  refine ⟨FN, h1, fun R hR x e' α β hd => ?_⟩
  have hN := Ncirc_poly X (R := R) (hR := by linarith) (hx := mem_Uo_enorm hd) (i := e'.2) (α := α) (β := β)
  rw [h2 _ _ _ _ hd, (H R).N_frame, ← NCx_eq X F R e'.2 (j := j) (by omega) α β hd, sub_re,
    ← nT_re C R (H R) (by omega)]
  have h3 := tc_frame_sub X ptSites linkSites (fun n x e => (nT X (gU χ X p h R) n e x).transpose) j x e' α β
    (M := 4) (by norm_num) (c := fun t => Ncirc X t R e'.2 (ptR x - midpt e'))
    (a := fun n => (((bN X R e'.2 α β (ptR x - midpt e') n).re : ℝ) : ℂ)) (fun t => by rw [hN]; push_cast; rfl)
  rw [ofReal_re] at h3
  exact h3

end YMFlow.M3.Proofs.Kernels
