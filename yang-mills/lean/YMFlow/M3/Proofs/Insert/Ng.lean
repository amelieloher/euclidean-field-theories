module

public import YMFlow.M3.Proofs.Insert.Nf
public import YMFlow.Lib.Misc.PE1

/-!
# l.insert, helper: the coefficients of `𝒩^χ - N̊^χ`

With `f = (0,i'')`, `d_e = m_f - m_e`, `u = z + d_e`: `[t]` of the frame of `𝒩^χ` is
`-Σ_γA_{αγ}Σ_e K₀(f,e)_{βγ}F_{e.2}(u)`, `F_i = χ_Rm₁(i,·)`; Taylor to order four in `d_e`, the moments of `K₀`
(`mom_K0`) and the identity `Q1_eq` leave `FN₁ = -Σ_γA_{αγ}Σ_e K₀(f,e)_{βγ}Rem₄F_{e.2}(-d_e)(z)`. At order two the
same with `K₁` (to order two, `mom_K1`) and `Σ_a d_aH_{i,a} + K_i` (to orders three and four), and `Q2_eq`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.Insert

open YMFlow YMFlow.M3 YMFlow.LocalTerms

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The remainder part at order one. -/
def FN1 (W : LocalTerms N c Cj) (X : Lie N) (χ : ℝ → ℝ) (R : ℝ) (i'' : Dir) (α β : LieIdx N) (z : Dir → ℝ) : ℝ :=
  -∑ γ, adMat X α γ * ∑' e, Lib.Ward.Kq W X 0 (Lib.Laplace.eO i'') e β γ * Rem 4 (F1 χ R e.2) (-YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e) z

/-- The remainder part at order two. -/
def FN2 (W : LocalTerms N c Cj) (X : Lie N) (χ : ℝ → ℝ) (R : ℝ) (i'' : Dir) (α β : LieIdx N) (z : Dir → ℝ) : ℝ :=
  -∑ γ, adMat X α γ * ∑' e, Lib.Ward.Kq W X 1 (Lib.Laplace.eO i'') e β γ * Rem 2 (F1 χ R e.2) (-YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e) z -
    ∑ γ, (adMat X ^ 2) α γ * (∑ a, ∑' e, (Lib.Ward.Kq W X 0 (Lib.Laplace.eO i'') e β γ * YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e a) *
      Rem 3 (Hf χ R e.2 a) (-YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e) z +
      ∑' e, Lib.Ward.Kq W X 0 (Lib.Laplace.eO i'') e β γ * Rem 4 (F2 χ R e.2) (-YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e) z)

theorem contDiff_F1 {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (R : ℝ) (i : Dir) : ContDiff ℝ ∞ (F1 χ R i) :=
  (contDiff_chiR hχ R).mul (contDiff_m1 i)

theorem contDiff_F2 {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (R : ℝ) (i : Dir) : ContDiff ℝ ∞ (F2 χ R i) :=
  (contDiff_chiR hχ R).mul (contDiff_m2 i)

theorem sc_Hf {χ : ℝ → ℝ} (hχ : IsCutoff χ) (ia : Dir × Dir) : Sc 2 fun R z => Hf χ R ia.1 ia.2 z :=
  (sc_chiR_P hχ ((contDiff_Bv ia.2).mul (contDiff_m1 ia.1)) 2 fun r z => by
    rw [m1_smul]
    simp only [Bv, Pi.smul_apply, smul_eq_mul]
    ring).of_eq (by norm_num)

theorem bnd_of_sc {ι : Type*} [Fintype ι] {a : ℝ} {f : ι → ℝ → (Dir → ℝ) → ℝ} (hf : ∀ k, Sc a (f k)) (L : ℕ)
    {R : ℝ} (hR : 2 ≤ R) : ∃ b : ℝ, ∀ k y, ‖iteratedFDeriv ℝ L (f k R) y‖ ≤ b := by
  obtain ⟨B, hB⟩ := sc_uniform hf L
  exact ⟨B * R ^ (a - L), fun k y => hB k R hR y⟩

theorem adMat_anti (X : Lie N) (β γ : LieIdx N) : adMat X γ β = -adMat X β γ := by
  have h := congrFun (congrFun (YMFlow.Lib.SUChart.adMat_transpose X) β) γ
  simpa using h

theorem sum_adMat_adMat (X : Lie N) (α β : LieIdx N) :
    ∑ γ, adMat X α γ * adMat X β γ = -(adMat X ^ 2) α β := by
  rw [pow_two, Matrix.mul_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun γ _ => by rw [adMat_anti X β γ]; ring

theorem mom_K0' (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) {C : ℕ → ℝ} (hS : SpinB W X C)
    (i'' i : Dir) (β γ : LieIdx N) (a0 : ℝ) (a1 : Dir → ℝ) (a2 : Dir → Dir → ℝ) (a3 : Dir → Dir → Dir → ℝ) :
    ∑' e, YMFlow.Lib.OneStep.wv i e * Lib.Ward.Kq W X 0 (Lib.Laplace.eO i'') e β γ * pe a0 a1 a2 a3 (YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e) =
      (if β = γ then 1 else 0) * mq a2 i'' i :=
  mom_K0 W hX hS i'' i β γ a0 a1 a2 a3

theorem sum_delta (A : LieEnd N) (α β : LieIdx N) (y : ℝ) :
    ∑ x, A α x * ((if β = x then 1 else 0) * y) = A α β * y := by
  simp

/-- The common start: `[t^j]` of the frame of `𝒩^χ - N̊^χ`. -/
theorem N_coef_start (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) {χ : ℝ → ℝ} (hχ : IsCutoff χ) {R : ℝ}
    (hR : 2 ≤ R) {j : ℕ} (hj : j ≤ 2) (x : Pt ℤ) (e'' : Link ℤ) (α β : LieIdx N) :
    taylorCoeff j (fun t => ((NchiKer W χ X R).frame X ptSites linkSites t x e'' -
        extZero (NchiCirc χ X t R e''.2) (ptR x - midpt e'')) α β) =
      -(∑' e, chiR χ R (ptR x - midpt e'' + YMFlow.Lib.Misc.dv (Lib.Laplace.eO e''.2) e) *
        YMFlow.Lib.Taylor.tcM j (fun t => YMFlow.Lib.Critical.EP X (Lib.Ward.flx (ptR x - midpt e'') (YMFlow.Lib.Misc.dv (Lib.Laplace.eO e''.2) e))
          (YMFlow.Lib.Critical.m1 e.2 (ptR x - midpt e'' + YMFlow.Lib.Misc.dv (Lib.Laplace.eO e''.2) e)) (YMFlow.Lib.Critical.m2 e.2 (ptR x - midpt e'' + YMFlow.Lib.Misc.dv (Lib.Laplace.eO e''.2) e)) t *
          (Lib.Ward.KH W X (Lib.Laplace.eO e''.2) e t).transpose) α β) -
      YMFlow.Lib.Critical.ec 0 (Np χ R e''.2 (ptR x - midpt e'')) (Nq χ R e''.2 (ptR x - midpt e'')) j * (adMat X ^ j) α β := by
  simp only [Matrix.sub_apply]
  rw [YMFlow.Lib.Taylor.taylorCoeff_sub_CriticalField ((Lib.Taylor.smoothM_frame X _ _ _ x e'').at hj α β) ((smoothM_Ncirc χ X R _ _).at hj α β),
    tc_Ncirc χ X (by positivity) hj]
  rw [Lib.Ward.NchiKer_eq]
  simp only [Lib.Ward.frame_neg, Matrix.neg_apply]
  rw [YMFlow.Lib.Misc.tc_neg ((Lib.Taylor.smoothM_frame X _ _ (Lib.Ward.MK W X (chiR χ R)) x e'').at hj α β),
    Lib.Ward.MK_coef W hX (YMFlow.Lib.Misc.chiR_abs hχ R) hj x e'' α β]

/-- **Order one.** -/
theorem N_coef1 (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) {C : ℕ → ℝ} (hS : SpinB W X C)
    {χ : ℝ → ℝ} (hχ : IsCutoff χ) {R : ℝ} (hR : 2 ≤ R) (x : Pt ℤ) (e'' : Link ℤ) (α β : LieIdx N) :
    taylorCoeff 1 (fun t => ((NchiKer W χ X R).frame X ptSites linkSites t x e'' -
        extZero (NchiCirc χ X t R e''.2) (ptR x - midpt e'')) α β) = FN1 W X χ R e''.2 α β (ptR x - midpt e'') := by
  rw [N_coef_start W hX hχ hR (by norm_num) x e'' α β]
  set z := ptR x - midpt e''
  set i'' := e''.2
  simp only [Lib.Ward.tcM_term_one W hX]
  obtain ⟨b, hb⟩ := bnd_of_sc (sc_F1 hχ) 4 hR
  have hms := fun γ => mom_split W (Lib.Laplace.eO i'') (fun e => Lib.Ward.Kq W X 0 (Lib.Laplace.eO i'') e β γ)
    (fun e => Lib.Ward.abs_Kq_le W hX (by norm_num) _ e β γ) (fun i v => F1 χ R i (z + v))
    (fun i v => Rem 4 (F1 χ R i) (-v) z) (fun i => F1 χ R i z) (fun i a => dd (F1 χ R i) (ev a) z)
    (fun i a b => (1 / 2) * dd (dd (F1 χ R i) (ev b)) (ev a) z)
    (fun i a b c => (1 / 6) * dd (dd (dd (F1 χ R i) (ev c)) (ev b)) (ev a) z)
    (fun i v => taylor_pe4 (contDiff_F1 hχ.1 R i) z v)
    (summable_rem (contDiff_F1 hχ.1 R) hb W (Lib.Laplace.eO i'') _ (fun e => Lib.Ward.abs_Kq_le W hX (by norm_num) _ e β γ) z)
  have hrw : ∀ e, chiR χ R (z + YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e) *
      (YMFlow.Lib.Critical.m1 e.2 (z + YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e) * ∑ γ, adMat X α γ * Lib.Ward.Kq W X 0 (Lib.Laplace.eO i'') e β γ) =
      ∑ γ, adMat X α γ * (Lib.Ward.Kq W X 0 (Lib.Laplace.eO i'') e β γ * F1 χ R e.2 (z + YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e)) := by
    intro e
    simp only [Finset.mul_sum, F1]
    exact Finset.sum_congr rfl fun γ _ => by ring
  simp only [hrw]
  rw [Summable.tsum_finsetSum fun γ _ => (hms γ).1.mul_left _]
  simp only [tsum_mul_left, fun γ => (hms γ).2, mom_K0' W hX hS, ← Finset.mul_sum, Q1_eq hχ.1]
  simp only [FN1, YMFlow.Lib.Critical.ec, if_true, pow_one, mul_add, Finset.sum_add_distrib]
  rw [sum_delta]
  ring

theorem summable_remB {L : ℕ} {f : Dir → (Dir → ℝ) → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) {b : ℝ}
    (hb : ∀ i y, ‖iteratedFDeriv ℝ L (f i) y‖ ≤ b) (g : Link ℤ) (B r : Link ℤ → ℝ)
    (hB : Summable fun e => B e * (1 + ‖YMFlow.Lib.Misc.dv g e‖) ^ L) (hr : ∀ e, |r e| ≤ B e) (z : Dir → ℝ) :
    Summable fun e => r e * Rem L (f e.2) (-YMFlow.Lib.Misc.dv g e) z := by
  refine (hB.mul_left b).of_norm_bounded fun e => ?_
  have h1 := rem_iter_bound L 0 (hf e.2) (fun y => by rw [Nat.zero_add]; exact hb e.2 y) (-YMFlow.Lib.Misc.dv g e) z
  rw [norm_iteratedFDeriv_zero, norm_neg] at h1
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb e.2 0)
  have h2 : ‖YMFlow.Lib.Misc.dv g e‖ ^ L ≤ (1 + ‖YMFlow.Lib.Misc.dv g e‖) ^ L := pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg (YMFlow.Lib.Misc.dv g e)]) L
  rw [Real.norm_eq_abs, abs_mul]
  calc |r e| * |Rem L (f e.2) (-YMFlow.Lib.Misc.dv g e) z| ≤ B e * (b * (1 + ‖YMFlow.Lib.Misc.dv g e‖) ^ L) :=
        mul_le_mul (hr e) ((Real.norm_eq_abs _ ▸ h1).trans (mul_le_mul_of_nonneg_left h2 hb0)) (abs_nonneg _)
          ((abs_nonneg _).trans (hr e))
    _ = b * (B e * (1 + ‖YMFlow.Lib.Misc.dv g e‖) ^ L) := by ring

theorem dom_weight3 (W : LocalTerms N c Cj) (g : Link ℤ) (M : ℕ) :
    Summable fun e => 2 * YMFlow.Lib.Taylor.dom W g e * (1 + ‖YMFlow.Lib.Misc.dv g e‖) * (1 + ‖YMFlow.Lib.Misc.dv g e‖) ^ M :=
  (dom_weight2 W g (M + 1)).congr fun e => by ring

theorem abs_Kq_d_le (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) {q : ℕ} (hq : q ≤ 2) (g e : Link ℤ)
    (β γ : LieIdx N) (a : Dir) : |Lib.Ward.Kq W X q g e β γ * YMFlow.Lib.Misc.dv g e a| ≤ 2 * YMFlow.Lib.Taylor.dom W g e * (1 + ‖YMFlow.Lib.Misc.dv g e‖) := by
  rw [abs_mul]
  exact mul_le_mul (Lib.Ward.abs_Kq_le W hX hq g e β γ) (abs_apply_le _ a) (abs_nonneg _)
    (mul_nonneg (by norm_num) (YMFlow.Lib.Taylor.dom_nonneg W g e))

/-- The function of `d` multiplying `K₀` at order two: `Σ_a d_aH_{i,a}(z + d) + K_i(z + d)`. -/
def G2 (χ : ℝ → ℝ) (R : ℝ) (z : Dir → ℝ) (i : Dir) (v : Dir → ℝ) : ℝ :=
  ∑ a, v a * Hf χ R i a (z + v) + F2 χ R i (z + v)

theorem G2_taylor {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (R : ℝ) (z : Dir → ℝ) (i : Dir) (v : Dir → ℝ) :
    G2 χ R z i v = pe (F2 χ R i z) (fun a => Hf χ R i a z + dd (F2 χ R i) (ev a) z)
      (fun a b => dd (Hf χ R i a) (ev b) z + (1 / 2) * dd (dd (F2 χ R i) (ev b)) (ev a) z)
      (fun a b c => (1 / 2) * dd (dd (Hf χ R i a) (ev c)) (ev b) z +
        (1 / 6) * dd (dd (dd (F2 χ R i) (ev c)) (ev b)) (ev a) z) v +
      (∑ a, v a * Rem 3 (Hf χ R i a) (-v) z + Rem 4 (F2 χ R i) (-v) z) := by
  rw [G2, taylor_peH (contDiff_Hf hχ R i) z v, taylor_pe4 (contDiff_F2 hχ R i) z v]
  simp only [pe, add_mul, Finset.sum_add_distrib, zero_add]
  ring

/-- **Order two.** -/
theorem N_coef2 (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) {C : ℕ → ℝ} (hS : SpinB W X C)
    {χ : ℝ → ℝ} (hχ : IsCutoff χ) {R : ℝ} (hR : 2 ≤ R) (x : Pt ℤ) (e'' : Link ℤ) (α β : LieIdx N) :
    taylorCoeff 2 (fun t => ((NchiKer W χ X R).frame X ptSites linkSites t x e'' -
        extZero (NchiCirc χ X t R e''.2) (ptR x - midpt e'')) α β) = FN2 W X χ R e''.2 α β (ptR x - midpt e'') := by
  rw [N_coef_start W hX hχ hR (by norm_num) x e'' α β]
  set z := ptR x - midpt e''
  set i'' := e''.2
  simp only [Lib.Ward.tcM_term_two W hX]
  obtain ⟨b1, hb1⟩ := bnd_of_sc (sc_F1 hχ) 2 hR
  obtain ⟨b2, hb2⟩ := bnd_of_sc (sc_F2 hχ) 4 hR
  obtain ⟨b3, hb3⟩ := bnd_of_sc (sc_Hf hχ) 3 hR
  have hR1 : ∀ γ, Summable fun e => Lib.Ward.Kq W X 1 (Lib.Laplace.eO i'') e β γ * Rem 2 (F1 χ R e.2) (-YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e) z :=
    fun γ => summable_rem (contDiff_F1 hχ.1 R) hb1 W (Lib.Laplace.eO i'') _
      (fun e => Lib.Ward.abs_Kq_le W hX (by norm_num) _ e β γ) z
  have hR4 : ∀ γ, Summable fun e => Lib.Ward.Kq W X 0 (Lib.Laplace.eO i'') e β γ * Rem 4 (F2 χ R e.2) (-YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e) z :=
    fun γ => summable_rem (contDiff_F2 hχ.1 R) hb2 W (Lib.Laplace.eO i'') _
      (fun e => Lib.Ward.abs_Kq_le W hX (by norm_num) _ e β γ) z
  have hR3 : ∀ γ a, Summable fun e => (Lib.Ward.Kq W X 0 (Lib.Laplace.eO i'') e β γ * YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e a) *
      Rem 3 (Hf χ R e.2 a) (-YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e) z :=
    fun γ a => summable_remB (f := fun i => Hf χ R i a) (fun i => contDiff_Hf hχ.1 R i a)
      (fun i y => hb3 (i, a) y) (Lib.Laplace.eO i'') _ _ (dom_weight3 W (Lib.Laplace.eO i'') 3)
      (fun e => abs_Kq_d_le W hX (by norm_num) _ e β γ a) z
  have hRm : ∀ γ, Summable fun e => Lib.Ward.Kq W X 0 (Lib.Laplace.eO i'') e β γ * (∑ a, YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e a *
      Rem 3 (Hf χ R e.2 a) (-YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e) z + Rem 4 (F2 χ R e.2) (-YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e) z) := fun γ =>
    ((summable_sum fun a _ => hR3 γ a).add (hR4 γ)).congr fun e => by
      simp only [mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by ring
  have hmsA := fun γ => mom_split W (Lib.Laplace.eO i'') (fun e => Lib.Ward.Kq W X 1 (Lib.Laplace.eO i'') e β γ)
    (fun e => Lib.Ward.abs_Kq_le W hX (by norm_num) _ e β γ) (fun i v => F1 χ R i (z + v))
    (fun i v => Rem 2 (F1 χ R i) (-v) z) (fun i => F1 χ R i z) (fun i a => dd (F1 χ R i) (ev a) z)
    (fun _ => 0) (fun _ => 0) (fun i v => taylor_pe2 z v (contDiff_F1 hχ.1 R i)) (hR1 γ)
  have hmsB := fun γ => mom_split W (Lib.Laplace.eO i'') (fun e => Lib.Ward.Kq W X 0 (Lib.Laplace.eO i'') e β γ)
    (fun e => Lib.Ward.abs_Kq_le W hX (by norm_num) _ e β γ) (G2 χ R z)
    (fun i v => ∑ a, v a * Rem 3 (Hf χ R i a) (-v) z + Rem 4 (F2 χ R i) (-v) z)
    (fun i => F2 χ R i z) (fun i a => Hf χ R i a z + dd (F2 χ R i) (ev a) z)
    (fun i a b => dd (Hf χ R i a) (ev b) z + (1 / 2) * dd (dd (F2 χ R i) (ev b)) (ev a) z)
    (fun i a b c => (1 / 2) * dd (dd (Hf χ R i a) (ev c)) (ev b) z +
        (1 / 6) * dd (dd (dd (F2 χ R i) (ev c)) (ev b)) (ev a) z)
    (G2_taylor hχ.1 R z) (hRm γ)
  have hrw : ∀ e, chiR χ R (z + YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e) *
      (YMFlow.Lib.Critical.m1 e.2 (z + YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e) * ∑ γ, adMat X α γ * Lib.Ward.Kq W X 1 (Lib.Laplace.eO i'') e β γ +
        (Lib.Ward.flx z (YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e) * YMFlow.Lib.Critical.m1 e.2 (z + YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e) + YMFlow.Lib.Critical.m2 e.2 (z + YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e)) *
          ∑ γ, (adMat X ^ 2) α γ * Lib.Ward.Kq W X 0 (Lib.Laplace.eO i'') e β γ) =
      ∑ γ, adMat X α γ * (Lib.Ward.Kq W X 1 (Lib.Laplace.eO i'') e β γ * F1 χ R e.2 (z + YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e)) +
        ∑ γ, (adMat X ^ 2) α γ * (Lib.Ward.Kq W X 0 (Lib.Laplace.eO i'') e β γ * G2 χ R z e.2 (YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e)) := by
    intro e
    have e1 : ∀ (M : LieEnd N) (q : ℕ) (y : ℝ), ∑ γ, M α γ * (Lib.Ward.Kq W X q (Lib.Laplace.eO i'') e β γ * y) =
        y * ∑ γ, M α γ * Lib.Ward.Kq W X q (Lib.Laplace.eO i'') e β γ := fun M q y => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun γ _ => by ring
    have e3 : ∑ a, YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e a * Hf χ R e.2 a (z + YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e) =
        chiR χ R (z + YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e) * Lib.Ward.flx z (YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e) * YMFlow.Lib.Critical.m1 e.2 (z + YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e) := by
      rw [flx_eq, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by simp only [Hf]; ring
    rw [e1, e1, G2, e3]
    simp only [F1, F2]
    ring
  simp only [hrw]
  rw [Summable.tsum_add (summable_sum fun γ _ => (hmsA γ).1.mul_left _)
      (summable_sum fun γ _ => (hmsB γ).1.mul_left _),
    Summable.tsum_finsetSum fun γ _ => (hmsA γ).1.mul_left _,
    Summable.tsum_finsetSum fun γ _ => (hmsB γ).1.mul_left _]
  simp only [tsum_mul_left, fun γ => (hmsA γ).2, fun γ => (hmsB γ).2, mom_K0' W hX hS, mom_K1 W hX hS,
    ← Finset.mul_sum]
  have hsplit : ∀ γ, ∑' e, Lib.Ward.Kq W X 0 (Lib.Laplace.eO i'') e β γ * (∑ a, YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e a *
      Rem 3 (Hf χ R e.2 a) (-YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e) z + Rem 4 (F2 χ R e.2) (-YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e) z) =
      ∑ a, ∑' e, (Lib.Ward.Kq W X 0 (Lib.Laplace.eO i'') e β γ * YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e a) * Rem 3 (Hf χ R e.2 a) (-YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e) z +
        ∑' e, Lib.Ward.Kq W X 0 (Lib.Laplace.eO i'') e β γ * Rem 4 (F2 χ R e.2) (-YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e) z := by
    intro γ
    rw [← Summable.tsum_finsetSum fun a _ => hR3 γ a, ← Summable.tsum_add (summable_sum fun a _ => hR3 γ a) (hR4 γ)]
    refine tsum_congr fun e => ?_
    simp only [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [hsplit]
  have hK : ∀ γ, ∑ i, F1 χ R i z * (-(3 / 2) * OmegaM i'' i * adMat X β γ) =
      -((3 / 2) * ∑ i, OmegaM i'' i * F1 χ R i z) * adMat X β γ := fun γ => by
    rw [neg_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [hK]
  have hQ := Q2_eq hχ.1 R i'' z
  have hAA := sum_adMat_adMat X α β
  simp only [FN2, YMFlow.Lib.Critical.ec, mul_add, Finset.sum_add_distrib, sum_delta]
  have hS1 : ∀ K : ℝ, ∑ γ, adMat X α γ * (K * adMat X β γ) = K * ∑ γ, adMat X α γ * adMat X β γ := fun K => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun γ _ => by ring
  rw [hS1, hAA]
  norm_num

  linear_combination (-(adMat X ^ 2) α β) * hQ

end YMFlow.M3.Proofs.Insert
