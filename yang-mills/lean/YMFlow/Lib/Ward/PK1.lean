module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import YMFlow.M3.Statements.Common
public import YMFlow.Lib.Critical.Critical10
public import YMFlow.Lib.Series.Series08

/-!
# YMFlow.Lib.Ward.PK1

Library subject `Ward`: declarations used by other proofs and the proof declarations they need,
copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Insert.Gc`
- `YMFlow.M3.Proofs.Insert.Na`
- `YMFlow.M3.Proofs.Insert.Nb`
- `YMFlow.M3.Proofs.Insert.Nf`
- `YMFlow.M3.Proofs.Insert.Ni`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Ward

open scoped ContDiff
open YMFlow YMFlow.M3
variable {N : ℕ}

/-- The colour factors are bounded uniformly in `‖X‖ ≤ 1`. -/
def KB (N : ℕ) : ℝ := YMFlow.Lib.Taylor.mx (1 : LieEnd N) * (1 + YMFlow.Lib.Taylor.KA N) ^ 2

theorem KB_nonneg : 0 ≤ KB N := mul_nonneg (YMFlow.Lib.Taylor.mx_nonneg _) (sq_nonneg _)

theorem abs_adMat_pow_le {X : Lie N} (hX : ‖X‖ ≤ 1) {j : ℕ} (hj : j ≤ 2) (α β : LieIdx N) :
    |(adMat X ^ j) α β| ≤ KB N := by
  refine (YMFlow.Lib.Taylor.abs_le_mx _ α β).trans ((YMFlow.Lib.Taylor.mx_pow_le _ j).trans (mul_le_mul_of_nonneg_left ?_ (YMFlow.Lib.Taylor.mx_nonneg _)))
  exact (pow_le_pow_left₀ (YMFlow.Lib.Taylor.mx_nonneg _) (YMFlow.Lib.Taylor.mx_adMat_le hX) j).trans
    (YMFlow.Lib.Taylor.pow_le_one_add_sq YMFlow.Lib.Taylor.KA_nonneg hj)

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open Filter Topology
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `MK ψ = (ψℳ̇)𝒦`. -/
def MK (W : LocalTerms N c Cj) (X : Lie N) (ψ : (Dir → ℝ) → ℝ) : TKer N (Pt ℤ) (Link ℤ) :=
  ((MdotKer X).cutoff ptSites linkSites ψ).mul (Kker W X)

/-- The part of `Φ(f,e)` which comes from `𝒦`. -/
def KH (W : LocalTerms N c Cj) (X : Lie N) (f e : Link ℤ) (t : ℝ) : LieEnd N :=
  YMFlow.Lib.Taylor.Phi W X t f e - ∑ x ∈ ({f.1, f.tgt} : Finset (Pt ℤ)), (YMFlow.Lib.Taylor.sg f x * YMFlow.Lib.Taylor.sg e x) • YMFlow.Lib.SUChart.Ex X (YMFlow.Lib.Taylor.bx f e x * t)

/-- The flux `½(d₀z₁ - z₀d₁)`. -/
def flx (z d : Dir → ℝ) : ℝ := (1 / 2) * (d 0 * z 1 - z 0 * d 1)

theorem KH_eq (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (f e : Link ℤ) (t : ℝ) :
    KH W X f e t = YMFlow.Lib.Taylor.HH W X f e t * YMFlow.Lib.SUChart.Ex X (YMFlow.Lib.Taylor.aE f e * t) := by
  rw [KH, YMFlow.Lib.Taylor.Phi_nf W hX, add_sub_cancel_right]
  rfl

theorem smoothM_KH (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (f e : Link ℤ) :
    YMFlow.Lib.Taylor.SmoothM fun t => KH W X f e t := by
  simp only [KH_eq W hX]
  exact (YMFlow.Lib.Taylor.HH_smooth W hX f e).mul (YMFlow.Lib.Taylor.smoothM_Ex X _)

theorem Kt_KH (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (t : ℝ) (e e'' : Link ℤ) :
    YMFlow.Lib.Taylor.Kt W X t e e'' = YMFlow.Lib.SUChart.Ex X (YMFlow.Lib.Misc.kU (midpt e) (midpt e'') * t) * (KH W X e'' e t).transpose := by
  have hc : ∀ s, YMFlow.Lib.SUChart.Ex X s * (YMFlow.Lib.Taylor.HH W X e'' e t).transpose = (YMFlow.Lib.Taylor.HH W X e'' e t).transpose * YMFlow.Lib.SUChart.Ex X s := by
    intro s
    have h := congrArg Matrix.transpose (YMFlow.Lib.Taylor.HH_commute W hX e'' e t (-s))
    rw [Matrix.transpose_mul, Matrix.transpose_mul, YMFlow.Lib.SUChart.Ex_transpose, neg_neg] at h
    exact h.symm
  rw [KH_eq W hX, YMFlow.Lib.Critical.Kt_symm W X t e'' e]
  unfold YMFlow.Lib.Taylor.Kt
  rw [YMFlow.Lib.Taylor.Th_eq, YMFlow.Lib.Taylor.Th_eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    YMFlow.Lib.SUChart.Ex_transpose, YMFlow.Lib.SUChart.Ex_transpose]
  simp only [← hc]
  simp only [← Matrix.mul_assoc, ← YMFlow.Lib.SUChart.Ex_add]
  congr 2
  simp only [YMFlow.Lib.Taylor.aE, YMFlow.Lib.Taylor.rho, YMFlow.Lib.Misc.kU]
  ring

theorem KH_shift (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (u : Pt ℤ) (f e : Link ℤ) (t : ℝ) :
    KH W X (YMFlow.Lib.Misc.tl u f) (YMFlow.Lib.Misc.tl u e) t = KH W X f e t := by
  unfold KH
  rw [YMFlow.Lib.Taylor.Phi_shift W hX, YMFlow.Lib.Taylor.sum_pair_link, YMFlow.Lib.Taylor.sum_pair_link, YMFlow.Lib.Taylor.tgt_shL]
  have h1 : (YMFlow.Lib.Misc.tl u f).1 = f.1 + u := rfl
  rw [h1, YMFlow.Lib.Taylor.sg_shL, YMFlow.Lib.Taylor.sg_shL, YMFlow.Lib.Taylor.sg_shL, YMFlow.Lib.Taylor.sg_shL, YMFlow.Lib.Taylor.bx_shL, YMFlow.Lib.Taylor.bx_shL]

theorem dv_shift (u : Pt ℤ) (f e : Link ℤ) : YMFlow.Lib.Misc.dv (YMFlow.Lib.Misc.tl u f) (YMFlow.Lib.Misc.tl u e) = YMFlow.Lib.Misc.dv f e := by
  funext a
  simp only [YMFlow.Lib.Misc.dv, Pi.sub_apply, YMFlow.Lib.Taylor.midpt_shL]
  ring

theorem summable_MKterm (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) {ψ : (Dir → ℝ) → ℝ}
    (hψ : ∀ y, |ψ y| ≤ 1) (a b : Fin 3) (x : Pt ℤ) (e'' : Link ℤ) (α β : LieIdx N) :
    Summable fun e => (((MdotKer X).cutoff ptSites linkSites ψ) a x e * Kker W X b e e'') α β := by
  have hs := (YMFlow.Lib.Critical.mulSummable_MK W hX a b x e'' α β).abs
  refine Summable.of_norm_bounded hs fun e => ?_
  show ‖((ψ (ptR x - midpt e) • MdotKer X a x e) * Kker W X b e e'') α β‖ ≤ _
  rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hψ _)

theorem MKterm_eq (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (ψ : (Dir → ℝ) → ℝ) (n : Fin 3) (x : Pt ℤ)
    (e e'' : Link ℤ) :
    ∑ a : Fin 3, ∑ b : Fin 3, (if (a : ℕ) + b = n then
      ((MdotKer X).cutoff ptSites linkSites ψ) a x e * Kker W X b e e'' else 0) =
      ψ (ptR x - midpt e) • YMFlow.Lib.Taylor.tcM n (fun t => YMFlow.Lib.Critical.Mt X t x e * YMFlow.Lib.Taylor.Kt W X t e e'') := by
  have h : ∀ a b : Fin 3, ((MdotKer X).cutoff ptSites linkSites ψ) a x e * Kker W X b e e'' =
      ψ (ptR x - midpt e) • (YMFlow.Lib.Taylor.tcM a (fun t => YMFlow.Lib.Critical.Mt X t x e) * YMFlow.Lib.Taylor.tcM b (fun t => YMFlow.Lib.Taylor.Kt W X t e e'')) := by
    intro a b
    show (ψ (ptR x - midpt e) • MdotKer X a x e) * Kker W X b e e'' = _
    rw [YMFlow.Lib.Critical.MdotKer_tcM, YMFlow.Lib.Taylor.Kker_eq W hX, Matrix.smul_mul]
  simp only [h]
  rw [YMFlow.Lib.Taylor.sum_fin3_conv n (fun a b => ψ (ptR x - midpt e) •
      (YMFlow.Lib.Taylor.tcM a (fun t => YMFlow.Lib.Critical.Mt X t x e) * YMFlow.Lib.Taylor.tcM b (fun t => YMFlow.Lib.Taylor.Kt W X t e e''))),
    YMFlow.Lib.Taylor.tcM_mul (YMFlow.Lib.Critical.smoothM_Mt X x e) (YMFlow.Lib.Taylor.smoothM_Kt W hX e e'') (by omega), Finset.smul_sum]

theorem summable_term (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) {ψ : (Dir → ℝ) → ℝ}
    (hψ : ∀ y, |ψ y| ≤ 1) (n : Fin 3) (x : Pt ℤ) (e'' : Link ℤ) (α β : LieIdx N) :
    Summable fun e => ψ (ptR x - midpt e) * YMFlow.Lib.Taylor.tcM n (fun t => YMFlow.Lib.Critical.Mt X t x e * YMFlow.Lib.Taylor.Kt W X t e e'') α β := by
  have h : ∀ e, ψ (ptR x - midpt e) * YMFlow.Lib.Taylor.tcM n (fun t => YMFlow.Lib.Critical.Mt X t x e * YMFlow.Lib.Taylor.Kt W X t e e'') α β =
      ∑ a : Fin 3, ∑ b : Fin 3, (if (a : ℕ) + b = n then
        (((MdotKer X).cutoff ptSites linkSites ψ) a x e * Kker W X b e e'') α β else 0) := by
    intro e
    rw [← smul_eq_mul, ← Matrix.smul_apply, ← MKterm_eq W hX ψ n x e e'']
    simp only [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> rfl
  simp only [h]
  refine summable_sum fun a _ => summable_sum fun b _ => ?_
  split_ifs
  · exact summable_MKterm W hX hψ a b x e'' α β
  · exact summable_zero

theorem MK_entry (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) {ψ : (Dir → ℝ) → ℝ}
    (hψ : ∀ y, |ψ y| ≤ 1) (n : Fin 3) (x : Pt ℤ) (e'' : Link ℤ) (α β : LieIdx N) :
    MK W X ψ n x e'' α β = ∑' e, ψ (ptR x - midpt e) * YMFlow.Lib.Taylor.tcM n (fun t => YMFlow.Lib.Critical.Mt X t x e * YMFlow.Lib.Taylor.Kt W X t e e'') α β := by
  have h1 : ∀ a b : Fin 3, (if (a : ℕ) + b = n then ∑' e,
      ((MdotKer X).cutoff ptSites linkSites ψ) a x e * Kker W X b e e'' else 0) α β =
      ∑' e, (if (a : ℕ) + b = n then (((MdotKer X).cutoff ptSites linkSites ψ) a x e * Kker W X b e e'') α β
        else 0) := by
    intro a b
    split_ifs
    · exact YMFlow.Lib.Series.tsumM_apply (fun γ δ => summable_MKterm W hX hψ a b x e'' γ δ) α β
    · simp
  have h2 : ∀ e, ψ (ptR x - midpt e) * YMFlow.Lib.Taylor.tcM n (fun t => YMFlow.Lib.Critical.Mt X t x e * YMFlow.Lib.Taylor.Kt W X t e e'') α β =
      ∑ a : Fin 3, ∑ b : Fin 3, (if (a : ℕ) + b = n then
        (((MdotKer X).cutoff ptSites linkSites ψ) a x e * Kker W X b e e'') α β else 0) := by
    intro e
    rw [← smul_eq_mul, ← Matrix.smul_apply, ← MKterm_eq W hX ψ n x e e'']
    simp only [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> rfl
  have hs : ∀ a b : Fin 3, Summable fun e => (if (a : ℕ) + b = n then
      (((MdotKer X).cutoff ptSites linkSites ψ) a x e * Kker W X b e e'') α β else 0) := by
    intro a b
    split_ifs
    · exact summable_MKterm W hX hψ a b x e'' α β
    · exact summable_zero
  unfold MK TKer.mul
  simp only [Matrix.sum_apply, h1, h2]
  rw [Summable.tsum_finsetSum fun a _ => summable_sum fun b _ => hs a b]
  exact Finset.sum_congr rfl fun a _ => (Summable.tsum_finsetSum fun b _ => hs a b).symm

theorem MK_frame (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) {ψ : (Dir → ℝ) → ℝ}
    (hψ : ∀ y, |ψ y| ≤ 1) {j : ℕ} (hj : j ≤ 2) (x : Pt ℤ) (e'' : Link ℤ) (α β : LieIdx N) :
    taylorCoeff j (fun t => (MK W X ψ).frame X ptSites linkSites t x e'' α β) =
      ∑' e, ψ (ptR x - midpt e) *
        YMFlow.Lib.Taylor.tcM j (fun t => Upsilon X t (midpt e'') (ptR x) * (YMFlow.Lib.Critical.Mt X t x e * YMFlow.Lib.Taylor.Kt W X t e e'')) α β := by
  have hU : YMFlow.Lib.Taylor.SmoothM fun t => Upsilon X t (midpt e'') (ptR x) := by
    simp only [YMFlow.Lib.SUChart.Upsilon_eq_Ex]
    exact YMFlow.Lib.Taylor.smoothM_Ex X _
  have hE : YMFlow.Lib.Taylor.SmoothM fun t => (MK W X ψ).eval t x e'' :=
    YMFlow.Lib.Taylor.SmoothM.sum _ fun n _ => YMFlow.Lib.Taylor.SmoothM.smul (contDiff_id.pow (n : ℕ)) (YMFlow.Lib.Taylor.SmoothM.const _)
  have hT : ∀ e, YMFlow.Lib.Taylor.SmoothM fun t => YMFlow.Lib.Critical.Mt X t x e * YMFlow.Lib.Taylor.Kt W X t e e'' :=
    fun e => (YMFlow.Lib.Critical.smoothM_Mt X x e).mul (YMFlow.Lib.Taylor.smoothM_Kt W hX e e'')
  have h0 : taylorCoeff j (fun t => (MK W X ψ).frame X ptSites linkSites t x e'' α β) =
      YMFlow.Lib.Taylor.tcM j (fun t => Upsilon X t (midpt e'') (ptR x) * (MK W X ψ).eval t x e'') α β := rfl
  have hl : ∀ l ∈ Finset.range (j + 1), ∀ γ, YMFlow.Lib.Taylor.tcM (j - l) (fun t => (MK W X ψ).eval t x e'') γ β =
      ∑' e, ψ (ptR x - midpt e) * YMFlow.Lib.Taylor.tcM (j - l) (fun t => YMFlow.Lib.Critical.Mt X t x e * YMFlow.Lib.Taylor.Kt W X t e e'') γ β := by
    intro l hl γ
    have h := YMFlow.Lib.Taylor.tcM_eval (MK W X ψ) x e'' ⟨j - l, by have := Finset.mem_range.1 hl; omega⟩
    rw [h, MK_entry W hX hψ]
  have hs : ∀ l ∈ Finset.range (j + 1), ∀ γ ∈ (Finset.univ : Finset (LieIdx N)), Summable fun e =>
      YMFlow.Lib.Taylor.tcM l (fun t => Upsilon X t (midpt e'') (ptR x)) α γ * (ψ (ptR x - midpt e) *
        YMFlow.Lib.Taylor.tcM (j - l) (fun t => YMFlow.Lib.Critical.Mt X t x e * YMFlow.Lib.Taylor.Kt W X t e e'') γ β) := by
    intro l hl γ _
    have := Finset.mem_range.1 hl
    exact (summable_term W hX hψ ⟨j - l, by omega⟩ x e'' γ β).mul_left _
  rw [h0, YMFlow.Lib.Taylor.tcM_mul hU hE hj]
  simp only [Matrix.sum_apply, Matrix.mul_apply]
  rw [Finset.sum_congr rfl fun l hl' => Finset.sum_congr rfl fun γ _ => by rw [hl l hl' γ]]
  simp only [← tsum_mul_left]
  rw [Finset.sum_congr rfl fun l hl' => (Summable.tsum_finsetSum fun γ hγ => hs l hl' γ hγ).symm,
    ← Summable.tsum_finsetSum fun l hl' => summable_sum fun γ hγ => hs l hl' γ hγ]
  refine tsum_congr fun e => ?_
  rw [YMFlow.Lib.Taylor.tcM_mul hU (hT e) hj]
  simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun γ _ => ?_
  ring

theorem prod_eq (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (t : ℝ) (x : Pt ℤ) (e e'' : Link ℤ) :
    Upsilon X t (midpt e'') (ptR x) * (YMFlow.Lib.Critical.Mt X t x e * YMFlow.Lib.Taylor.Kt W X t e e'') =
      YMFlow.Lib.Critical.EP X (flx (ptR x - midpt e'') (midpt e'' - midpt e)) (YMFlow.Lib.Critical.m1 e.2 (ptR x - midpt e)) (YMFlow.Lib.Critical.m2 e.2 (ptR x - midpt e)) t *
        (KH W X e'' e t).transpose := by
  rw [YMFlow.Lib.Critical.Upsilon_rh, YMFlow.Lib.Critical.Mt_eq, Kt_KH W hX, YMFlow.Lib.Critical.EP, YMFlow.Lib.Critical.EP]
  set a := YMFlow.Lib.Misc.kU (midpt e'') (ptR x)
  set r := YMFlow.Lib.Misc.kU (ptR x) (midpt e)
  set b := YMFlow.Lib.Misc.kU (midpt e) (midpt e'')
  set P := YMFlow.Lib.Critical.Pf X (YMFlow.Lib.Critical.m1 e.2 (ptR x - midpt e)) (YMFlow.Lib.Critical.m2 e.2 (ptR x - midpt e)) t
  set K := (KH W X e'' e t).transpose
  have hf : flx (ptR x - midpt e'') (midpt e'' - midpt e) = a + r + b := by
    simp only [flx, a, r, b, YMFlow.Lib.Misc.kU, Pi.sub_apply]
    ring
  calc YMFlow.Lib.SUChart.Ex X (a * t) * (YMFlow.Lib.SUChart.Ex X (r * t) * P * (YMFlow.Lib.SUChart.Ex X (b * t) * K))
      = YMFlow.Lib.SUChart.Ex X (a * t) * YMFlow.Lib.SUChart.Ex X (r * t) * (P * YMFlow.Lib.SUChart.Ex X (b * t)) * K := by simp only [Matrix.mul_assoc]
    _ = YMFlow.Lib.SUChart.Ex X (a * t) * YMFlow.Lib.SUChart.Ex X (r * t) * (YMFlow.Lib.SUChart.Ex X (b * t) * P) * K := by rw [(YMFlow.Lib.Critical.commute_Ex_Pf X _ _ _ t).eq]
    _ = YMFlow.Lib.SUChart.Ex X ((a + r + b) * t) * P * K := by
        rw [show (a + r + b) * t = a * t + r * t + b * t by ring, YMFlow.Lib.SUChart.Ex_add, YMFlow.Lib.SUChart.Ex_add]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hf]

/-- **The coefficients of the frame of `(ψℳ̇)𝒦`**, `z = x - m''`, `f = (0,i'')`. -/
theorem MK_coef (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) {ψ : (Dir → ℝ) → ℝ}
    (hψ : ∀ y, |ψ y| ≤ 1) {j : ℕ} (hj : j ≤ 2) (x : Pt ℤ) (e'' : Link ℤ) (α β : LieIdx N) :
    taylorCoeff j (fun t => (MK W X ψ).frame X ptSites linkSites t x e'' α β) =
      ∑' e, ψ (ptR x - midpt e'' + YMFlow.Lib.Misc.dv (YMFlow.Lib.Laplace.eO e''.2) e) *
        YMFlow.Lib.Taylor.tcM j (fun t => YMFlow.Lib.Critical.EP X (flx (ptR x - midpt e'') (YMFlow.Lib.Misc.dv (YMFlow.Lib.Laplace.eO e''.2) e))
          (YMFlow.Lib.Critical.m1 e.2 (ptR x - midpt e'' + YMFlow.Lib.Misc.dv (YMFlow.Lib.Laplace.eO e''.2) e)) (YMFlow.Lib.Critical.m2 e.2 (ptR x - midpt e'' + YMFlow.Lib.Misc.dv (YMFlow.Lib.Laplace.eO e''.2) e)) t *
          (KH W X (YMFlow.Lib.Laplace.eO e''.2) e t).transpose) α β := by
  rw [MK_frame W hX hψ hj]
  simp only [prod_eq W hX]
  rw [← (YMFlow.Lib.Laplace.shEquiv e''.1).tsum_eq]
  refine tsum_congr fun e => ?_
  obtain ⟨y, i⟩ := e''
  have he : ((y, i) : Link ℤ) = YMFlow.Lib.Misc.tl y (YMFlow.Lib.Laplace.eO i) := by simp [YMFlow.Lib.Misc.tl, YMFlow.Lib.Laplace.eO]
  have hd : midpt (y, i) - midpt (YMFlow.Lib.Misc.tl y e) = YMFlow.Lib.Misc.dv (YMFlow.Lib.Laplace.eO i) e := by
    rw [he]
    exact dv_shift y (YMFlow.Lib.Laplace.eO i) e
  have hu : ptR x - midpt (YMFlow.Lib.Misc.tl y e) = ptR x - midpt (y, i) + YMFlow.Lib.Misc.dv (YMFlow.Lib.Laplace.eO i) e := by
    rw [← hd]; abel
  have hK : ∀ t, KH W X (y, i) (YMFlow.Lib.Misc.tl y e) t = KH W X (YMFlow.Lib.Laplace.eO i) e t := fun t => by
    rw [he]
    exact KH_shift W hX y (YMFlow.Lib.Laplace.eO i) e t
  have h1 : (YMFlow.Lib.Laplace.shEquiv y) e = YMFlow.Lib.Misc.tl y e := rfl
  have h2 : (YMFlow.Lib.Misc.tl y e).2 = e.2 := rfl
  simp only [h1, h2, hu, hd, hK]

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open YMFlow YMFlow.M3 YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `K_q(f,e) = [t^q]KH(f,e)`. -/
def Kq (W : LocalTerms N c Cj) (X : Lie N) (q : ℕ) (f e : Link ℤ) : LieEnd N := YMFlow.Lib.Taylor.tcM q (fun t => KH W X f e t)

theorem Kq_eq (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) {q : ℕ} (hq : q ≤ 2) (f e : Link ℤ) :
    Kq W X q f e = YMFlow.Lib.Series.cfM W X q f e -
      ∑ x ∈ ({f.1, f.tgt} : Finset (Pt ℤ)), (YMFlow.Lib.Taylor.sg f x * YMFlow.Lib.Taylor.sg e x) • (((YMFlow.Lib.Taylor.bx f e x) ^ q / q.factorial : ℝ) • adMat X ^ q) := by
  have hs : ∀ x ∈ ({f.1, f.tgt} : Finset (Pt ℤ)), YMFlow.Lib.Taylor.SmoothM fun t => (YMFlow.Lib.Taylor.sg f x * YMFlow.Lib.Taylor.sg e x) • YMFlow.Lib.SUChart.Ex X (YMFlow.Lib.Taylor.bx f e x * t) :=
    fun x _ => YMFlow.Lib.Taylor.SmoothM.smul contDiff_const (YMFlow.Lib.Taylor.smoothM_Ex X _)
  unfold Kq KH
  rw [YMFlow.Lib.Taylor.tcM_sub' (YMFlow.Lib.Critical.smoothM_Phi W hX f e) (YMFlow.Lib.Taylor.SmoothM.sum _ hs) hq, YMFlow.Lib.Taylor.tcM_sum _ hs hq]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [YMFlow.Lib.Taylor.tcM_smul_const _ (YMFlow.Lib.Taylor.smoothM_Ex X _) hq, YMFlow.Lib.Taylor.tcM_Ex]

/-- **The bound of `K_q`.** -/
theorem abs_Kq_le (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) {q : ℕ} (hq : q ≤ 2) (f e : Link ℤ)
    (β γ : LieIdx N) : |Kq W X q f e β γ| ≤ 2 * YMFlow.Lib.Taylor.dom W f e := by
  rw [Kq_eq W hX hq, Matrix.sub_apply]
  have h1 : |YMFlow.Lib.Series.cfM W X q f e β γ| ≤ YMFlow.Lib.Taylor.dom W f e := YMFlow.Lib.Taylor.abs_tcM_Phi_le W hX f e hq β γ
  have hm := YMFlow.Lib.Taylor.mx_nonneg (1 : LieEnd N)
  have hK := YMFlow.Lib.Taylor.KA_nonneg (N := N)
  have h2 : |(∑ x ∈ ({f.1, f.tgt} : Finset (Pt ℤ)), (YMFlow.Lib.Taylor.sg f x * YMFlow.Lib.Taylor.sg e x) •
      (((YMFlow.Lib.Taylor.bx f e x) ^ q / q.factorial : ℝ) • adMat X ^ q)) β γ| ≤ YMFlow.Lib.Taylor.dom W f e := by
    refine (YMFlow.Lib.Taylor.abs_le_mx _ β γ).trans ((YMFlow.Lib.Taylor.mx_sum_le _ _).trans ?_)
    have h3 : ∑ x ∈ ({f.1, f.tgt} : Finset (Pt ℤ)), YMFlow.Lib.Taylor.mx ((YMFlow.Lib.Taylor.sg f x * YMFlow.Lib.Taylor.sg e x) •
        (((YMFlow.Lib.Taylor.bx f e x) ^ q / q.factorial : ℝ) • adMat X ^ q)) ≤
        ∑ x ∈ ({f.1, f.tgt} : Finset (Pt ℤ)), |YMFlow.Lib.Taylor.sg f x * YMFlow.Lib.Taylor.sg e x| *
          (YMFlow.Lib.Taylor.mx (1 : LieEnd N) * (1 + |YMFlow.Lib.Taylor.bx f e x| * YMFlow.Lib.Taylor.KA N) ^ 2) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [YMFlow.Lib.Taylor.mx_smul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [← YMFlow.Lib.Taylor.tcM_Ex]
      exact (YMFlow.Lib.Taylor.mx_tcM_Ex_le hX _ _).trans (mul_le_mul_of_nonneg_left
        (YMFlow.Lib.Taylor.pow_le_one_add_sq (mul_nonneg (abs_nonneg _) hK) hq) hm)
    refine h3.trans ?_
    unfold YMFlow.Lib.Taylor.dom
    have : 0 ≤ 3 * (YMFlow.Lib.Taylor.nC N * (YMFlow.Lib.Taylor.nC N * YMFlow.Lib.Taylor.hb W f e)) * (YMFlow.Lib.Taylor.mx (1 : LieEnd N) * (1 + |YMFlow.Lib.Taylor.aE f e| * YMFlow.Lib.Taylor.KA N) ^ 2) :=
      mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg YMFlow.Lib.Taylor.nC_nonneg (mul_nonneg YMFlow.Lib.Taylor.nC_nonneg (YMFlow.Lib.Taylor.hb_nonneg W f e))))
        (mul_nonneg hm (sq_nonneg _))
    linarith
  calc |YMFlow.Lib.Series.cfM W X q f e β γ - _| ≤ |YMFlow.Lib.Series.cfM W X q f e β γ| + |_| := abs_sub _ _
    _ ≤ YMFlow.Lib.Taylor.dom W f e + YMFlow.Lib.Taylor.dom W f e := add_le_add h1 h2
    _ = 2 * YMFlow.Lib.Taylor.dom W f e := by ring

theorem tcM_term (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (φ p q : ℝ) {j : ℕ} (hj : j ≤ 2)
    (f e : Link ℤ) :
    YMFlow.Lib.Taylor.tcM j (fun t => YMFlow.Lib.Critical.EP X φ p q t * (KH W X f e t).transpose) =
      ∑ l ∈ Finset.range (j + 1), YMFlow.Lib.Critical.ec φ p q l • adMat X ^ l * (Kq W X (j - l) f e).transpose := by
  rw [YMFlow.Lib.Taylor.tcM_mul (YMFlow.Lib.Critical.smoothM_EP X φ p q) (smoothM_KH W hX f e).transpose hj]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl2 : l ≤ 2 := by have := Finset.mem_range.1 hl; omega
  rw [YMFlow.Lib.Critical.tcM_EP' X φ p q hl2, YMFlow.Lib.Taylor.tcM_transpose]
  rfl

theorem tcM_term_zero (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (φ p q : ℝ) (f e : Link ℤ) :
    YMFlow.Lib.Taylor.tcM 0 (fun t => YMFlow.Lib.Critical.EP X φ p q t * (KH W X f e t).transpose) = 0 := by
  rw [tcM_term W hX φ p q (by norm_num)]
  simp [YMFlow.Lib.Critical.ec]

theorem tcM_term_one (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (φ p q : ℝ) (f e : Link ℤ)
    (α β : LieIdx N) :
    YMFlow.Lib.Taylor.tcM 1 (fun t => YMFlow.Lib.Critical.EP X φ p q t * (KH W X f e t).transpose) α β =
      p * ∑ γ, adMat X α γ * Kq W X 0 f e β γ := by
  rw [tcM_term W hX φ p q (by norm_num)]
  simp [YMFlow.Lib.Critical.ec, Finset.sum_range_succ, Matrix.mul_apply, Finset.mul_sum]

theorem tcM_term_two (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (φ p q : ℝ) (f e : Link ℤ)
    (α β : LieIdx N) :
    YMFlow.Lib.Taylor.tcM 2 (fun t => YMFlow.Lib.Critical.EP X φ p q t * (KH W X f e t).transpose) α β =
      p * ∑ γ, adMat X α γ * Kq W X 1 f e β γ + (φ * p + q) * ∑ γ, (adMat X ^ 2) α γ * Kq W X 0 f e β γ := by
  rw [tcM_term W hX φ p q (by norm_num)]
  simp [YMFlow.Lib.Critical.ec, Finset.sum_range_succ, Matrix.mul_apply, Finset.mul_sum]

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped ContDiff
open YMFlow YMFlow.M3 YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem frame_neg {S S' : Type} (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (F : TKer N S S') (t : ℝ)
    (s : S) (s' : S') : (-F).frame X dS dS' t s s' = -(F.frame X dS dS' t s s') := by
  unfold TKer.frame TKer.eval
  simp [Finset.sum_neg_distrib]

theorem NchiKer_eq (W : LocalTerms N c Cj) (χ : ℝ → ℝ) (X : Lie N) (R : ℝ) :
    NchiKer W χ X R = -MK W X (chiR χ R) := rfl

theorem abs_m1_le (i : Dir) (u : Dir → ℝ) : |YMFlow.Lib.Critical.m1 i u| ≤ ‖u‖ := by
  have hp : |perpV u i| ≤ ‖u‖ := by
    have h0 : |u 0| ≤ ‖u‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm u 0
    have h1 : |u 1| ≤ ‖u‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm u 1
    fin_cases i <;> simp [perpV, OmegaM, Matrix.mulVec, dotProduct] <;> assumption
  have hc0 := YMFlow.Lib.Critical.cc0_pos
  have hc1 := YMFlow.Lib.Critical.cc0_le_one
  rw [YMFlow.Lib.Critical.m1, abs_div, abs_mul, abs_of_pos hc0, abs_two]
  nlinarith [norm_nonneg u, abs_nonneg (perpV u i)]

theorem abs_m2_le (i : Dir) (u : Dir → ℝ) : |YMFlow.Lib.Critical.m2 i u| ≤ (1 + ‖u‖) ^ 3 := by
  have hc0 := YMFlow.Lib.Critical.cc0_pos
  have hc1 := YMFlow.Lib.Critical.cc0_le_one
  have hu := norm_nonneg u
  have he := YMFlow.Lib.Poly.esq_le u
  have he0 : 0 ≤ esq u := Finset.sum_nonneg fun k _ => sq_nonneg (u k)
  have hi : |u i| ≤ ‖u‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm u i
  have h1 : |esq u / 48 - 1 / 192| ≤ ‖u‖ ^ 2 + 1 := by
    rw [abs_le]; constructor <;> nlinarith
  rw [YMFlow.Lib.Critical.m2, abs_neg, abs_mul, abs_mul, abs_of_pos hc0]
  calc YMFlow.Lib.Laplace.kap * (|esq u / 48 - 1 / 192| * |u i|) ≤ 1 * ((‖u‖ ^ 2 + 1) * ‖u‖) :=
        mul_le_mul hc1 (mul_le_mul h1 hi (abs_nonneg _) (by positivity)) (by positivity) zero_le_one
    _ ≤ (1 + ‖u‖) ^ 3 := by nlinarith [sq_nonneg ‖u‖]

theorem abs_flx_le (z d : Dir → ℝ) : |flx z d| ≤ ‖z + d‖ * ‖d‖ := by
  have e : flx z d = (1 / 2) * (d 0 * (z + d) 1 - (z + d) 0 * d 1) := by
    simp only [flx, Pi.add_apply]; ring
  have hu0 : |(z + d) 0| ≤ ‖z + d‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ 0
  have hu1 : |(z + d) 1| ≤ ‖z + d‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ 1
  have hd0 : |d 0| ≤ ‖d‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ 0
  have hd1 : |d 1| ≤ ‖d‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ 1
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h := abs_sub (d 0 * (z + d) 1) ((z + d) 0 * d 1)
  rw [abs_mul, abs_mul] at h
  have := mul_le_mul hd0 hu1 (abs_nonneg _) (norm_nonneg _)
  have := mul_le_mul hu0 hd1 (abs_nonneg _) (norm_nonneg _)
  nlinarith

theorem abs_sum_Kq_le (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) {q : ℕ} (hq : q ≤ 2) (M : LieEnd N)
    (α : LieIdx N) (hMα : ∀ γ, |M α γ| ≤ KB N) (f e : Link ℤ) (β : LieIdx N) :
    |∑ γ, M α γ * Kq W X q f e β γ| ≤
      (Finset.univ : Finset (LieIdx N)).card * (KB N * (2 * YMFlow.Lib.Taylor.dom W f e)) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ γ, |M α γ * Kq W X q f e β γ| ≤ ∑ _γ : LieIdx N, KB N * (2 * YMFlow.Lib.Taylor.dom W f e) :=
        Finset.sum_le_sum fun γ _ => by
          rw [abs_mul]
          exact mul_le_mul (hMα γ) (abs_Kq_le W hX hq f e β γ) (abs_nonneg _) KB_nonneg
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The term of `MK_coef`. -/
def Tm (W : LocalTerms N c Cj) (X : Lie N) (j : ℕ) (f e : Link ℤ) (z : Dir → ℝ) (α β : LieIdx N) : ℝ :=
  YMFlow.Lib.Taylor.tcM j (fun t => YMFlow.Lib.Critical.EP X (flx z (YMFlow.Lib.Misc.dv f e)) (YMFlow.Lib.Critical.m1 e.2 (z + YMFlow.Lib.Misc.dv f e)) (YMFlow.Lib.Critical.m2 e.2 (z + YMFlow.Lib.Misc.dv f e)) t *
    (KH W X f e t).transpose) α β

theorem abs_Tm_le (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) {j : ℕ} (hj : j ≤ 2) (f e : Link ℤ)
    (z : Dir → ℝ) (α β : LieIdx N) :
    |Tm W X j f e z α β| ≤ 3 * ((Finset.univ : Finset (LieIdx N)).card * (KB N * (2 * YMFlow.Lib.Taylor.dom W f e))) *
      ((1 + ‖z + YMFlow.Lib.Misc.dv f e‖) ^ 3 * (1 + ‖YMFlow.Lib.Misc.dv f e‖)) := by
  set T := ((Finset.univ : Finset (LieIdx N)).card : ℝ) * (KB N * (2 * YMFlow.Lib.Taylor.dom W f e))
  have hT : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg KB_nonneg
    (mul_nonneg (by norm_num) (YMFlow.Lib.Taylor.dom_nonneg W f e)))
  set a := ‖z + YMFlow.Lib.Misc.dv f e‖
  set b := ‖YMFlow.Lib.Misc.dv f e‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have h1 : 1 + a ≤ (1 + a) ^ 3 := by nlinarith [sq_nonneg a]
  have h2 : a ^ 2 ≤ (1 + a) ^ 3 := by nlinarith [sq_nonneg a]
  have hP : (1 + a) ^ 3 ≤ (1 + a) ^ 3 * (1 + b) := by nlinarith [pow_nonneg ha 3]
  have hP0 : 0 ≤ (1 + a) ^ 3 := by positivity
  have hA1 : ∀ γ, |adMat X α γ| ≤ KB N := fun γ => by
    simpa using abs_adMat_pow_le hX (j := 1) (by norm_num) α γ
  have hA2 : ∀ γ, |(adMat X ^ 2) α γ| ≤ KB N := fun γ => abs_adMat_pow_le hX (by norm_num) α γ
  have hm1 := abs_m1_le e.2 (z + YMFlow.Lib.Misc.dv f e)
  interval_cases j
  · simp only [Tm, tcM_term_zero W hX, Matrix.zero_apply, abs_zero]
    positivity
  · simp only [Tm, tcM_term_one W hX]
    rw [abs_mul]
    have hS := abs_sum_Kq_le W hX (q := 0) (by norm_num) (adMat X) α hA1 f e β
    calc |YMFlow.Lib.Critical.m1 e.2 (z + YMFlow.Lib.Misc.dv f e)| * |∑ γ, adMat X α γ * Kq W X 0 f e β γ| ≤ a * T :=
          mul_le_mul hm1 hS (abs_nonneg _) ha
      _ ≤ 3 * T * ((1 + a) ^ 3 * (1 + b)) := by nlinarith
  · simp only [Tm, tcM_term_two W hX]
    have hS1 := abs_sum_Kq_le W hX (q := 1) (by norm_num) (adMat X) α hA1 f e β
    have hS0 := abs_sum_Kq_le W hX (q := 0) (by norm_num) (adMat X ^ 2) α hA2 f e β
    have hφ := abs_flx_le z (YMFlow.Lib.Misc.dv f e)
    have hm2 := abs_m2_le e.2 (z + YMFlow.Lib.Misc.dv f e)
    have hc : |flx z (YMFlow.Lib.Misc.dv f e) * YMFlow.Lib.Critical.m1 e.2 (z + YMFlow.Lib.Misc.dv f e) + YMFlow.Lib.Critical.m2 e.2 (z + YMFlow.Lib.Misc.dv f e)| ≤ a ^ 2 * b + (1 + a) ^ 3 := by
      refine (abs_add_le _ _).trans (add_le_add ?_ hm2)
      rw [abs_mul]
      calc |flx z (YMFlow.Lib.Misc.dv f e)| * |YMFlow.Lib.Critical.m1 e.2 (z + YMFlow.Lib.Misc.dv f e)| ≤ (a * b) * a :=
            mul_le_mul hφ hm1 (abs_nonneg _) (by positivity)
        _ = a ^ 2 * b := by ring
    have hab : a ^ 2 * b ≤ (1 + a) ^ 3 * (1 + b) :=
      mul_le_mul h2 (by linarith) hb hP0
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc |YMFlow.Lib.Critical.m1 e.2 (z + YMFlow.Lib.Misc.dv f e)| * |∑ γ, adMat X α γ * Kq W X 1 f e β γ| +
          |flx z (YMFlow.Lib.Misc.dv f e) * YMFlow.Lib.Critical.m1 e.2 (z + YMFlow.Lib.Misc.dv f e) + YMFlow.Lib.Critical.m2 e.2 (z + YMFlow.Lib.Misc.dv f e)| *
            |∑ γ, (adMat X ^ 2) α γ * Kq W X 0 f e β γ| ≤ a * T + (a ^ 2 * b + (1 + a) ^ 3) * T :=
          add_le_add (mul_le_mul hm1 hS1 (abs_nonneg _) ha)
            (mul_le_mul hc hS0 (abs_nonneg _) (by positivity))
      _ ≤ 3 * T * ((1 + a) ^ 3 * (1 + b)) := by nlinarith

theorem one_add_norm_add_le (z d : Dir → ℝ) : 1 + ‖z + d‖ ≤ (1 + ‖z‖) * (1 + ‖d‖) := by
  have := norm_add_le z d
  nlinarith [norm_nonneg z, norm_nonneg d, mul_nonneg (norm_nonneg z) (norm_nonneg d)]

theorem summable_psi_Tm (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) {ψ : (Dir → ℝ) → ℝ}
    (hψ : ∀ y, |ψ y| ≤ 1) {j : ℕ} (hj : j ≤ 2) (f : Link ℤ) (z : Dir → ℝ) (α β : LieIdx N) :
    Summable fun e => ψ (z + YMFlow.Lib.Misc.dv f e) * Tm W X j f e z α β := by
  set K := 3 * ((Finset.univ : Finset (LieIdx N)).card * (KB N * 2)) * (1 + ‖z‖) ^ 3
  refine ((YMFlow.Lib.Taylor.summable_dom_weight W f 4).mul_left K).of_norm_bounded fun e => ?_
  have hz := one_add_norm_add_le z (YMFlow.Lib.Misc.dv f e)
  have hd : 0 ≤ YMFlow.Lib.Taylor.dom W f e := YMFlow.Lib.Taylor.dom_nonneg W f e
  have hK0 : 0 ≤ 3 * ((Finset.univ : Finset (LieIdx N)).card * (KB N * 2)) :=
    by have := KB_nonneg (N := N); positivity
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := abs_Tm_le W hX hj f e z α β
  have h3 : (1 + ‖z + YMFlow.Lib.Misc.dv f e‖) ^ 3 ≤ ((1 + ‖z‖) * (1 + ‖YMFlow.Lib.Misc.dv f e‖)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hz 3
  have hA : 0 ≤ 3 * (((Finset.univ : Finset (LieIdx N)).card : ℝ) * (KB N * (2 * YMFlow.Lib.Taylor.dom W f e))) := by
    have := KB_nonneg (N := N); positivity
  calc |ψ (z + YMFlow.Lib.Misc.dv f e)| * |Tm W X j f e z α β| ≤ 1 * (3 * ((Finset.univ : Finset (LieIdx N)).card *
        (KB N * (2 * YMFlow.Lib.Taylor.dom W f e))) * ((1 + ‖z + YMFlow.Lib.Misc.dv f e‖) ^ 3 * (1 + ‖YMFlow.Lib.Misc.dv f e‖))) :=
        mul_le_mul (hψ _) h1 (abs_nonneg _) zero_le_one
    _ ≤ 1 * (3 * ((Finset.univ : Finset (LieIdx N)).card * (KB N * (2 * YMFlow.Lib.Taylor.dom W f e))) *
        (((1 + ‖z‖) * (1 + ‖YMFlow.Lib.Misc.dv f e‖)) ^ 3 * (1 + ‖YMFlow.Lib.Misc.dv f e‖))) := by
        gcongr
    _ = K * (YMFlow.Lib.Taylor.dom W f e * (1 + ‖midpt f - midpt e‖) ^ 4) := by
        simp only [K, YMFlow.Lib.Misc.dv]; ring

/-- **The tails.** -/
theorem decay_core (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) {ψ : (Dir → ℝ) → ℝ}
    (hψ : ∀ y, |ψ y| ≤ 1) {j : ℕ} (hj : j ≤ 2) (f : Link ℤ) (z : Dir → ℝ) (k : ℕ) {R : ℝ} (hR : 0 < R)
    (hcond : ∀ e, ψ (z + YMFlow.Lib.Misc.dv f e) ≠ 0 →
      (1 + ‖z + YMFlow.Lib.Misc.dv f e‖) ^ 3 ≤ 64 * (1 + ‖YMFlow.Lib.Misc.dv f e‖) ^ 3 ∧ R ^ k ≤ 4 ^ k * (1 + ‖YMFlow.Lib.Misc.dv f e‖) ^ k)
    (α β : LieIdx N) :
    |∑' e, ψ (z + YMFlow.Lib.Misc.dv f e) * Tm W X j f e z α β| ≤
      384 * (Finset.univ : Finset (LieIdx N)).card * KB N * 4 ^ k *
        (∑' e, YMFlow.Lib.Taylor.dom W f e * (1 + ‖YMFlow.Lib.Misc.dv f e‖) ^ (k + 4)) * R ^ (-(k : ℝ)) := by
  set K := 384 * ((Finset.univ : Finset (LieIdx N)).card : ℝ) * KB N * 4 ^ k * (R ^ k)⁻¹
  have hK : 0 ≤ K := by have := KB_nonneg (N := N); positivity
  have hs : Summable fun e => K * (YMFlow.Lib.Taylor.dom W f e * (1 + ‖YMFlow.Lib.Misc.dv f e‖) ^ (k + 4)) :=
    ((YMFlow.Lib.Taylor.summable_dom_weight W f (k + 4)).mul_left K).congr fun e => by simp only [YMFlow.Lib.Misc.dv]
  have hb : ∀ e, ‖ψ (z + YMFlow.Lib.Misc.dv f e) * Tm W X j f e z α β‖ ≤ K * (YMFlow.Lib.Taylor.dom W f e * (1 + ‖YMFlow.Lib.Misc.dv f e‖) ^ (k + 4)) := by
    intro e
    have hd : 0 ≤ YMFlow.Lib.Taylor.dom W f e := YMFlow.Lib.Taylor.dom_nonneg W f e
    have hn : 0 ≤ 1 + ‖YMFlow.Lib.Misc.dv f e‖ := by positivity
    by_cases h0 : ψ (z + YMFlow.Lib.Misc.dv f e) = 0
    · rw [h0, zero_mul, norm_zero]; positivity
    obtain ⟨c1, c2⟩ := hcond e h0
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := abs_Tm_le W hX hj f e z α β
    have hRk : 0 < R ^ k := pow_pos hR k
    have h4 : 1 ≤ 4 ^ k * (1 + ‖YMFlow.Lib.Misc.dv f e‖) ^ k * (R ^ k)⁻¹ := by
      rw [le_mul_inv_iff₀ hRk, one_mul]; exact c2
    have hKB := KB_nonneg (N := N)
    calc |ψ (z + YMFlow.Lib.Misc.dv f e)| * |Tm W X j f e z α β| ≤ 1 * (3 * ((Finset.univ : Finset (LieIdx N)).card *
          (KB N * (2 * YMFlow.Lib.Taylor.dom W f e))) * ((1 + ‖z + YMFlow.Lib.Misc.dv f e‖) ^ 3 * (1 + ‖YMFlow.Lib.Misc.dv f e‖))) :=
          mul_le_mul (hψ _) h1 (abs_nonneg _) zero_le_one
      _ ≤ 1 * (3 * ((Finset.univ : Finset (LieIdx N)).card * (KB N * (2 * YMFlow.Lib.Taylor.dom W f e))) *
          ((64 * (1 + ‖YMFlow.Lib.Misc.dv f e‖) ^ 3) * (1 + ‖YMFlow.Lib.Misc.dv f e‖))) := by gcongr
      _ = 384 * (Finset.univ : Finset (LieIdx N)).card * KB N * (YMFlow.Lib.Taylor.dom W f e * (1 + ‖YMFlow.Lib.Misc.dv f e‖) ^ 4) * 1 := by
          ring
      _ ≤ 384 * (Finset.univ : Finset (LieIdx N)).card * KB N * (YMFlow.Lib.Taylor.dom W f e * (1 + ‖YMFlow.Lib.Misc.dv f e‖) ^ 4) *
          (4 ^ k * (1 + ‖YMFlow.Lib.Misc.dv f e‖) ^ k * (R ^ k)⁻¹) := by gcongr
      _ = K * (YMFlow.Lib.Taylor.dom W f e * (1 + ‖YMFlow.Lib.Misc.dv f e‖) ^ (k + 4)) := by simp only [K]; ring
  have h := tsum_of_norm_bounded hs.hasSum hb
  rw [Real.norm_eq_abs, tsum_mul_left] at h
  refine h.trans (le_of_eq ?_)
  rw [Real.rpow_neg hR.le, Real.rpow_natCast]
  simp only [K]
  ring

end YMFlow.Lib.Ward
