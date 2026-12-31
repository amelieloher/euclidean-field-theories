module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.M3.Statements.Common
public import YMFlow.Lib.Critical.Critical04
public import YMFlow.Lib.Laplace.Laplace03
public import YMFlow.Lib.Laplace.Laplace06
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Misc.Misc15
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.Taylor.Taylor04
public import YMFlow.Lib.Taylor.Taylor14
public import YMFlow.Lib.Taylor.Taylor17
public import YMFlow.Lib.Taylor.Taylor21
public import YMFlow.Lib.Taylor.Taylor22
public import YMFlow.Lib.Taylor.Taylor25
public import YMFlow.Lib.Taylor.Taylor31
public import YMFlow.Lib.Taylor.Taylor33
public import YMFlow.Lib.Taylor.Taylor34

/-!
# YMFlow.Lib.Critical.Critical08

Library subject `Critical`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.PolyGen.Md`
- `YMFlow.M3.Proofs.PolyGen.Gen`
- `YMFlow.M3.Proofs.PolyGen.Kc`
- `YMFlow.M3.Proofs.PolyGen.Pair`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Critical

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ}

theorem smoothM_Pf (X : Lie N) (p q : ℝ) : YMFlow.Lib.Taylor.SmoothM (Pf X p q) := by
  intro α β
  simp only [Pf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

theorem tcM_smul_pow (s : ℝ) (M : LieEnd N) (n j : ℕ) :
    YMFlow.Lib.Taylor.tcM j (fun t => (t ^ n * s) • M) = if j = n then s • M else 0 := by
  ext α β
  simp only [YMFlow.Lib.Taylor.tcM, Matrix.smul_apply, smul_eq_mul]
  rw [show (fun t : ℝ => t ^ n * s * M α β) = fun t => t ^ n * (s * M α β) from funext fun t => by ring,
    YMFlow.Lib.Taylor.taylorCoeff_pow_mul]
  split_ifs <;> simp

theorem MdotKer_tcM (X : Lie N) (n : Fin 3) (x : Pt ℤ) (e : Link ℤ) :
    MdotKer X n x e = YMFlow.Lib.Taylor.tcM n (fun t => Mt X t x e) := by
  ext α β
  simp only [MdotKer, YMFlow.Lib.Taylor.tcM, Mt, Upsilon_rh, Mdot_eq]

theorem tcM_neg {F : ℝ → LieEnd N} (hF : YMFlow.Lib.Taylor.SmoothM F) {j : ℕ} (hj : j ≤ 2) :
    YMFlow.Lib.Taylor.tcM j (fun t => -F t) = -YMFlow.Lib.Taylor.tcM j F := by
  ext α β
  simp only [YMFlow.Lib.Taylor.tcM, Matrix.neg_apply]
  exact YMFlow.Lib.Misc.tc_neg (hF.at hj α β)

theorem smoothM_Mt (X : Lie N) (x : Pt ℤ) (e : Link ℤ) : YMFlow.Lib.Taylor.SmoothM fun t => Mt X t x e :=
  (YMFlow.Lib.Taylor.smoothM_Ex X _).mul (smoothM_Pf X _ _)

theorem smoothM_EP (X : Lie N) (r p q : ℝ) : YMFlow.Lib.Taylor.SmoothM (EP X r p q) := (YMFlow.Lib.Taylor.smoothM_Ex X r).mul (smoothM_Pf X p q)

theorem theta_eq (e : Link ℤ) : YMFlow.Lib.Taylor.theta e = if e.2 = 1 then (e.1 0 : ℝ) / 2 else 0 := by
  unfold YMFlow.Lib.Taylor.theta YMFlow.Lib.Laplace.th1; split_ifs <;> simp

theorem gen_scalar (e e' : Link ℤ) (j : ℕ) :
    -(-ec (YMFlow.Lib.Misc.kU (midpt e') (midpt e) + (-YMFlow.Lib.Taylor.theta e + rr e.1 e')) (pp e.1 e') (qq e.1 e') j +
        ec (YMFlow.Lib.Misc.kU (midpt e') (midpt e) + (YMFlow.Lib.Taylor.theta e + rr e.tgt e')) (pp e.tgt e') (qq e.tgt e') j) -
      (-ec (YMFlow.Lib.Misc.kU (midpt e') (midpt e) + -(-YMFlow.Lib.Taylor.theta e' + rr e'.1 e)) (-pp e'.1 e) (qq e'.1 e) j +
        ec (YMFlow.Lib.Misc.kU (midpt e') (midpt e) + -(YMFlow.Lib.Taylor.theta e' + rr e'.tgt e)) (-pp e'.tgt e) (qq e'.tgt e) j) =
      ec 0 (YMFlow.Lib.Laplace.kap * OmegaM e.2 e'.2) (YMFlow.Lib.Laplace.kap * qGen e.2 e'.2 (midpt e - midpt e')) j := by
  obtain ⟨x, i⟩ := e
  obtain ⟨y, k⟩ := e'
  unfold ec
  split_ifs
  · fin_cases i <;> fin_cases k <;>
      simp [pp, m1, perpV_apply, midpt_apply, ptR, Link.tgt, unit, Pi.sub_apply, YMFlow.Lib.Misc.OmegaM_apply] <;> ring
  · fin_cases i <;> fin_cases k <;>
      simp [rr, pp, qq, YMFlow.Lib.Misc.kU, m1, m2, qGen, esq, Fin.sum_univ_four, perpV_apply, midpt_apply,
        theta_eq, ptR, Link.tgt, unit, Pi.single_apply, Pi.sub_apply, YMFlow.Lib.Misc.OmegaM_apply] <;> ring
  · ring

/-- `G(t) = -Σ_x𝒟(t)(e,x)ℳ̇(t)(x,e') - Σ_xℳ̇(t)(x,e)ᵀ𝒟(t)(e',x)ᵀ`. -/
def Gt (X : Lie N) (t : ℝ) (e e' : Link ℤ) : LieEnd N :=
  -(∑ x ∈ ({e.1, e.tgt} : Finset (Pt ℤ)), YMFlow.Lib.Taylor.Dm X t e x * Mt X t x e') -
    ∑ x ∈ ({e'.1, e'.tgt} : Finset (Pt ℤ)), (Mt X t x e).transpose * (YMFlow.Lib.Taylor.Dm X t e' x).transpose

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `𝒟𝒟ⁿ(e,e'') = [tⁿ](𝒟𝒟*(t)(e'',e))ᵀ`. -/
def DDk (X : Lie N) : TKer N (Link ℤ) (Link ℤ) := fun n e e'' => YMFlow.Lib.Taylor.tcM n (fun t => (YMFlow.Lib.Taylor.DDt X t e'' e).transpose)

theorem DDt_zero (X : Lie N) (t : ℝ) {e'' e : Link ℤ} (he : e ∉ YMFlow.Lib.Misc.sL e''.1 ∪ YMFlow.Lib.Misc.sL e''.tgt) : YMFlow.Lib.Taylor.DDt X t e'' e = 0 := by
  rw [Finset.mem_union, not_or] at he
  unfold YMFlow.Lib.Taylor.DDt
  refine Finset.sum_eq_zero fun z hz => ?_
  rw [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · rw [YMFlow.Lib.Taylor.Dm_eq_zero X t he.1, Matrix.transpose_zero, Matrix.mul_zero]
  · rw [YMFlow.Lib.Taylor.Dm_eq_zero X t he.2, Matrix.transpose_zero, Matrix.mul_zero]

theorem DDk_zero (X : Lie N) (n : Fin 3) {e'' e : Link ℤ} (he : e ∉ YMFlow.Lib.Misc.sL e''.1 ∪ YMFlow.Lib.Misc.sL e''.tgt) :
    DDk X n e e'' = 0 := by
  show YMFlow.Lib.Taylor.tcM n (fun t => (YMFlow.Lib.Taylor.DDt X t e'' e).transpose) = 0
  rw [show (fun t => (YMFlow.Lib.Taylor.DDt X t e'' e).transpose) = fun _ => 0 from
    funext fun t => by rw [DDt_zero X t he, Matrix.transpose_zero], YMFlow.Lib.Taylor.tcM_zero_fun]

theorem mulSummable_MD (X : Lie N) : (MdotKer X).MulSummable (DDk X) := by
  intro a b x e'' α β
  refine summable_of_ne_finset_zero (s := YMFlow.Lib.Misc.sL e''.1 ∪ YMFlow.Lib.Misc.sL e''.tgt) fun e he => ?_
  rw [DDk_zero X b he, Matrix.mul_zero, Matrix.zero_apply]

theorem Ptt_eq (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (e'' e : Link ℤ) :
    YMFlow.Lib.Taylor.Ptt W X t e'' e = YMFlow.Lib.SUChart.Ex X (-YMFlow.Lib.Misc.kU (midpt e) (midpt e'') * t) * YMFlow.Lib.Taylor.Phi W X t e'' e := by
  unfold YMFlow.Lib.Taylor.Phi
  rw [Upsilon_rh, ← Matrix.mul_assoc, ← YMFlow.Lib.SUChart.Ex_add,
    show -YMFlow.Lib.Misc.kU (midpt e) (midpt e'') * t + YMFlow.Lib.Misc.kU (midpt e) (midpt e'') * t = 0 by ring, YMFlow.Lib.SUChart.Ex_zero, Matrix.one_mul]

/-- `𝒫𝒫ⁿ(e,e'') = [tⁿ](Φ(t)(e'',e)ᵀ Υ(m_e,m''))`. -/
def PPk (W : LocalTerms N c Cj) (X : Lie N) : TKer N (Link ℤ) (Link ℤ) := fun n e e'' =>
  YMFlow.Lib.Taylor.tcM n (fun t => (YMFlow.Lib.Taylor.Phi W X t e'' e).transpose * YMFlow.Lib.SUChart.Ex X (YMFlow.Lib.Misc.kU (midpt e) (midpt e'') * t))

theorem mx_transpose (M : LieEnd N) : YMFlow.Lib.Taylor.mx M.transpose = YMFlow.Lib.Taylor.mx M := by
  unfold YMFlow.Lib.Taylor.mx
  simp only [Matrix.transpose_apply]
  exact Finset.sum_comm

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ}

theorem mx_pow_le_KM (X : Lie N) (n : Fin 3) :
    YMFlow.Lib.Taylor.mx (adMat X ^ (n : ℕ)) ≤ YMFlow.Lib.Taylor.mx (1 : LieEnd N) + YMFlow.Lib.Taylor.mx (adMat X) + YMFlow.Lib.Taylor.mx (adMat X ^ 2) := by
  have h0 := YMFlow.Lib.Taylor.mx_nonneg (1 : LieEnd N)
  have h1 := YMFlow.Lib.Taylor.mx_nonneg (adMat X)
  have h2 := YMFlow.Lib.Taylor.mx_nonneg (adMat X ^ 2)
  fin_cases n <;> simp <;> linarith

theorem smoothM_Gt (X : Lie N) (e e' : Link ℤ) : YMFlow.Lib.Taylor.SmoothM fun t => Gt X t e e' :=
  YMFlow.Lib.Taylor.SmoothM.sub' (YMFlow.Lib.Taylor.SmoothM.sum _ fun x _ => (YMFlow.Lib.Taylor.smoothM_Dm X e x).mul (smoothM_Mt X x e')).neg
    (YMFlow.Lib.Taylor.SmoothM.sum _ fun x _ => (smoothM_Mt X x e).transpose.mul (YMFlow.Lib.Taylor.smoothM_Dm X e' x).transpose)

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem Kt_symm (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (e e' : Link ℤ) :
    YMFlow.Lib.Taylor.Kt W X t e' e = (YMFlow.Lib.Taylor.Kt W X t e e').transpose := by
  unfold YMFlow.Lib.Taylor.Kt
  rw [YMFlow.Lib.Taylor.HH_symm W X e e' t, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

theorem Kt_eq (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (e e'' : Link ℤ) :
    YMFlow.Lib.Taylor.Kt W X t e e'' = (YMFlow.Lib.Taylor.Phi W X t e'' e).transpose * YMFlow.Lib.SUChart.Ex X (YMFlow.Lib.Misc.kU (midpt e) (midpt e'') * t) -
      (YMFlow.Lib.Taylor.DDt X t e'' e).transpose := by
  rw [Kt_symm W X t e'' e]
  have h : YMFlow.Lib.Taylor.Kt W X t e'' e = YMFlow.Lib.Taylor.Ptt W X t e'' e - YMFlow.Lib.Taylor.DDt X t e'' e := by unfold YMFlow.Lib.Taylor.Ptt; abel
  rw [h, Ptt_eq, Matrix.transpose_sub, Matrix.transpose_mul, YMFlow.Lib.SUChart.Ex_transpose, neg_mul, neg_neg]

theorem smoothM_Phi (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (e e' : Link ℤ) :
    YMFlow.Lib.Taylor.SmoothM fun t => YMFlow.Lib.Taylor.Phi W X t e e' := by
  have hU : YMFlow.Lib.Taylor.SmoothM fun t => Upsilon X t (midpt e') (midpt e) := by
    simp only [YMFlow.Lib.SUChart.Upsilon_eq_Ex]
    exact YMFlow.Lib.Taylor.smoothM_Ex X _
  exact hU.mul (YMFlow.Lib.Taylor.smoothM_Ptt W hX e e')

theorem smoothM_PPt (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (e e'' : Link ℤ) :
    YMFlow.Lib.Taylor.SmoothM fun t => (YMFlow.Lib.Taylor.Phi W X t e'' e).transpose * YMFlow.Lib.SUChart.Ex X (YMFlow.Lib.Misc.kU (midpt e) (midpt e'') * t) :=
  (smoothM_Phi W hX e'' e).transpose.mul (YMFlow.Lib.Taylor.smoothM_Ex X _)

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ}

theorem tcM_Pf (X : Lie N) (p q : ℝ) {j : ℕ} (hj : j ≤ 2) : YMFlow.Lib.Taylor.tcM j (Pf X p q) = ec 0 p q j • adMat X ^ j := by
  have h1 : YMFlow.Lib.Taylor.SmoothM fun t : ℝ => (t ^ 1 * p) • adMat X := fun α β => by
    simp only [Matrix.smul_apply, smul_eq_mul]; fun_prop
  have h2 : YMFlow.Lib.Taylor.SmoothM fun t : ℝ => (t ^ 2 * q) • adMat X ^ 2 := fun α β => by
    simp only [Matrix.smul_apply, smul_eq_mul]; fun_prop
  have e : Pf X p q = fun t => (t ^ 1 * p) • adMat X + (t ^ 2 * q) • adMat X ^ 2 := by
    funext t; simp [Pf]
  rw [e, YMFlow.Lib.Taylor.tcM_add h1 h2 hj, tcM_smul_pow, tcM_smul_pow]
  interval_cases j <;> simp [ec]

theorem tcM_EP (X : Lie N) (r p q : ℝ) {j : ℕ} (hj : j ≤ 2) :
    YMFlow.Lib.Taylor.tcM j (fun t => YMFlow.Lib.SUChart.Ex X (r * t) * Pf X p q t) = ec r p q j • adMat X ^ j := by
  rw [YMFlow.Lib.Taylor.tcM_mul (YMFlow.Lib.Taylor.smoothM_Ex X r) (smoothM_Pf X p q) hj]
  interval_cases j
  · simp [tcM_Pf, ec]
  · simp [Finset.sum_range_succ, tcM_Pf, YMFlow.Lib.Taylor.tcM_Ex, ec]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, tcM_Pf X p q (le_refl 2),
      tcM_Pf X p q (show 1 ≤ 2 by norm_num), tcM_Pf X p q (show 0 ≤ 2 by norm_num), YMFlow.Lib.Taylor.tcM_Ex, ec]
    simp only [Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one, one_smul, one_mul, smul_mul_smul_comm,
      zero_mul, zero_add, if_true, if_false, OfNat.ofNat_ne_one, ← pow_two]
    norm_num
    rw [add_smul, add_comm]

/-- **The coefficients of `ℳ̇`**. -/
theorem MdotKer_eq (X : Lie N) (n : Fin 3) (x : Pt ℤ) (e : Link ℤ) :
    MdotKer X n x e = ec (YMFlow.Lib.Misc.kU (ptR x) (midpt e)) (m1 e.2 (ptR x - midpt e)) (m2 e.2 (ptR x - midpt e)) n •
      adMat X ^ (n : ℕ) := by
  rw [MdotKer_tcM]
  exact tcM_EP X _ _ _ (by omega)

theorem eval_Mdot (X : Lie N) (t : ℝ) (x : Pt ℤ) (e : Link ℤ) :
    (MdotKer X).eval t x e = Pf X (m1 e.2 (ptR x - midpt e))
      (YMFlow.Lib.Misc.kU (ptR x) (midpt e) * m1 e.2 (ptR x - midpt e) + m2 e.2 (ptR x - midpt e)) t := by
  simp only [TKer.eval, Fin.sum_univ_three, MdotKer_eq, ec, Pf]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  module

theorem Mdot_commMagnetic (X : Lie N) : (MdotKer X).CommMagnetic X ptSites linkSites := by
  intro u _ n x e α β
  show YMFlow.Lib.Taylor.tcM n (fun t => magPhase X t ((u 0 : ℝ) * ptR x 1) * (MdotKer X).eval t (x + u) (e.1 + u, e.2) *
    magPhase X t (-((u 0 : ℝ) * midpt e 1))) α β = MdotKer X n x e α β
  have hy : ptR (x + u) - midpt (e.1 + u, e.2) = ptR x - midpt e := by
    rw [YMFlow.Lib.Misc.ptR_add, YMFlow.Lib.Misc.midpt_shift]; abel
  have hf : (fun t => magPhase X t ((u 0 : ℝ) * ptR x 1) * (MdotKer X).eval t (x + u) (e.1 + u, e.2) *
      magPhase X t (-((u 0 : ℝ) * midpt e 1))) = fun t => YMFlow.Lib.SUChart.Ex X (((u 0 : ℝ) * ptR x 1 -
        (u 0 : ℝ) * midpt e 1) * t) * Pf X (m1 e.2 (ptR x - midpt e))
          (YMFlow.Lib.Misc.kU (ptR (x + u)) (midpt (e.1 + u, e.2)) * m1 e.2 (ptR x - midpt e) + m2 e.2 (ptR x - midpt e)) t := by
    funext t
    have he : (u 0 : ℝ) * ptR x 1 * t + -((u 0 : ℝ) * midpt e 1) * t =
        ((u 0 : ℝ) * ptR x 1 - (u 0 : ℝ) * midpt e 1) * t := by ring
    rw [eval_Mdot, magPhase_eq, magPhase_eq, hy, mul_assoc, ← (commute_Ex_Pf X _ _ _ _).eq, ← mul_assoc,
      ← YMFlow.Lib.SUChart.Ex_add, he]
  have hec : ∀ j : ℕ, ec ((u 0 : ℝ) * ptR x 1 - (u 0 : ℝ) * midpt e 1) (m1 e.2 (ptR x - midpt e))
      (YMFlow.Lib.Misc.kU (ptR (x + u)) (midpt (e.1 + u, e.2)) * m1 e.2 (ptR x - midpt e) + m2 e.2 (ptR x - midpt e)) j =
      ec (YMFlow.Lib.Misc.kU (ptR x) (midpt e)) (m1 e.2 (ptR x - midpt e)) (m2 e.2 (ptR x - midpt e)) j := by
    intro j
    have hr : YMFlow.Lib.Misc.kU (ptR (x + u)) (midpt (e.1 + u, e.2)) =
        YMFlow.Lib.Misc.kU (ptR x) (midpt e) - ((u 0 : ℝ) * ptR x 1 - (u 0 : ℝ) * midpt e 1) := by
      rw [YMFlow.Lib.Misc.ptR_add, YMFlow.Lib.Misc.midpt_shift]
      simp only [YMFlow.Lib.Misc.kU, Pi.add_apply]
      simp only [ptR]
      ring
    unfold ec
    rw [hr]
    split_ifs
    · rfl
    · ring
    · rfl
  rw [hf, tcM_EP X _ _ _ (by omega), MdotKer_eq, hec]

theorem Mdot_commColour (X : Lie N) : (MdotKer X).CommColourX X := by
  intro n s s'
  rw [MdotKer_eq]
  exact ((Commute.self_pow (adMat X) (n : ℕ)).smul_right _).eq

theorem Mdot_polyGrowth (X : Lie N) : (MdotKer X).PolyGrowth ptSites linkSites := by
  set KM := YMFlow.Lib.Taylor.mx (1 : LieEnd N) + YMFlow.Lib.Taylor.mx (adMat X) + YMFlow.Lib.Taylor.mx (adMat X ^ 2)
  have hKM : 0 ≤ KM := by
    have := YMFlow.Lib.Taylor.mx_nonneg (1 : LieEnd N); have := YMFlow.Lib.Taylor.mx_nonneg (adMat X); have := YMFlow.Lib.Taylor.mx_nonneg (adMat X ^ 2)
    positivity
  refine ⟨3 * KM + 3, fun n s s' α β => ?_⟩
  show |MdotKer X n s s' α β| ≤ (3 * KM + 3) * (1 + enorm4 (ptR s) + enorm4 (midpt s')) ^ (3 * KM + 3)
  set B := 1 + enorm4 (ptR s) + enorm4 (midpt s')
  have hB1 : 1 ≤ B := by
    have := Real.sqrt_nonneg (esq (ptR s)); have := Real.sqrt_nonneg (esq (midpt s'))
    simp only [B, enorm4]; linarith
  have hpow : B ^ (3 : ℕ) ≤ B ^ (3 * KM + 3) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hB1 (by push_cast; linarith)
  rw [MdotKer_eq, Matrix.smul_apply, smul_eq_mul, abs_mul]
  have h1 := abs_ecM_le (ptR s) (midpt s') s'.2 n
  have h2 := (YMFlow.Lib.Taylor.abs_le_mx (adMat X ^ (n : ℕ)) α β).trans (mx_pow_le_KM X n)
  calc |ec (YMFlow.Lib.Misc.kU (ptR s) (midpt s')) (m1 s'.2 (ptR s - midpt s')) (m2 s'.2 (ptR s - midpt s')) n| *
        |(adMat X ^ (n : ℕ)) α β| ≤ 3 * B ^ 3 * KM := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ ≤ (3 * KM + 3) * B ^ (3 * KM + 3) := by
      have hB3 : 0 ≤ B ^ 3 := by positivity
      nlinarith

theorem tcM_EP' (X : Lie N) (r p q : ℝ) {j : ℕ} (hj : j ≤ 2) : YMFlow.Lib.Taylor.tcM j (EP X r p q) = ec r p q j • adMat X ^ j :=
  tcM_EP X r p q hj

theorem tcM_comb (X : Lie N) (r₁ p₁ q₁ r₂ p₂ q₂ r₃ p₃ q₃ r₄ p₄ q₄ : ℝ) {j : ℕ} (hj : j ≤ 2) :
    YMFlow.Lib.Taylor.tcM j (fun t => -(-EP X r₁ p₁ q₁ t + EP X r₂ p₂ q₂ t) - (-EP X r₃ p₃ q₃ t + EP X r₄ p₄ q₄ t)) =
      (-(-ec r₁ p₁ q₁ j + ec r₂ p₂ q₂ j) - (-ec r₃ p₃ q₃ j + ec r₄ p₄ q₄ j)) • adMat X ^ j := by
  have h1 := smoothM_EP X r₁ p₁ q₁
  have h2 := smoothM_EP X r₂ p₂ q₂
  have h3 := smoothM_EP X r₃ p₃ q₃
  have h4 := smoothM_EP X r₄ p₄ q₄
  have hA : YMFlow.Lib.Taylor.SmoothM fun t => -EP X r₁ p₁ q₁ t + EP X r₂ p₂ q₂ t := h1.neg.add h2
  have hB : YMFlow.Lib.Taylor.SmoothM fun t => -EP X r₃ p₃ q₃ t + EP X r₄ p₄ q₄ t := h3.neg.add h4
  rw [show (fun t => -(-EP X r₁ p₁ q₁ t + EP X r₂ p₂ q₂ t) - (-EP X r₃ p₃ q₃ t + EP X r₄ p₄ q₄ t)) =
      fun t => -(-EP X r₁ p₁ q₁ t + EP X r₂ p₂ q₂ t) + -(-EP X r₃ p₃ q₃ t + EP X r₄ p₄ q₄ t) from
      funext fun t => sub_eq_add_neg _ _,
    YMFlow.Lib.Taylor.tcM_add hA.neg hB.neg hj, tcM_neg hA hj, tcM_neg hB hj, YMFlow.Lib.Taylor.tcM_add h1.neg h2 hj, YMFlow.Lib.Taylor.tcM_add h3.neg h4 hj,
    tcM_neg h1 hj, tcM_neg h3 hj, tcM_EP' X _ _ _ hj, tcM_EP' X _ _ _ hj, tcM_EP' X _ _ _ hj,
    tcM_EP' X _ _ _ hj]
  module

theorem tcM_negsub {F G : ℝ → LieEnd N} (hF : YMFlow.Lib.Taylor.SmoothM F) (hG : YMFlow.Lib.Taylor.SmoothM G) {j : ℕ} (hj : j ≤ 2) :
    YMFlow.Lib.Taylor.tcM j (fun t => -F t - G t) = -YMFlow.Lib.Taylor.tcM j F - YMFlow.Lib.Taylor.tcM j G := by
  rw [show (fun t => -F t - G t) = fun t => -F t + -G t from funext fun t => sub_eq_add_neg _ _,
    YMFlow.Lib.Taylor.tcM_add hF.neg hG.neg hj, tcM_neg hF hj, tcM_neg hG hj, sub_eq_add_neg]

theorem DM_coef (X : Lie N) (n : Fin 3) (e e' : Link ℤ) :
    (-((Dker0 X).mul (MdotKer X)) - (MdotKer X).adj.mul (Dker0 X).adj) n e e' = YMFlow.Lib.Taylor.tcM n (fun t => Gt X t e e') := by
  have h1 := YMFlow.Lib.Taylor.mul_eq_tcM (Dker0 X) (MdotKer X) e e' (fun t x => YMFlow.Lib.Taylor.Dm X t e x) (fun t x => Mt X t x e')
    {e.1, e.tgt} (fun n x => YMFlow.Lib.Taylor.Dker0_eq X n e x) (fun n x => MdotKer_tcM X n x e') (fun x => YMFlow.Lib.Taylor.smoothM_Dm X e x)
    (fun x => smoothM_Mt X x e') (fun x hx => Or.inl fun t => YMFlow.Lib.Taylor.Dm_eq_zero' X t hx) n
  have h2 := YMFlow.Lib.Taylor.mul_eq_tcM (MdotKer X).adj (Dker0 X).adj e e' (fun t x => (Mt X t x e).transpose)
    (fun t x => (YMFlow.Lib.Taylor.Dm X t e' x).transpose) {e'.1, e'.tgt}
    (fun n x => by show (MdotKer X n x e).transpose = _; rw [MdotKer_tcM, YMFlow.Lib.Taylor.tcM_transpose])
    (fun n x => by show (Dker0 X n e' x).transpose = _; rw [YMFlow.Lib.Taylor.Dker0_eq, YMFlow.Lib.Taylor.tcM_transpose])
    (fun x => (smoothM_Mt X x e).transpose) (fun x => (YMFlow.Lib.Taylor.smoothM_Dm X e' x).transpose)
    (fun x hx => Or.inr fun t => by rw [YMFlow.Lib.Taylor.Dm_eq_zero' X t hx, Matrix.transpose_zero]) n
  show -((Dker0 X).mul (MdotKer X) n e e') - (MdotKer X).adj.mul (Dker0 X).adj n e e' = _
  rw [h1, h2]
  unfold Gt
  exact (tcM_negsub (YMFlow.Lib.Taylor.SmoothM.sum _ fun x _ => (YMFlow.Lib.Taylor.smoothM_Dm X e x).mul (smoothM_Mt X x e'))
    (YMFlow.Lib.Taylor.SmoothM.sum _ fun x _ => (smoothM_Mt X x e).transpose.mul (YMFlow.Lib.Taylor.smoothM_Dm X e' x).transpose) (by omega)).symm

end YMFlow.Lib.Critical
