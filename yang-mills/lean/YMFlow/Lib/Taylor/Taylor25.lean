module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.PSeries
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M3.Statements.Common
public import YMFlow.Lib.Laplace.Laplace06
public import YMFlow.Lib.LatticeSym.LatticeSym04
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Misc.Misc15
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Taylor.Taylor08
public import YMFlow.Lib.Taylor.Taylor11
public import YMFlow.Lib.Taylor.Taylor14
public import YMFlow.Lib.Taylor.Taylor17
public import YMFlow.Lib.Taylor.Taylor19
public import YMFlow.Lib.Taylor.Taylor21
public import YMFlow.Lib.Taylor.Taylor22
public import YMFlow.Lib.Torus.Torus01
public import YMFlow.Lib.Torus.Torus02

/-!
# YMFlow.Lib.Taylor.Taylor25

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Spin.Bnd`
- `YMFlow.M3.Proofs.Ward.Inv3`
- `YMFlow.M3.Proofs.Ward.TS3`
- `YMFlow.M3.Proofs.Ward.WW`
- `YMFlow.M3.Proofs.Spin.Frame`
- `YMFlow.M3.Proofs.Ward.Tay`
- `YMFlow.M3.Proofs.PolyGen.Gen`
- `YMFlow.M3.Proofs.Ward.PhiT`
- `YMFlow.M3.Proofs.Ward.VB`
- `YMFlow.M3.Proofs.Ward.Maj`
- `YMFlow.M3.Proofs.Ward.DcG`
- `YMFlow.M3.Proofs.Spin.Local`
- `YMFlow.M3.Proofs.Ward.Term`
- `YMFlow.M3.Proofs.Spin.Inv`
- `YMFlow.M3.Proofs.Ward.TS1`
- `YMFlow.M3.Proofs.Spin.Hess`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem mx_adMat_le {X : Lie N} (hX : ‖X‖ ≤ 1) : mx (adMat X) ≤ KA N := by
  unfold mx KA
  refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => ?_
  have h := (LinearMap.toContinuousLinearMap (adL (N := N) α β)).le_opNorm X
  calc |adMat X α β| = ‖LinearMap.toContinuousLinearMap (adL (N := N) α β) X‖ := rfl
    _ ≤ _ := h
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) hX

theorem abs_div_factorial_le (x : ℝ) (k : ℕ) : |x / k.factorial| ≤ |x| := by
  rw [abs_div, Nat.abs_cast]
  exact div_le_self (abs_nonneg _) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero k))

theorem mx_tcM_Ex_le {X : Lie N} (hX : ‖X‖ ≤ 1) (a : ℝ) (k : ℕ) :
    mx (tcM k (fun t => YMFlow.Lib.SUChart.Ex X (a * t))) ≤ mx (1 : LieEnd N) * (|a| * KA N) ^ k := by
  rw [tcM_Ex, mx_smul]
  have h1 := mx_pow_le (adMat X) k
  have h2 : mx (adMat X) ^ k ≤ KA N ^ k := pow_le_pow_left₀ (mx_nonneg _) (mx_adMat_le hX) k
  have h3 := abs_div_factorial_le (a ^ k) k
  rw [abs_pow] at h3
  have h4 := mx_nonneg (1 : LieEnd N)
  calc |a ^ k / k.factorial| * mx (adMat X ^ k) ≤ |a| ^ k * (mx (1 : LieEnd N) * KA N ^ k) :=
        mul_le_mul h3 (h1.trans (mul_le_mul_of_nonneg_left h2 h4)) (mx_nonneg _) (by positivity)
    _ = _ := by ring

theorem pow_le_one_add_sq {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : k ≤ 2) : x ^ k ≤ (1 + x) ^ 2 := by
  calc x ^ k ≤ (1 + x) ^ k := pow_le_pow_left₀ hx (by linarith) k
    _ ≤ (1 + x) ^ 2 := pow_le_pow_right₀ (by linarith) hk

/-- `[e' ∈ T_p] b_p(e)`. -/
def hbf (W : LocalTerms N c Cj) (e e' : Link ℤ) (p : Pt ℤ × Finset (Link ℤ)) : ℝ :=
  if e' ∈ YMFlow.Lib.Misc.supp p then bnd W e p else 0

/-- `h(e,e') = Σ_{p : e' ∈ T_p} b_p(e)`. -/
def hb (W : LocalTerms N c Cj) (e e' : Link ℤ) : ℝ := ∑' p, hbf W e e' p

theorem hbf_nonneg (W : LocalTerms N c Cj) (e e' : Link ℤ) (p : Pt ℤ × Finset (Link ℤ)) : 0 ≤ hbf W e e' p := by
  unfold hbf; split_ifs
  exacts [bnd_nonneg W e p, le_rfl]

theorem hbf_le (W : LocalTerms N c Cj) (e e' : Link ℤ) (p : Pt ℤ × Finset (Link ℤ)) : hbf W e e' p ≤ bnd W e p := by
  unfold hbf; split_ifs
  exacts [le_rfl, bnd_nonneg W e p]

theorem hb_nonneg (W : LocalTerms N c Cj) (e e' : Link ℤ) : 0 ≤ hb W e e' := tsum_nonneg (hbf_nonneg W e e')

/-- The number of `α`. -/
def nC (N : ℕ) : ℝ := (Fintype.card (LieIdx N) : ℝ)

theorem nC_nonneg : 0 ≤ nC N := Nat.cast_nonneg _

theorem tcM_smul_const (r : ℝ) {F : ℝ → LieEnd N} (hF : SmoothM F) {j : ℕ} (hj : j ≤ 2) :
    tcM j (fun t => r • F t) = r • tcM j F := by
  ext α β
  simp only [tcM, Matrix.smul_apply, smul_eq_mul]
  exact YMFlow.Lib.Misc.tc_const_mul r (hF.at hj α β)

/-- The exponent `ρ + θ' - θ`. -/
def aE (e e' : Link ℤ) : ℝ := rho e e' + theta e' - theta e

/-- The dominating function, independent of `X`. -/
def dom (W : LocalTerms N c Cj) (e e' : Link ℤ) : ℝ :=
  3 * (nC N * (nC N * hb W e e')) * (mx (1 : LieEnd N) * (1 + |aE e e'| * KA N) ^ 2) +
    ∑ x ∈ ({e.1, e.tgt} : Finset (Pt ℤ)), |sg e x * sg e' x| * (mx (1 : LieEnd N) * (1 + |bx e e' x| * KA N) ^ 2)

/-- `R(f) = 2 + |x_f|`. -/
def Rr (f : Link ℤ) : ℝ := 2 + (pdist f.1 0 : ℝ)

theorem two_le_Rr (f : Link ℤ) : 2 ≤ Rr f := by
  unfold Rr; have : (0 : ℝ) ≤ pdist f.1 0 := Nat.cast_nonneg _
  linarith

theorem abs_midpt_le (f : Link ℤ) (a : Dir) : |midpt f a| ≤ Rr f - 1 := by
  have h1 := YMFlow.Lib.LatticeSym.abs_le_pdist f.1 a
  have h2 : |((1 / 2 : ℝ) • (Pi.single f.2 (1 : ℝ) : Dir → ℝ)) a| ≤ 1 / 2 := by
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> norm_num
  calc |midpt f a| = |(f.1 a : ℝ) + ((1 / 2 : ℝ) • (Pi.single f.2 (1 : ℝ) : Dir → ℝ)) a| := rfl
    _ ≤ |(f.1 a : ℝ)| + |((1 / 2 : ℝ) • (Pi.single f.2 (1 : ℝ) : Dir → ℝ)) a| := abs_add_le _ _
    _ ≤ Rr f - 1 := by unfold Rr; linarith

theorem abs_theta_le (f : Link ℤ) : |theta f| ≤ Rr f := by
  have h1 := YMFlow.Lib.LatticeSym.abs_le_pdist f.1 0
  have h2 := two_le_Rr f
  unfold theta YMFlow.Lib.Laplace.th1
  split_ifs
  · rw [abs_div, abs_two]; unfold Rr at *; linarith
  · simp; linarith

theorem norm_d_le (e e' : Link ℤ) : ‖midpt e - midpt e'‖ ≤ Rr e + Rr e' := by
  refine (pi_norm_le_iff_of_nonneg (by linarith [two_le_Rr e, two_le_Rr e'])).2 fun a => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have ha := abs_le.1 (abs_midpt_le e a)
  have hb := abs_le.1 (abs_midpt_le e' a)
  exact abs_le.2 ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

theorem abs_aE_le (e e' : Link ℤ) : |aE e e'| ≤ 2 * (Rr e + Rr e') ^ 2 := by
  have h0 := abs_le.1 (abs_midpt_le e 0)
  have h0' := abs_le.1 (abs_midpt_le e' 0)
  have h1 := abs_le.1 (abs_midpt_le e 1)
  have h1' := abs_le.1 (abs_midpt_le e' 1)
  have ht := abs_le.1 (abs_theta_le e)
  have ht' := abs_le.1 (abs_theta_le e')
  have hr := two_le_Rr e
  have hr' := two_le_Rr e'
  have hx : |midpt e' 0 + midpt e 0| ≤ Rr e + Rr e' := abs_le.2 ⟨by linarith, by linarith⟩
  have hy : |midpt e 1 - midpt e' 1| ≤ Rr e + Rr e' := abs_le.2 ⟨by linarith, by linarith⟩
  have hxy : |(midpt e' 0 + midpt e 0) * (midpt e 1 - midpt e' 1)| ≤ (Rr e + Rr e') ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul hx hy (abs_nonneg _) (by linarith)
  have hxy' := abs_le.1 hxy
  unfold aE rho
  refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [hxy'.1, hxy'.2]

theorem sg_eq_zero {f : Link ℤ} {x : Pt ℤ} (h : f ∉ YMFlow.Lib.Misc.sL x) : sg f x = 0 := by
  have h1 : x ≠ f.tgt := fun h' => h (mem_Sx (Or.inr h'.symm))
  have h2 : x ≠ f.1 := fun h' => h (mem_Sx (Or.inl h'.symm))
  simp [sg, h1, h2]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- Fields of finite support. -/
def FinSupp (v : Field ℤ (Lie N)) : Prop := ∃ S : Finset (Link ℤ), ∀ e ∉ S, v e = 0

theorem finSupp_atLink (e : Link ℤ) (Y : Lie N) : FinSupp (atLink e Y) :=
  ⟨{e}, fun f hf => by
    have : f ≠ e := by simpa using hf
    simp [atLink, this]⟩

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor.FinSupp

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem add {v w : Field ℤ (Lie N)} (hv : FinSupp v) (hw : FinSupp w) : FinSupp (v + w) := by
  obtain ⟨S, hS⟩ := hv
  obtain ⟨T, hT⟩ := hw
  refine ⟨S ∪ T, fun e he => ?_⟩
  simp only [Finset.mem_union, not_or] at he
  simp [hS e he.1, hT e he.2]

theorem neg {v : Field ℤ (Lie N)} (hv : FinSupp v) : FinSupp (-v) := by
  obtain ⟨S, hS⟩ := hv
  exact ⟨S, fun e he => by simp [hS e he]⟩

theorem sub {v w : Field ℤ (Lie N)} (hv : FinSupp v) (hw : FinSupp w) : FinSupp (v - w) := by
  rw [sub_eq_add_neg]; exact hv.add hw.neg

theorem smul {v : Field ℤ (Lie N)} (hv : FinSupp v) (r : ℝ) : FinSupp (r • v) := by
  obtain ⟨S, hS⟩ := hv
  exact ⟨S, fun e he => by simp [hS e he]⟩

end YMFlow.Lib.Taylor.FinSupp

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `Q(v) = d³/ds³ W(U^{(t)}, sv)|_0`. -/
def Qd (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (v : Field ℤ (Lie N)) : ℝ :=
  iteratedDeriv 3 (fun s : ℝ => W.diff (magField X t) (transField X t (s • v))) 0

theorem D3_neg_all (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (p : Pt ℤ × Finset (Link ℤ))
    (x y z : Field ℤ (Lie N)) : D3 W X t p (-x) (-y) (-z) = -D3 W X t p x y z := by
  simp only [D3, restr_neg]
  rw [cml_neg0, cml_neg1, cml_neg2]
  ring

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem contDiff_ex (A : LieEnd N) (k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (fun t : ℝ => YMFlow.Lib.SUChart.ex A (k * t)) := by
  have h1 : ContDiff ℝ n (NormedSpace.exp : LieEnd N → LieEnd N) :=
    contDiff_iff_contDiffAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  exact h1.comp (by fun_prop : ContDiff ℝ n fun t : ℝ => (k * t) • A)

theorem contDiff_ex_entry (A : LieEnd N) (k : ℝ) (α γ : LieIdx N) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun t : ℝ => YMFlow.Lib.SUChart.ex A (k * t) α γ) := by
  let L : LieEnd N →ₗ[ℝ] ℝ :=
    { toFun := fun M => M α γ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (LinearMap.toContinuousLinearMap L).contDiff.comp (contDiff_ex A k)

/-- The coefficient `⟨u_β, Υ(x_e,m_e)Y⟩` of the transported direction. -/
def cfL_Ward (X : Lie N) (t : ℝ) (l : List (Link ℤ × Lie N)) (i : Fin l.length) (β : LieIdx N) : ℝ :=
  inner ℝ (lieBasis N β) (matAct (Upsilon X t (ptR (l.get i).1.1) (midpt (l.get i).1)) (l.get i).2)

theorem contDiff_cfL (X : Lie N) (l : List (Link ℤ × Lie N)) (i : Fin l.length) (β : LieIdx N)
    {n : WithTop ℕ∞} : ContDiff ℝ n (fun t => YMFlow.Lib.Taylor.cfL_Ward X t l i β) := by
  simp only [YMFlow.Lib.Taylor.cfL_Ward, YMFlow.Lib.Misc.inner_matAct, YMFlow.Lib.SUChart.Upsilon_eq]
  exact ContDiff.sum fun γ _ =>
    (contDiff_ex_entry (adMat X) (YMFlow.Lib.Misc.kU (ptR (l.get i).1.1) (midpt (l.get i).1)) β γ).mul contDiff_const

/-- The direction `Z` at the link `e` (if it is in `Y`). -/
def rawDir (Y : Finset (Link ℤ)) (e : Link ℤ) (Z : Lie N) : Y → Lie N :=
  fun f => if f.1 = e then Z else 0

theorem norm_rawDir_le (Y : Finset (Link ℤ)) (e : Link ℤ) (Z : Lie N) : ‖rawDir Y e Z‖ ≤ ‖Z‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun f => ?_
  unfold rawDir
  split_ifs <;> simp

theorem rawDir_of_not_mem {Y : Finset (Link ℤ)} {e : Link ℤ} (Z : Lie N) (he : e ∉ Y) : rawDir Y e Z = 0 := by
  funext f
  have : f.1 ≠ e := fun h => he (h ▸ f.2)
  simp [rawDir, this]

theorem rawDir_sum (Y : Finset (Link ℤ)) (e : Link ℤ) (a : LieIdx N → ℝ) :
    rawDir Y e (∑ β, a β • lieBasis N β) = ∑ β, a β • rawDir Y e (lieBasis N β) := by
  funext f
  by_cases h : f.1 = e <;> simp [rawDir, h, Finset.sum_apply]

/-- The directions of the expansion. -/
def wrL (p : Pt ℤ × Finset (Link ℤ)) (l : List (Link ℤ × Lie N)) (r : Fin l.length → LieIdx N) :
    Fin l.length → (shiftLinks p.1 p.2 → Lie N) :=
  fun i => rawDir (shiftLinks p.1 p.2) (l.get i).1 (lieBasis N (r i))

/-- The bound of the derivatives of `hT` for the directions of a list. -/
def vT_Ward (W : LocalTerms N c Cj) (X : Lie N) (a : Link ℤ × Lie N) (m k : ℕ) (p : Pt ℤ × Finset (Link ℤ)) : ℝ :=
  (((k + m).factorial : ℝ) * (MLg N (k + m) * ((1 + |(a.1.1 0 : ℝ)| * ‖X‖) * (1 + 2 * ‖X‖))) ^ (k + m)) *
    (if a.1 ∈ shiftLinks p.1 p.2 then
      (1 + (dOrigin p.2 : ℝ)) ^ (k + m) * (cNorm (W.a p.2) p.2 (k + m)).toReal else 0)

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius Topology ContDiff
open Filter
open YMFlow
variable {N : ℕ}

/-- `e^A` as a map from the Lie algebra to the matrices. -/
def EL (A : Lie N) : YMFlow.Lib.SUChart.Mat N := NormedSpace.exp A.mat

theorem contDiff_EL {n : WithTop ℕ∞} : ContDiff ℝ n (EL : Lie N → YMFlow.Lib.SUChart.Mat N) :=
  YMFlow.Lib.SUChart.contDiff_exp_mat.comp (YMFlow.Lib.SUChart.iota N).contDiff

theorem EL_zero : EL (0 : Lie N) = 1 := by
  unfold EL; rw [show (0 : Lie N).mat = 0 from (YMFlow.Lib.SUChart.iota N).map_zero]; exact NormedSpace.exp_zero

theorem EL_eq (A : Lie N) : EL A = ((expSU A : SU N) : YMFlow.Lib.SUChart.Mat N) := (YMFlow.Lib.SUChart.expSU_coe A).symm

/-- `-Z₁M + MZ₂`. -/
def rhoZ (Z : Lie N × Lie N) : YMFlow.Lib.SUChart.Mat N →L[ℝ] YMFlow.Lib.SUChart.Mat N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => -Z.1.mat * M + M * Z.2.mat
      map_add' := fun M M' => by noncomm_ring
      map_smul' := fun r M => by simp [smul_add] }

theorem rhoZ_apply (Z : Lie N × Lie N) (M : YMFlow.Lib.SUChart.Mat N) : rhoZ Z M = -Z.1.mat * M + M * Z.2.mat := rfl

/-- The vector field `w_Z`. -/
def ww (Z : Lie N × Lie N) (A : Lie N) : Lie N := YMFlow.Lib.SUChart.skewL N (fderiv ℝ logSeries (EL A) (rhoZ Z (EL A)))

theorem ww_zero (A : Lie N) : ww 0 A = 0 := by
  unfold ww
  have : rhoZ (0 : Lie N × Lie N) (EL A) = 0 := by
    rw [rhoZ_apply]; simp [YMFlow.Lib.SUChart.mat_zero]
  rw [this, map_zero, map_zero]

theorem contDiffAt_log_one : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) logSeries (1 : YMFlow.Lib.SUChart.Mat N) :=
  eventually_contDiffAt_logSeries.self_of_nhds

/-- The curve `e^{-sZ₁}e^Ae^{sZ₂}`. -/
def cZ (Z : Lie N × Lie N) (A : Lie N) (s : ℝ) : SU N := expSU ((-s) • Z.1) * expSU A * expSU (s • Z.2)

theorem cZ_val (Z : Lie N × Lie N) (A : Lie N) (s : ℝ) : ((cZ Z A s : SU N) : YMFlow.Lib.SUChart.Mat N) =
    NormedSpace.exp (s • -Z.1.mat) * EL A * NormedSpace.exp (s • Z.2.mat) := by
  unfold cZ
  rw [Submonoid.coe_mul, Submonoid.coe_mul, YMFlow.Lib.SUChart.expSU_smul_mat, YMFlow.Lib.SUChart.expSU_smul_mat, neg_smul, smul_neg, EL_eq]

theorem hasDerivAt_cZ (Z : Lie N × Lie N) (A : Lie N) :
    HasDerivAt (fun s => ((cZ Z A s : SU N) : YMFlow.Lib.SUChart.Mat N)) (rhoZ Z (EL A)) 0 := by
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-Z.1.mat) (0 : ℝ)
  have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (Z.2.mat) (0 : ℝ)
  have h := (h1.mul_const (EL A)).mul h2
  simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one] at h
  refine (HasDerivAt.congr_deriv (f := fun s => ((cZ Z A s : SU N) : YMFlow.Lib.SUChart.Mat N))
    (h.congr_of_eventuallyEq (Eventually.of_forall fun s => cZ_val Z A s)) ?_)
  rw [rhoZ_apply]

theorem cZ_zero (Z : Lie N × Lie N) (A : Lie N) : ((cZ Z A 0 : SU N) : YMFlow.Lib.SUChart.Mat N) = EL A := by
  rw [cZ_val]; simp

/-- The good points near `0`. -/
def GoodA (A : Lie N) : Prop := (fun B => YMFlow.Lib.SUChart.skewL N (logSeries (EL B))) =ᶠ[𝓝 A] id ∧
  ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) logSeries (EL A) ∧
  ∀ᶠ M in 𝓝 (EL A), ∀ _ : M ∈ Matrix.specialUnitaryGroup (Fin N) ℂ, EL (YMFlow.Lib.SUChart.skewL N (logSeries M)) = M

theorem eventually_good : ∀ᶠ A in 𝓝 (0 : Lie N), GoodA A := by
  obtain ⟨O, hOo, h1O, hO⟩ := exists_good_nhd (N := N)
  have h := eventually_small_lie hOo h1O
  filter_upwards [h.eventually_nhds] with A hA
  have hm : EL A ∈ O := by rw [EL_eq]; exact hA.self_of_nhds.2
  refine ⟨hA.mono fun B hB => ?_, (hO _ hm).1, ?_⟩
  · have := hB.1
    show YMFlow.Lib.SUChart.skewL N (logSeries (EL B)) = B
    rw [EL_eq]
    exact this
  · filter_upwards [hOo.mem_nhds hm] with M hM h
    have := (hO M hM).2 h
    rw [EL_eq]
    exact congrArg Subtype.val this

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor.GoodA

open scoped Matrix.Norms.Frobenius Topology ContDiff
open Filter
open YMFlow
variable {N : ℕ}

/-- `s ↦ log(e^{-sZ₁}e^Ae^{sZ₂})` has the derivative `w_Z(A)`. -/
theorem hasDerivAt_log {A : Lie N} (h : GoodA A) (Z : Lie N × Lie N) :
    HasDerivAt (fun s => YMFlow.Lib.SUChart.skewL N (logSeries ((cZ Z A s : SU N) : YMFlow.Lib.SUChart.Mat N))) (ww Z A) 0 := by
  have hd : HasFDerivAt logSeries (fderiv ℝ logSeries (EL A)) ((cZ Z A 0 : SU N) : YMFlow.Lib.SUChart.Mat N) := by
    rw [cZ_zero]; exact (h.2.1.differentiableAt (by simp)).hasFDerivAt
  have h1 : HasDerivAt (fun s => logSeries ((cZ Z A s : SU N) : YMFlow.Lib.SUChart.Mat N)) (fderiv ℝ logSeries (EL A) (rhoZ Z (EL A))) 0 := by
    have := hd.comp_hasDerivAt (0 : ℝ) (hasDerivAt_cZ Z A)
    exact this
  exact (YMFlow.Lib.SUChart.skewL N).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1

/-- **`DE(A)[w_Z(A)] = -Z₁E(A) + E(A)Z₂`.** -/
theorem dE_ww {A : Lie N} (h : GoodA A) (Z : Lie N × Lie N) : fderiv ℝ EL A (ww Z A) = rhoZ Z (EL A) := by
  have h1 := h.hasDerivAt_log Z
  have e0 : YMFlow.Lib.SUChart.skewL N (logSeries ((cZ Z A 0 : SU N) : YMFlow.Lib.SUChart.Mat N)) = A := by rw [cZ_zero]; exact h.1.self_of_nhds
  have hE : HasFDerivAt EL (fderiv ℝ EL A) (YMFlow.Lib.SUChart.skewL N (logSeries ((cZ Z A 0 : SU N) : YMFlow.Lib.SUChart.Mat N))) := by
    rw [e0]; exact ((contDiff_EL (n := 1)).differentiable one_ne_zero A).hasFDerivAt
  have h2 := hE.comp_hasDerivAt (0 : ℝ) h1
  have hc := hasDerivAt_cZ Z A
  have t : Tendsto (fun s => ((cZ Z A s : SU N) : YMFlow.Lib.SUChart.Mat N)) (𝓝 0) (𝓝 (EL A)) := by
    have := hc.continuousAt.tendsto
    simp only [cZ_zero] at this
    exact this
  refine h2.unique (hc.congr_of_eventuallyEq ?_)
  filter_upwards [t.eventually h.2.2] with s hs
  exact hs (cZ Z A s).2

/-- `DE(A)` is injective. -/
theorem inj {A : Lie N} (h : GoodA A) (V : Lie N) :
    YMFlow.Lib.SUChart.skewL N (fderiv ℝ logSeries (EL A) (fderiv ℝ EL A V)) = V := by
  have hE : HasFDerivAt EL (fderiv ℝ EL A) A := ((contDiff_EL (n := 1)).differentiable one_ne_zero A).hasFDerivAt
  have hl : HasFDerivAt logSeries (fderiv ℝ logSeries (EL A)) (EL A) := (h.2.1.differentiableAt (by simp)).hasFDerivAt
  have h1 := ((YMFlow.Lib.SUChart.skewL N).hasFDerivAt.comp A (hl.comp A hE)).congr_of_eventuallyEq (f₁ := id) h.1.symm
  have h2 := h1.unique (hasFDerivAt_id A)
  exact congrArg (fun L => L V) h2

end YMFlow.Lib.Taylor.GoodA

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius Topology ContDiff
open Filter
open YMFlow
variable {N : ℕ}

theorem contDiffAt_ww (Z : Lie N × Lie N) (n : ℕ) : ContDiffAt ℝ n (ww Z) 0 := by
  have h0 : NormedSpace.exp ((0 : ℝ) • -Z.1.mat) * EL (0 : Lie N) * NormedSpace.exp ((0 : ℝ) • Z.2.mat) = (1 : YMFlow.Lib.SUChart.Mat N) := by
    rw [EL_zero]; simp
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : ℝ × Lie N =>
      NormedSpace.exp (q.1 • -Z.1.mat) * EL q.2 * NormedSpace.exp (q.1 • Z.2.mat) :=
    ((YMFlow.Lib.SUChart.contDiff_exp_mat.comp (contDiff_fst.smul contDiff_const)).mul (contDiff_EL.comp contDiff_snd)).mul
      (YMFlow.Lib.SUChart.contDiff_exp_mat.comp (contDiff_fst.smul contDiff_const))
  have h2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : ℝ × Lie N =>
      YMFlow.Lib.SUChart.skewL N (logSeries (NormedSpace.exp (q.1 • -Z.1.mat) * EL q.2 * NormedSpace.exp (q.1 • Z.2.mat)))) (0, 0) := by
    have h3 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) logSeries ((fun q : ℝ × Lie N =>
        NormedSpace.exp (q.1 • -Z.1.mat) * EL q.2 * NormedSpace.exp (q.1 • Z.2.mat)) (0, 0)) := by
      show ContDiffAt ℝ _ logSeries _
      simp only [h0]
      exact contDiffAt_log_one
    have h4 := h3.comp ((0 : ℝ), (0 : Lie N)) h1.contDiffAt
    exact (YMFlow.Lib.SUChart.skewL N).contDiff.contDiffAt.comp _ h4
  refine (contDiffAt_dS h2 n).congr_of_eventuallyEq ?_
  filter_upwards [eventually_good (N := N)] with A hA
  have := (hA.hasDerivAt_log Z).deriv
  simp only [cZ_val] at this
  exact this.symm

/-- The derivative of the defining identity. -/
theorem dE_ww_deriv {A : Lie N} (hA : ∀ᶠ B in 𝓝 A, GoodA B) (Z : Lie N × Lie N) (hZ : DifferentiableAt ℝ (ww Z) A)
    (V : Lie N) :
    fderiv ℝ EL A (fderiv ℝ (ww Z) A V) + fderiv ℝ (fderiv ℝ EL) A V (ww Z A) = rhoZ Z (fderiv ℝ EL A V) := by
  have d1 : HasFDerivAt (fderiv ℝ (EL : Lie N → YMFlow.Lib.SUChart.Mat N)) (fderiv ℝ (fderiv ℝ EL) A) A :=
    (((contDiff_EL (n := 2)).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero A).hasFDerivAt
  have d2 : HasFDerivAt (ww Z) (fderiv ℝ (ww Z) A) A := hZ.hasFDerivAt
  have hE : HasFDerivAt EL (fderiv ℝ EL A) A := ((contDiff_EL (n := 1)).differentiable one_ne_zero A).hasFDerivAt
  have h1 := d1.clm_apply d2
  have h2 := (rhoZ Z).hasFDerivAt.comp A hE
  have h3 : (fun B => fderiv ℝ EL B (ww Z B)) =ᶠ[𝓝 A] rhoZ Z ∘ EL := hA.mono fun B hB => hB.dE_ww Z
  have h4 := h1.unique (h2.congr_of_eventuallyEq h3)
  have h5 := congrArg (fun L => L V) h4
  exact h5

/-- Near `0` the fields are good and differentiable. -/
theorem eventually_good2 (Y Z : Lie N × Lie N) : ∀ᶠ A in 𝓝 (0 : Lie N), (∀ᶠ B in 𝓝 A, GoodA B) ∧
    DifferentiableAt ℝ (ww Y) A ∧ DifferentiableAt ℝ (ww Z) A := by
  have h : ∀ Z : Lie N × Lie N, ∀ᶠ A in 𝓝 (0 : Lie N), DifferentiableAt ℝ (ww Z) A := fun Z =>
    ((contDiffAt_ww Z 1).eventually (by simp)).mono fun A hA => hA.differentiableAt one_ne_zero
  exact eventually_good.eventually_nhds.and ((h Y).and (h Z))

/-- **The commutator of the vector fields.** -/
theorem ww_comm {A : Lie N} (hA : ∀ᶠ B in 𝓝 A, GoodA B) (Y Z : Lie N × Lie N) (hY : DifferentiableAt ℝ (ww Y) A)
    (hZ : DifferentiableAt ℝ (ww Z) A) :
    fderiv ℝ (ww Z) A (ww Y A) - fderiv ℝ (ww Y) A (ww Z A) = ww (YMFlow.Lib.SUChart.br Y.1 Z.1, YMFlow.Lib.SUChart.br Y.2 Z.2) A := by
  have g := hA.self_of_nhds
  have h1 := dE_ww_deriv hA Z hZ (ww Y A)
  have h2 := dE_ww_deriv hA Y hY (ww Z A)
  have sy : fderiv ℝ (fderiv ℝ EL) A (ww Y A) (ww Z A) = fderiv ℝ (fderiv ℝ EL) A (ww Z A) (ww Y A) := by
    have : IsSymmSndFDerivAt ℝ (EL : Lie N → YMFlow.Lib.SUChart.Mat N) A :=
      (contDiff_EL (n := 2)).contDiffAt.isSymmSndFDerivAt (by simp)
    exact this _ _
  rw [g.dE_ww Y] at h1
  rw [g.dE_ww Z] at h2
  have h3 : fderiv ℝ EL A (fderiv ℝ (ww Z) A (ww Y A) - fderiv ℝ (ww Y) A (ww Z A)) =
      fderiv ℝ EL A (ww (YMFlow.Lib.SUChart.br Y.1 Z.1, YMFlow.Lib.SUChart.br Y.2 Z.2) A) := by
    rw [g.dE_ww, map_sub, eq_sub_of_add_eq h1, eq_sub_of_add_eq h2, sy]
    simp only [rhoZ_apply, YMFlow.Lib.SUChart.br_mat]
    noncomm_ring
  have h4 := congrArg (fun M => YMFlow.Lib.SUChart.skewL N (fderiv ℝ logSeries (EL A) M)) h3
  simpa only [g.inj] using h4

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem dom_nonneg (W : LocalTerms N c Cj) (e e' : Link ℤ) : 0 ≤ dom W e e' := by
  unfold dom
  have h1 := hb_nonneg W e e'
  have h2 := nC_nonneg (N := N)
  have h3 := mx_nonneg (1 : LieEnd N)
  exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 (mul_nonneg h2 h1)))
    (mul_nonneg h3 (sq_nonneg _))) (Finset.sum_nonneg fun x _ => mul_nonneg (abs_nonneg _)
      (mul_nonneg h3 (sq_nonneg _)))

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ}

/-- The norm `|a₀| + |a₁| + |a₂|`. -/
def t3n (a : Fin 3 → ℝ) : ℝ := |a 0| + |a 1| + |a 2|

theorem t3n_nonneg (a : Fin 3 → ℝ) : 0 ≤ t3n a := by unfold t3n; positivity

theorem abs_le_t3n (a : Fin 3 → ℝ) (n : Fin 3) : |a n| ≤ t3n a := by
  unfold t3n
  fin_cases n <;> simp <;> linarith [abs_nonneg (a 0), abs_nonneg (a 1), abs_nonneg (a 2)]

theorem t3n_coefProd2_le (f g : Fin 3 → ℝ) : t3n (fun n : Fin 3 => coefProd ![f, g] n) ≤ t3n f * t3n g := by
  obtain ⟨h0, h1, h2⟩ := coefProd_two_explicit f g
  have a0 := abs_nonneg (f 0); have a1 := abs_nonneg (f 1); have a2 := abs_nonneg (f 2)
  have b0 := abs_nonneg (g 0); have b1 := abs_nonneg (g 1); have b2 := abs_nonneg (g 2)
  unfold t3n
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, h0, h1, h2]
  have e1 := abs_add_le (f 0 * g 1) (f 1 * g 0)
  have e2 := abs_add_le (f 0 * g 2 + f 1 * g 1) (f 2 * g 0)
  have e3 := abs_add_le (f 0 * g 2) (f 1 * g 1)
  simp only [abs_mul] at e1 e2 e3 ⊢
  nlinarith [mul_nonneg a1 b2, mul_nonneg a2 b1, mul_nonneg a2 b2]

/-- The coefficients of `t⁰, t¹, t²`. -/
def tay (f : ℝ → ℝ) : Fin 3 → ℝ := fun n => taylorCoeff n f

theorem tay_mul {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    tay (fun t => f t * g t) = fun n : Fin 3 => coefProd ![tay f, tay g] n :=
  funext fun n => taylorCoeff_mul_coefProd hf hg n

theorem t3n_tay_const (c : ℝ) : t3n (tay fun _ => c) = |c| := by
  unfold t3n tay
  simp [YMFlow.Lib.Misc.tc_const]

theorem t3n_tay_mul_le {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    t3n (tay fun t => f t * g t) ≤ t3n (tay f) * t3n (tay g) := by
  rw [tay_mul hf hg]; exact t3n_coefProd2_le _ _

theorem t3n_tay_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i, ContDiff ℝ 2 (f i)) :
    t3n (tay fun t => ∏ i ∈ s, f i t) ≤ ∏ i ∈ s, t3n (tay (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [t3n_tay_const]
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    have hp : ContDiff ℝ 2 fun t => ∏ i ∈ s, f i t := contDiff_prod fun i _ => hf i
    refine (t3n_tay_mul_le (hf a).contDiffAt hp.contDiffAt).trans ?_
    exact mul_le_mul_of_nonneg_left ih (t3n_nonneg _)

theorem t3n_add_le (a b : Fin 3 → ℝ) : t3n (fun n => a n + b n) ≤ t3n a + t3n b := by
  unfold t3n
  linarith [abs_add_le (a 0) (b 0), abs_add_le (a 1) (b 1), abs_add_le (a 2) (b 2)]

theorem t3n_sum_le {ι : Type*} (s : Finset ι) (a : ι → Fin 3 → ℝ) :
    t3n (fun n => ∑ i ∈ s, a i n) ≤ ∑ i ∈ s, t3n (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [t3n]
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (t3n_add_le (a j) fun n => ∑ i ∈ s, a i n).trans (add_le_add_right ih _)

theorem tay_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i, ContDiffAt ℝ 2 (f i) 0) :
    tay (fun t => ∑ i ∈ s, f i t) = fun n => ∑ i ∈ s, tay (f i) n :=
  funext fun n => YMFlow.Lib.Taylor.taylorCoeff_sum_Output s f _ fun i _ => (hf i).of_le (by exact_mod_cast (show (n : ℕ) ≤ 2 by omega))

theorem abs_taylorCoeff_le_norm (f : ℝ → ℝ) (k : ℕ) : |taylorCoeff k f| ≤ ‖iteratedFDeriv ℝ k f 0‖ := by
  unfold taylorCoeff
  rw [abs_div, Nat.abs_cast, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  have h1 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero k)
  exact div_le_self (abs_nonneg _) h1

/-- **Taylor coefficients of a sum of smooth functions with summable bounds of their derivatives.** -/
theorem taylorCoeff_tsum_Ward {ι : Type*} (h : ι → ℝ → ℝ) (v : ℕ → ι → ℝ) (hc : ∀ i, ContDiff ℝ 2 (h i))
    (hv : ∀ k ≤ 2, Summable (v k)) (hb : ∀ k i t, k ≤ 2 → ‖iteratedFDeriv ℝ k (h i) t‖ ≤ v k i) (n : ℕ)
    (hn : n ≤ 2) :
    taylorCoeff n (fun t => ∑' i, h i t) = ∑' i, taylorCoeff n (h i) ∧ Summable fun i => taylorCoeff n (h i) := by
  have hf : ∀ i, ContDiff ℝ ((2 : ℕ) : ℕ∞) (h i) := fun i => by exact_mod_cast hc i
  have hv' : ∀ k : ℕ, (k : ℕ∞) ≤ ((2 : ℕ) : ℕ∞) → Summable (v k) := fun k hk => hv k (by exact_mod_cast hk)
  have hb' : ∀ (k : ℕ) (i) (t : ℝ), (k : ℕ∞) ≤ ((2 : ℕ) : ℕ∞) → ‖iteratedFDeriv ℝ k (h i) t‖ ≤ v k i :=
    fun k i t hk => hb k i t (by exact_mod_cast hk)
  have hnN : (n : ℕ∞) ≤ ((2 : ℕ) : ℕ∞) := by exact_mod_cast hn
  have hsum : Summable fun i => iteratedFDeriv ℝ n (h i) 0 :=
    .of_norm_bounded (hv n hn) fun i => hb n i 0 hn
  have e1 : iteratedDeriv n (fun t => ∑' i, h i t) 0 = ∑' i, iteratedDeriv n (h i) 0 := by
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_tsum_apply hf hv' hb' hnN,
      ContinuousMultilinearMap.tsum_eval hsum]
    rfl
  have hs2 : Summable fun i => iteratedDeriv n (h i) 0 := by
    refine (Summable.of_norm_bounded (hv n hn) fun i => ?_)
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hb n i 0 hn
  refine ⟨?_, hs2.div_const _⟩
  unfold taylorCoeff
  rw [e1, tsum_div_const]

/-- The entry `(α,γ)` of a matrix, as a continuous linear map. -/
def entL (α γ : LieIdx N) : LieEnd N →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M α γ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem iteratedDeriv_exp_entry (B : LieEnd N) (α γ : LieIdx N) (a : ℕ) (C : LieEnd N) :
    iteratedDeriv a (fun t : ℝ => (NormedSpace.exp (t • B) * C) α γ) =
      fun t => (NormedSpace.exp (t • B) * (B ^ a * C)) α γ := by
  induction a generalizing C with
  | zero => simp
  | succ a ih =>
    rw [iteratedDeriv_succ']
    have hd : deriv (fun t : ℝ => (NormedSpace.exp (t • B) * C) α γ) =
        fun t => (NormedSpace.exp (t • B) * (B * C)) α γ := by
      funext t
      have h1 := (hasDerivAt_exp_smul_const B t).mul_const C
      have h2 := (entL α γ).hasFDerivAt.comp_hasDerivAt t h1
      have h3 : HasDerivAt (fun t => (NormedSpace.exp (t • B) * C) α γ)
          ((NormedSpace.exp (t • B) * (B * C)) α γ) t := by
        convert h2 using 1 <;> first | rfl | (rw [← mul_assoc]; rfl)
      exact h3.deriv
    rw [hd, ih (B * C), ← mul_assoc, ← pow_succ]

theorem taylorCoeff_ex_entry (A : LieEnd N) (k : ℝ) (α γ : LieIdx N) (a : ℕ) :
    taylorCoeff a (fun t => YMFlow.Lib.SUChart.ex A (k * t) α γ) = k ^ a * (A ^ a) α γ / a.factorial := by
  have e : (fun t => YMFlow.Lib.SUChart.ex A (k * t) α γ) = fun t : ℝ => (NormedSpace.exp (t • (k • A)) * 1) α γ := by
    funext t; simp only [YMFlow.Lib.SUChart.ex, mul_one, smul_smul, mul_comm k t]
  unfold taylorCoeff
  rw [e, iteratedDeriv_exp_entry]
  simp [smul_pow]

/-- A bound of the entries of the powers `A⁰, A¹, A²`. -/
def cA (A : LieEnd N) : ℝ := ∑ a ∈ Finset.range 3, ∑ β, ∑ γ, |(A ^ a) β γ|

theorem abs_pow_entry_le (A : LieEnd N) {a : ℕ} (ha : a ≤ 2) (β γ : LieIdx N) : |(A ^ a) β γ| ≤ cA A := by
  unfold cA
  have h1 : |(A ^ a) β γ| ≤ ∑ γ', |(A ^ a) β γ'| :=
    Finset.single_le_sum (f := fun γ' => |(A ^ a) β γ'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ γ)
  have h2 : ∑ γ', |(A ^ a) β γ'| ≤ ∑ β', ∑ γ', |(A ^ a) β' γ'| :=
    Finset.single_le_sum (f := fun β' => ∑ γ', |(A ^ a) β' γ'|) (fun _ _ => Finset.sum_nonneg fun _ _ =>
      abs_nonneg _) (Finset.mem_univ β)
  have h3 : ∑ β', ∑ γ', |(A ^ a) β' γ'| ≤ ∑ a' ∈ Finset.range 3, ∑ β', ∑ γ', |(A ^ a') β' γ'| :=
    Finset.single_le_sum (f := fun a' => ∑ β', ∑ γ', |(A ^ a') β' γ'|) (fun _ _ => Finset.sum_nonneg
      fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
  linarith

theorem cA_nonneg (A : LieEnd N) : 0 ≤ cA A := by unfold cA; positivity

/-- The coefficients of `t ↦ Σ_γ exp(ktA)_{βγ} y_γ`. -/
theorem t3n_tay_ex_sum (A : LieEnd N) (k : ℝ) (β : LieIdx N) (y : LieIdx N → ℝ) :
    t3n (tay fun t => ∑ γ, YMFlow.Lib.SUChart.ex A (k * t) β γ * y γ) ≤
      3 * (1 + |k|) ^ 2 * cA A * ∑ γ, |y γ| := by
  have hc : ∀ γ, ContDiffAt ℝ 2 (fun t => YMFlow.Lib.SUChart.ex A (k * t) β γ * y γ) 0 := fun γ =>
    ((contDiff_ex_entry A k β γ).mul contDiff_const).contDiffAt
  rw [tay_sum _ _ hc]
  refine (t3n_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun γ _ => ?_
  have hk : ∀ a ≤ 2, |taylorCoeff a (fun t => YMFlow.Lib.SUChart.ex A (k * t) β γ * y γ)| ≤ (1 + |k|) ^ 2 * cA A * |y γ| := by
    intro a ha
    have e : (fun t => YMFlow.Lib.SUChart.ex A (k * t) β γ * y γ) = fun t => y γ * YMFlow.Lib.SUChart.ex A (k * t) β γ := funext fun t => mul_comm _ _
    rw [e, taylorCoeff_const_mul, taylorCoeff_ex_entry, abs_mul, abs_div, abs_mul, abs_pow, Nat.abs_cast]
    have hf : (1 : ℝ) ≤ a.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero a)
    have h1 : |k| ^ a ≤ (1 + |k|) ^ 2 := by
      calc |k| ^ a ≤ (1 + |k|) ^ a := pow_le_pow_left₀ (abs_nonneg _) (by linarith) a
        _ ≤ (1 + |k|) ^ 2 := pow_le_pow_right₀ (by linarith [abs_nonneg k]) ha
    have h2 := abs_pow_entry_le A ha β γ
    have h3 : |k| ^ a * |(A ^ a) β γ| / a.factorial ≤ |k| ^ a * |(A ^ a) β γ| :=
      div_le_self (by positivity) hf
    have h4 : |k| ^ a * |(A ^ a) β γ| ≤ (1 + |k|) ^ 2 * cA A :=
      mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    calc |y γ| * (|k| ^ a * |(A ^ a) β γ| / a.factorial) ≤ |y γ| * ((1 + |k|) ^ 2 * cA A) :=
          mul_le_mul_of_nonneg_left (h3.trans h4) (abs_nonneg _)
      _ = (1 + |k|) ^ 2 * cA A * |y γ| := by ring
  unfold t3n tay
  have := hk 0 (by norm_num); have := hk 1 (by norm_num); have := hk 2 (by norm_num)
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  linarith

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor.SmoothM

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ}

theorem neg {F : ℝ → LieEnd N} (hF : SmoothM F) : SmoothM fun t => -F t :=
  fun α β => by simpa using (hF α β).neg

end YMFlow.Lib.Taylor.SmoothM

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem atLink_sum_Ward (e : Link ℤ) (a : LieIdx N → ℝ) (Y : LieIdx N → Lie N) :
    atLink e (∑ α, a α • Y α) = ∑ α, a α • atLink e (Y α) := by
  funext f
  by_cases h : f = e
  · subst h; simp [atLink, Finset.sum_apply]
  · simp [atLink, h, Finset.sum_apply]

theorem restr_sumIdx (X : Lie N) (t : ℝ) (Y : Finset (Link ℤ)) (a : LieIdx N → ℝ)
    (F : LieIdx N → Field ℤ (Lie N)) : restr X t Y (∑ α, a α • F α) = ∑ α, a α • restr X t Y (F α) := by
  funext e
  simp [restr, trA, Finset.sum_apply, ← YMFlow.Lib.SUChart.matActL_apply, map_sum, map_smul]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem hT_wrL_eq_zero (W : LocalTerms N c Cj) (X : Lie N) (p : Pt ℤ × Finset (Link ℤ))
    (l : List (Link ℤ × Lie N)) (r : Fin l.length → LieIdx N) {i : Fin l.length}
    (hi : (l.get i).1 ∉ shiftLinks p.1 p.2) (t : ℝ) : hT W X p (wrL p l r) t = 0 := by
  unfold hT
  exact ContinuousMultilinearMap.map_coord_zero _ i (by simp only [wrL, rawDir_of_not_mem _ hi])

/-- All links of the list are links of the term `p`. -/
def AllIn (l : List (Link ℤ × Lie N)) (p : Pt ℤ × Finset (Link ℤ)) : Prop :=
  ∀ i : Fin l.length, (l.get i).1 ∈ shiftLinks p.1 p.2

open Classical in
/-- `vT` restricted to the terms which contain all links of the list. -/
def vTa (W : LocalTerms N c Cj) (X : Lie N) (a : Link ℤ × Lie N) (l : List (Link ℤ × Lie N)) (k : ℕ)
    (p : Pt ℤ × Finset (Link ℤ)) : ℝ :=
  if AllIn (a :: l) p then YMFlow.Lib.Taylor.vT_Ward W X a (a :: l).length k p else 0

theorem vT_nonneg (W : LocalTerms N c Cj) (X : Lie N) (a : Link ℤ × Lie N) (m k : ℕ)
    (p : Pt ℤ × Finset (Link ℤ)) : 0 ≤ YMFlow.Lib.Taylor.vT_Ward W X a m k p := by
  have h1 := one_le_MLg N (k + m)
  unfold YMFlow.Lib.Taylor.vT_Ward
  refine mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (by linarith)
    (mul_nonneg (by positivity) (by positivity))) _)) ?_
  split_ifs
  · exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
  · exact le_rfl

theorem vTa_nonneg (W : LocalTerms N c Cj) (X : Lie N) (a : Link ℤ × Lie N) (l : List (Link ℤ × Lie N)) (k : ℕ)
    (p : Pt ℤ × Finset (Link ℤ)) : 0 ≤ vTa W X a l k p := by
  unfold vTa; split_ifs
  · exact vT_nonneg W X a _ k p
  · exact le_rfl

theorem vTa_le (W : LocalTerms N c Cj) (X : Lie N) (a : Link ℤ × Lie N) (l : List (Link ℤ × Lie N)) (k : ℕ)
    (p : Pt ℤ × Finset (Link ℤ)) : vTa W X a l k p ≤ YMFlow.Lib.Taylor.vT_Ward W X a (a :: l).length k p := by
  unfold vTa; split_ifs
  · exact le_rfl
  · exact vT_nonneg W X a _ k p

theorem cfL_eq (X : Lie N) (t : ℝ) (l : List (Link ℤ × Lie N)) (i : Fin l.length) (β : LieIdx N) :
    YMFlow.Lib.Taylor.cfL_Ward X t l i β = ∑ γ, YMFlow.Lib.SUChart.ex (adMat X) (YMFlow.Lib.Misc.kU (ptR (l.get i).1.1) (midpt (l.get i).1) * t) β γ *
      inner ℝ (lieBasis N γ) (l.get i).2 := by
  simp only [YMFlow.Lib.Taylor.cfL_Ward, YMFlow.Lib.Misc.inner_matAct, YMFlow.Lib.SUChart.Upsilon_eq]

/-- The bound of the coefficients of `cfL`. -/
def cfB (X : Lie N) (a : Link ℤ × Lie N) : ℝ :=
  3 * (1 + |YMFlow.Lib.Misc.kU (ptR a.1.1) (midpt a.1)|) ^ 2 * cA (adMat X) * ∑ γ, |inner ℝ (lieBasis N γ) a.2|

theorem cfB_nonneg (X : Lie N) (a : Link ℤ × Lie N) : 0 ≤ cfB X a := by
  have := cA_nonneg (adMat X)
  unfold cfB; positivity

theorem t3n_tay_cfL_le (X : Lie N) (l : List (Link ℤ × Lie N)) (i : Fin l.length) (β : LieIdx N) :
    t3n (tay fun t => YMFlow.Lib.Taylor.cfL_Ward X t l i β) ≤ cfB X (l.get i) := by
  simp_rw [cfL_eq]
  exact t3n_tay_ex_sum _ _ β _

/-- The majorant of the vertices of order `L`, first link `e`. -/
def Mv (W : LocalTerms N c Cj) (X : Lie N) (L : ℕ) (e : Link ℤ) (p : Pt ℤ × Finset (Link ℤ)) : ℝ :=
  (3 * cA (adMat X) * Fintype.card (LieIdx N)) ^ L * (2 + |(e.1 0 : ℝ)| + 2 * (dOrigin p.2 : ℝ)) ^ (2 * L) *
    (YMFlow.Lib.Taylor.vT_Ward W X (e, 0) L 0 p + YMFlow.Lib.Taylor.vT_Ward W X (e, 0) L 1 p + YMFlow.Lib.Taylor.vT_Ward W X (e, 0) L 2 p)

theorem Mv_nonneg (W : LocalTerms N c Cj) (X : Lie N) (L : ℕ) (e : Link ℤ) (p : Pt ℤ × Finset (Link ℤ)) :
    0 ≤ Mv W X L e p := by
  have := cA_nonneg (adMat X)
  have := vT_nonneg W X (e, 0) L 0 p; have := vT_nonneg W X (e, 0) L 1 p
  have := vT_nonneg W X (e, 0) L 2 p
  unfold Mv; positivity

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ} {Ix C0 : Type}

/-- A function with finite support is bounded. -/
theorem bdd_of_fin {ι : Type*} (f : ι → ℝ) {s : Set ι} (hs : s.Finite) (h : ∀ i, i ∉ s → f i = 0) : ∃ E : ℝ, ∀ i, f i ≤ E := by
  classical
  refine ⟨∑ i ∈ hs.toFinset, |f i|, fun i => ?_⟩
  by_cases hi : i ∈ s
  · exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |f i|) (fun _ _ => abs_nonneg _) (hs.mem_toFinset.2 hi))
  · rw [h i hi]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped ENNReal NNReal
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem hT_dep (W : LocalTerms N c Cj) (p : Pt ℤ × Finset (Link ℤ)) :
    DependsOn (YMFlow.Lib.Series.fT W p) (YMFlow.Lib.Misc.supp p : Set (Link ℤ)) := YMFlow.Lib.Torus.dependsOn_shift (W.dep p.2) p.1

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem tTerm_eq_chart (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (p : Pt ℤ × Finset (Link ℤ))
    (A : Field ℤ (Lie N)) :
    tTerm W X t p A = chart (fun V => W.a p.2 (translate p.1 V)) (shiftLinks p.1 p.2) (magField X t)
      (restr X t (shiftLinks p.1 p.2) A) := by
  unfold tTerm chart
  refine YMFlow.Lib.Torus.dependsOn_shift (W.dep p.2) p.1 _ _ fun e he => ?_
  simp only [transField_eq, expMul, extendZero, Finset.mem_coe.1 he, dite_true, restr]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Filter Topology
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem Fz_z2_const (W : LocalTerms N c Cj) (V : Field ℤ (SU N)) (e e' : Link ℤ) (v w : Lie N)
    (p : Pt ℤ × Finset (Link ℤ)) (h : ¬(e ∈ YMFlow.Lib.Misc.supp p ∨ e' ∈ YMFlow.Lib.Misc.supp p)) (s : ℝ) :
    Fz (YMFlow.Lib.Series.fT W p) V (z2 e e' v w) s = YMFlow.Lib.Series.fT W p V := by
  unfold Fz
  apply hT_dep W p
  intro f hf
  have hf' : f ∈ YMFlow.Lib.Misc.supp p := hf
  have h1 : f ≠ e := fun h' => h (Or.inl (h' ▸ hf'))
  have h2 : f ≠ e' := fun h' => h (Or.inr (h' ▸ hf'))
  simp [expMul, z2, atLink, h1, h2, YMFlow.Lib.SUChart.expSU_zero']

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem eventually_chartT_eq (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (p : Pt ℤ × Finset (Link ℤ)) :
    ∀ᶠ q in 𝓝 (0 : ℝ × (shiftLinks p.1 p.2 → Lie N)), chartT W X (t + q.1) p q.2 = HT W X t p q := by
  have hf : ∀ f : shiftLinks p.1 p.2, ∀ᶠ q in 𝓝 (0 : ℝ × (shiftLinks p.1 p.2 → Lie N)),
      expSU (Lg (q.2 f, (q.1 * YMFlow.Lib.Laplace.th1 f.1) • X)) = expSU (q.2 f) * expSU ((q.1 * YMFlow.Lib.Laplace.th1 f.1) • X) := by
    intro f
    have hc : Continuous fun q : ℝ × (shiftLinks p.1 p.2 → Lie N) => (q.2 f, (q.1 * YMFlow.Lib.Laplace.th1 f.1) • X) := by
      fun_prop
    have h0 : (fun q : ℝ × (shiftLinks p.1 p.2 → Lie N) => (q.2 f, (q.1 * YMFlow.Lib.Laplace.th1 f.1) • X)) 0 = 0 := by
      ext <;> simp
    have := hc.tendsto 0
    simp only [h0] at this
    exact this.eventually (eventually_expSU_Lg (N := N))
  filter_upwards [Filter.eventually_all.2 hf] with q hq
  unfold HT chartT chart
  refine YMFlow.Lib.Torus.dependsOn_shift (W.dep p.2) p.1 _ _ fun e he => ?_
  have he' : e ∈ shiftLinks p.1 p.2 := Finset.mem_coe.1 he
  simp only [expMul, extendZero, he', dite_true, LamT]
  rw [hq ⟨e, he'⟩, magField_add, mul_assoc]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped ENNReal NNReal
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem hT_smooth (W : LocalTerms N c Cj) (p : Pt ℤ × Finset (Link ℤ)) :
    IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (YMFlow.Lib.Series.fT W p) (YMFlow.Lib.Misc.supp p) := YMFlow.Lib.Torus.isCk_shift (W.smooth p.2) p.1

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Filter Topology
open scoped ENNReal NNReal
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem term_basis (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (e e' : Link ℤ) (α β : LieIdx N)
    (p : Pt ℤ × Finset (Link ℤ)) :
    dirDeriv (fun A => W.a p.2 (translate p.1 (transField X t A))) 0 ![e, e'] ![lieBasis N α, lieBasis N β] =
      ((Th X t e).transpose * Hp W X e e' p t * Th X t e') α β := by
  rw [term_eq, YMFlow.Lib.SUChart.matAct_basis, YMFlow.Lib.SUChart.matAct_basis, hess2_sum (hT_dep W p) (hT_smooth W p)]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Hp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
  ring

theorem Hp_zero_left (W : LocalTerms N c Cj) (X : Lie N) {e : Link ℤ} (e' : Link ℤ)
    {p : Pt ℤ × Finset (Link ℤ)} (he : e ∉ YMFlow.Lib.Misc.supp p) (t : ℝ) : Hp W X e e' p t = 0 := by
  funext γ δ
  exact hess2_eq_zero_left (hT_dep W p) (hT_smooth W p) _ he _ _

theorem Hp_zero_right (W : LocalTerms N c Cj) (X : Lie N) (e : Link ℤ) {e' : Link ℤ}
    {p : Pt ℤ × Finset (Link ℤ)} (he : e' ∉ YMFlow.Lib.Misc.supp p) (t : ℝ) : Hp W X e e' p t = 0 := by
  funext γ δ
  exact hess2_eq_zero_right (hT_dep W p) (hT_smooth W p) _ he _ _

end YMFlow.Lib.Taylor
