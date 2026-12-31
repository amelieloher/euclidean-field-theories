module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.ExponentialBounds
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M3.Statements.Joint
public import YMFlow.Lib.Laplace.Laplace03
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart02
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.SUChart.SUChart08
public import YMFlow.Lib.SUChart.SUChart10
public import YMFlow.Lib.Taylor.Taylor04
public import YMFlow.Lib.Taylor.Taylor06

/-!
# YMFlow.Lib.SUChart.SUChart05

Library subject `SUChart`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Scaling.Aff`
- `YMFlow.M3.Proofs.Scaling.Colour`
- `YMFlow.M3.Proofs.Scaling.Flux`
- `YMFlow.M3.Proofs.Scaling.Trans`
- `YMFlow.M3.Proofs.Spin.Ad`
- `YMFlow.M3.Proofs.Compositions.Product`
- `YMFlow.M3.Proofs.Scaling.Ad`
- `YMFlow.M3.Proofs.Kernels.AlgK`
- `YMFlow.M3.Proofs.Scaling.LogD`
- `YMFlow.M3.Proofs.Spin.Hess`
- `YMFlow.M3.Proofs.Ward.Curve`
- `YMFlow.M3.Proofs.Scaling.DMat`
- `YMFlow.M3.Proofs.Scaling.MulJ`
- `YMFlow.M3.Proofs.Spin.Bnd`
- `YMFlow.M3.Proofs.Compositions.Adjoint`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.SUChart

open Set
open YMFlow

/-- `φ(R) = A + B log R` for `R ≥ 2`. -/
def AffLog (φ : ℝ → ℝ) : Prop := ∃ A B : ℝ, ∀ R : ℝ, 2 ≤ R → φ R = A + B * Real.log R

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart.AffLog

open Set
open YMFlow

theorem const (a : ℝ) : AffLog (fun _ => a) := ⟨a, 0, fun _ _ => by ring⟩

theorem add {φ ψ : ℝ → ℝ} (h : AffLog φ) (h' : AffLog ψ) : AffLog (fun R => φ R + ψ R) := by
  obtain ⟨A, B, hA⟩ := h
  obtain ⟨A', B', hA'⟩ := h'
  exact ⟨A + A', B + B', fun R hR => by beta_reduce; rw [hA R hR, hA' R hR]; ring⟩

theorem const_mul {φ : ℝ → ℝ} (h : AffLog φ) (c : ℝ) : AffLog (fun R => c * φ R) := by
  obtain ⟨A, B, hA⟩ := h
  exact ⟨c * A, c * B, fun R hR => by beta_reduce; rw [hA R hR]; ring⟩

theorem neg {φ : ℝ → ℝ} (h : AffLog φ) : AffLog (fun R => -φ R) := by
  have := h.const_mul (-1)
  simpa using this

theorem sub {φ ψ : ℝ → ℝ} (h : AffLog φ) (h' : AffLog ψ) : AffLog (fun R => φ R - ψ R) := by
  simpa [sub_eq_add_neg] using h.add h'.neg

theorem log : AffLog Real.log := ⟨0, 1, fun _ _ => by ring⟩

theorem comp_mul {φ : ℝ → ℝ} (h : AffLog φ) {c : ℝ} (hc : 1 ≤ c) : AffLog (fun R => φ (c * R)) := by
  obtain ⟨A, B, hA⟩ := h
  refine ⟨A + B * Real.log c, B, fun R hR => ?_⟩
  have hR' : 2 ≤ c * R := by nlinarith
  beta_reduce
  rw [hA _ hR', Real.log_mul (by positivity) (by positivity)]
  ring

theorem sum {ι : Type} (s : Finset ι) {φ : ι → ℝ → ℝ} (h : ∀ i, AffLog (φ i)) :
    AffLog (fun R => ∑ i ∈ s, φ i R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AffLog.const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem congr {φ ψ : ℝ → ℝ} (h : AffLog φ) (he : ∀ R, 2 ≤ R → ψ R = φ R) : AffLog ψ := by
  obtain ⟨A, B, hA⟩ := h
  exact ⟨A, B, fun R hR => by rw [he R hR, hA R hR]⟩

end YMFlow.Lib.SUChart.AffLog

namespace YMFlow.Lib.SUChart

open Set
open YMFlow

theorem log_two_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart.AffLog

open Set
open YMFlow

/-- Bound of an affine function of `log R`. -/
theorem bound {φ : ℝ → ℝ} (h : AffLog φ) :
    ∃ K : ℝ, ∀ R : ℝ, 2 ≤ R → |φ R| ≤ K * (1 + Real.log R) := by
  obtain ⟨A, B, hA⟩ := h
  refine ⟨|A| + |B|, fun R hR => ?_⟩
  have hl : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  rw [hA R hR]
  calc |A + B * Real.log R| ≤ |A| + |B| * Real.log R := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hl]
    _ ≤ (|A| + |B|) * (1 + Real.log R) := by
        nlinarith [abs_nonneg A, abs_nonneg B]

end YMFlow.Lib.SUChart.AffLog

namespace YMFlow.Lib.SUChart

open Set
open YMFlow

/-- Affine in `log R` from a constant derivative in `log R` on `[log 2, ∞)`. -/
theorem affLog_of_deriv {g : ℝ → ℝ} {c : ℝ}
    (h : ∀ R : ℝ, 2 ≤ R → HasDerivWithinAt (fun r => g (Real.exp r)) c (Ici (Real.log 2)) (Real.log R)) :
    AffLog g := by
  refine ⟨g 2 - c * Real.log 2, c, fun R hR => ?_⟩
  set φ : ℝ → ℝ := fun r => g (Real.exp r) - c * r
  have hd : ∀ r, Real.log 2 ≤ r → HasDerivWithinAt φ 0 (Ici (Real.log 2)) r := by
    intro r hr
    have h2 : 2 ≤ Real.exp r := by
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp r := Real.exp_le_exp.mpr hr
    have hh := h _ h2
    rw [Real.log_exp] at hh
    have := hh.sub ((hasDerivAt_id r).const_mul c).hasDerivWithinAt
    have e : c - c * 1 = 0 := by ring
    rw [e] at this
    exact this
  have hlR : Real.log 2 ≤ Real.log R := Real.log_le_log (by norm_num) hR
  have hc := constant_of_has_deriv_right_zero (f := φ) (a := Real.log 2) (b := Real.log R)
    (fun r hr => (hd r hr.1).continuousWithinAt.mono (Icc_subset_Ici_self))
    (fun r hr => (hd r hr.1).mono (Ici_subset_Ici.mpr hr.1)) (Real.log R) ⟨hlR, le_rfl⟩
  simp only [φ, Real.exp_log (by linarith : (0 : ℝ) < R), Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hc
  linarith

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

theorem adSU_expSU_self (s : ℝ) (X : Lie N) : adSU (expSU (s • X)) X = X := by
  apply Subtype.ext
  change ((expSU (s • X) : SU N) : Matrix (Fin N) (Fin N) ℂ) * X.mat *
    star ((expSU (s • X) : SU N) : Matrix (Fin N) (Fin N) ℂ) = X.mat
  have hU : ((expSU (s • X) : SU N) : Matrix (Fin N) (Fin N) ℂ) *
      star ((expSU (s • X) : SU N) : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp (expSU (s • X)).2).1
  have hc : Commute ((expSU (s • X) : SU N) : Matrix (Fin N) (Fin N) ℂ) X.mat := by
    rw [YMFlow.Lib.SUChart.expSU_coe, YMFlow.Lib.SUChart.mat_smul]
    exact (((Commute.refl X.mat).smul_left s)).exp_left
  rw [hc.eq, mul_assoc, hU, mul_one]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix
open YMFlow
variable {N : ℕ}

theorem adLie_smul (c : ℝ) (X Y : Lie N) : adLie (c • X) Y = c • adLie X Y := by
  unfold adLie
  have h : (fun s : ℝ => adSU (expSU (s • c • X)) Y) = fun s => adSU (expSU ((c * s) • X)) Y := by
    funext s
    rw [smul_smul, mul_comm]
  rw [h]
  have := deriv_comp_mul_left c (fun s : ℝ => adSU (expSU (s • X)) Y) 0
  simp only [mul_zero] at this
  exact this

theorem adMat_smul (c : ℝ) (X : Lie N) : adMat (c • X) = c • adMat X := by
  funext α β
  simp only [adMat, adLie_smul, inner_smul_right, Matrix.smul_apply, smul_eq_mul]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

/-- `exp(r A)`. -/
def ex (A : LieEnd N) (r : ℝ) : LieEnd N := NormedSpace.exp (r • A)

theorem ex_add (A : LieEnd N) (r r' : ℝ) : ex A (r + r') = ex A r * ex A r' := by
  simp only [ex, add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left r).smul_right r')

theorem ex_zero (A : LieEnd N) : ex A 0 = 1 := by
  simp [ex]

theorem ex_commute (A : LieEnd N) (r r' : ℝ) : Commute (ex A r) (ex A r') :=
  (commute_iff_eq _ _).mpr (by rw [← ex_add, ← ex_add, add_comm])

theorem Upsilon_eq (X : Lie N) (t : ℝ) (x y : Dir → ℝ) : Upsilon X t x y = ex (adMat X) (YMFlow.Lib.Misc.kU x y * t) := by
  simp only [Upsilon, zfrak, ex, YMFlow.Lib.Misc.kU, smul_smul]

theorem Upsilon_inv (X : Lie N) (t : ℝ) (x y : Dir → ℝ) : Upsilon X t y x * Upsilon X t x y = 1 := by
  rw [Upsilon_eq, Upsilon_eq, ← ex_add]
  have : YMFlow.Lib.Misc.kU y x * t + YMFlow.Lib.Misc.kU x y * t = 0 := by simp only [YMFlow.Lib.Misc.kU]; ring
  rw [this, ex_zero]

theorem inner_eq_lieInner (X Y : Lie N) : inner ℝ X Y = lieInner X Y := rfl

theorem lie_eq_sum (Y : Lie N) : Y = ∑ β, inner ℝ (lieBasis N β) Y • lieBasis N β :=
  ((lieBasis N).sum_repr' Y).symm

theorem lie_ext_basis {Y Y' : Lie N} (h : ∀ α, inner ℝ (lieBasis N α) Y = inner ℝ (lieBasis N α) Y') :
    Y = Y' := by
  rw [lie_eq_sum Y, lie_eq_sum Y']
  simp only [h]

/-- The matrix of a linear map in `lieBasis`. -/
def matOf (L : Lie N →ₗ[ℝ] Lie N) : LieEnd N := fun α β => inner ℝ (lieBasis N α) (L (lieBasis N β))

theorem expSU_smul_mat (X : Lie N) (r : ℝ) :
    ((expSU (r • X) : SU N) : Mat N) = NormedSpace.exp (r • X.mat) := rfl

/-- `E(r) = exp(r adMat X)`. -/
abbrev Ex (X : Lie N) (r : ℝ) : LieEnd N := NormedSpace.exp (r • adMat X)

theorem Ex_add (X : Lie N) (r r' : ℝ) : Ex X (r + r') = Ex X r * Ex X r' := by
  rw [Ex, add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl (adMat X)).smul_left r).smul_right r')

theorem Ex_zero (X : Lie N) : Ex X 0 = 1 := by rw [Ex, zero_smul, NormedSpace.exp_zero]

theorem Ex_mul_neg (X : Lie N) (r : ℝ) : Ex X r * Ex X (-r) = 1 := by rw [← Ex_add, add_neg_cancel, Ex_zero]

theorem Ex_neg_mul (X : Lie N) (r : ℝ) : Ex X (-r) * Ex X r = 1 := by rw [← Ex_add, neg_add_cancel, Ex_zero]

theorem commute_adMat_Ex (X : Lie N) (r : ℝ) : Commute (adMat X) (Ex X r) :=
  ((Commute.refl (adMat X)).smul_right r).exp_right

theorem commute_Ex (X : Lie N) (r r' : ℝ) : Commute (Ex X r) (Ex X r') := by
  rw [Commute, SemiconjBy, ← Ex_add, ← Ex_add, add_comm]

theorem Upsilon_eq_Ex (X : Lie N) (t : ℝ) (x y : Dir → ℝ) :
    Upsilon X t x y = Ex X ((1 / 2 : ℝ) * (x 0 + y 0) * (y 1 - x 1) * t) := by
  rw [Upsilon, zfrak, smul_smul]

theorem inner_basis_matAct (M : LieEnd N) (α : LieIdx N) (Y : Lie N) :
    inner ℝ (lieBasis N α) (matAct M Y) = ∑ β, M α β * inner ℝ (lieBasis N β) Y := by
  unfold matAct
  exact YMFlow.Lib.SUChart.inner_lieBasis_sum _ α

theorem matAct_add (M : LieEnd N) (Y Y' : Lie N) : matAct M (Y + Y') = matAct M Y + matAct M Y' := by
  apply lie_ext_basis; intro α
  rw [inner_add_right, inner_basis_matAct, inner_basis_matAct, inner_basis_matAct, ← Finset.sum_add_distrib]
  simp only [inner_add_right, mul_add]

theorem matAct_smul (M : LieEnd N) (r : ℝ) (Y : Lie N) : matAct M (r • Y) = r • matAct M Y := by
  apply lie_ext_basis; intro α
  rw [inner_smul_right, inner_basis_matAct, inner_basis_matAct, Finset.mul_sum]
  simp only [inner_smul_right]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem matAct_neg (M : LieEnd N) (Y : Lie N) : matAct M (-Y) = -matAct M Y := by
  simpa using matAct_smul M (-1) Y

theorem matAct_mul (M M' : LieEnd N) (Y : Lie N) : matAct (M * M') Y = matAct M (matAct M' Y) := by
  apply lie_ext_basis; intro α
  rw [inner_basis_matAct, inner_basis_matAct]
  simp only [inner_basis_matAct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem matAct_one (Y : Lie N) : matAct (1 : LieEnd N) Y = Y := by
  apply lie_ext_basis; intro α
  rw [inner_basis_matAct]
  simp [Matrix.one_apply]

theorem matAct_add_left (M M' : LieEnd N) (Y : Lie N) : matAct (M + M') Y = matAct M Y + matAct M' Y := by
  apply lie_ext_basis; intro α
  rw [inner_add_right, inner_basis_matAct, inner_basis_matAct, inner_basis_matAct, ← Finset.sum_add_distrib]
  simp only [Matrix.add_apply, add_mul]

theorem matAct_smul_left (r : ℝ) (M : LieEnd N) (Y : Lie N) : matAct (r • M) Y = r • matAct M Y := by
  apply lie_ext_basis; intro α
  rw [inner_smul_right, inner_basis_matAct, inner_basis_matAct, Finset.mul_sum]
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem matAct_matOf (L : Lie N →ₗ[ℝ] Lie N) (Y : Lie N) : matAct (matOf L) Y = L Y := by
  apply lie_ext_basis; intro α
  rw [inner_basis_matAct]
  conv_rhs => rw [lie_eq_sum Y, map_sum, inner_sum]
  simp only [map_smul, inner_smul_right, matOf]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- `matAct M` as a continuous linear map. -/
def matActLin (M : LieEnd N) : Lie N →L[ℝ] Lie N :=
  LinearMap.toContinuousLinearMap
    { toFun := matAct M
      map_add' := matAct_add M
      map_smul' := matAct_smul M }

/-- The commutator `[X, Z]`, projected to `𝔰𝔲(N)` (it lies there). -/
def br (X Z : Lie N) : Lie N := skewL N (X.mat * Z.mat - Z.mat * X.mat)

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix
open YMFlow
variable {N : ℕ} {S S₀ S' : Type}

theorem eval_eq_frame (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (K : TKer N S S') (t : ℝ) (s : S)
    (s' : S') : K.eval t s s' = Upsilon X t (dS.pos s) (dS'.pos s') * K.frame X dS dS' t s s' := by
  simp only [TKer.frame]
  rw [← Matrix.mul_assoc, Upsilon_inv, Matrix.one_mul]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

/-- `Ad(g)` as a linear map. -/
def adL_Scaling (g : SU N) : Lie N →ₗ[ℝ] Lie N where
  toFun := adSU g
  map_add' := adSU_add g
  map_smul' c Y := adSU_smul g c Y

theorem adSU_repr (g : SU N) (Y : Lie N) :
    adSU g Y = ∑ γ, inner ℝ (lieBasis N γ) Y • adSU g (lieBasis N γ) := by
  conv_lhs => rw [← (lieBasis N).sum_repr' Y]
  rw [show adSU g (∑ γ, inner ℝ (lieBasis N γ) Y • lieBasis N γ) =
    YMFlow.Lib.SUChart.adL_Scaling g (∑ γ, inner ℝ (lieBasis N γ) Y • lieBasis N γ) from rfl, map_sum]
  simp only [map_smul]
  rfl

theorem adSUMat_mul (g h : SU N) : adSUMat (g * h) = adSUMat g * adSUMat h := by
  funext α β
  simp only [adSUMat, Matrix.mul_apply, adSU_mul]
  rw [adSU_repr g (adSU h (lieBasis N β)), inner_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [inner_smul_right, mul_comm]

theorem adSUMat_transpose (g : SU N) : (adSUMat g)ᵀ = adSUMat g⁻¹ := by
  funext α β
  simp only [Matrix.transpose_apply, adSUMat]
  rw [← YMFlow.Lib.SUChart.ad_inner g⁻¹, ← adSU_mul, inv_mul_cancel, adSU_one, real_inner_comm]

theorem expSU_add_smul (c d : ℝ) (X : Lie N) : expSU ((c + d) • X) = expSU (c • X) * expSU (d • X) := by
  apply Subtype.ext
  change NormedSpace.exp (((c + d) • X).mat) = NormedSpace.exp ((c • X).mat) * NormedSpace.exp ((d • X).mat)
  rw [YMFlow.Lib.SUChart.mat_smul, YMFlow.Lib.SUChart.mat_smul, YMFlow.Lib.SUChart.mat_smul, add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl X.mat).smul_left c).smul_right d)

/-- `f(s) = Ad(exp(sX))` in the basis. -/
def adExp (X : Lie N) (s : ℝ) : LieEnd N := adSUMat (expSU (s • X))

theorem adExp_add (X : Lie N) (c d : ℝ) : adExp X (c + d) = adExp X c * adExp X d := by
  simp only [adExp, expSU_add_smul, adSUMat_mul]

theorem hasDerivAt_adSUMat_Scaling (X : Lie N) (α γ : LieIdx N) :
    HasDerivAt (fun s : ℝ => adSUMat (expSU (s • X)) α γ) (adMat X α γ) 0 := by
  have hf := (YMFlow.Lib.SUChart.Colour.differentiableAt_adSU X (lieBasis N γ)).hasDerivAt
  have h := HasDerivAt.inner ℝ (hasDerivAt_const (0 : ℝ) (lieBasis N α)) hf
  simp only [inner_zero_left, add_zero] at h
  exact h

/-- **`CommCentraliser` gives `CommColourX`.** -/
theorem commColourX_of_commCentraliser {S S' : Type} {X : Lie N} {F : TKer N S S'}
    (h : F.CommCentraliser X) : F.CommColourX X := by
  intro n s s'
  funext α β
  have hE : ∀ r : ℝ, adSUMat (expSU (r • X)) * F n s s' = F n s s' * adSUMat (expSU (r • X)) :=
    fun r => h _ (adSU_expSU_self r X) n s s'
  have hL : HasDerivAt (fun r : ℝ => (adSUMat (expSU (r • X)) * F n s s') α β) ((adMat X * F n s s') α β) 0 := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun γ _ => (YMFlow.Lib.SUChart.hasDerivAt_adSUMat_Scaling X α γ).mul_const _
  have hR : HasDerivAt (fun r : ℝ => (F n s s' * adSUMat (expSU (r • X))) α β) ((F n s s' * adMat X) α β) 0 := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun γ _ => (YMFlow.Lib.SUChart.hasDerivAt_adSUMat_Scaling X γ β).const_mul _
  have hfun : (fun r : ℝ => (adSUMat (expSU (r • X)) * F n s s') α β) =
      fun r : ℝ => (F n s s' * adSUMat (expSU (r • X))) α β := by
    funext r
    rw [hE r]
  rw [hfun] at hL
  exact hL.unique hR

theorem br_mat (X Z : Lie N) : (br X Z).mat = X.mat * Z.mat - Z.mat * X.mat := skewL_of_mem (YMFlow.Lib.SUChart.comm_mem X Z)

/-- `[X, ·]` as a linear map. -/
def brLin (X : Lie N) : Lie N →ₗ[ℝ] Lie N where
  toFun := br X
  map_add' Z Z' := lie_ext (by
    rw [YMFlow.Lib.SUChart.lie_mat_add, br_mat, br_mat, br_mat, YMFlow.Lib.SUChart.lie_mat_add, Matrix.mul_add, Matrix.add_mul]; abel)
  map_smul' r Z := lie_ext (by
    rw [RingHom.id_apply, mat_smul, br_mat, br_mat, mat_smul, Matrix.mul_smul, Matrix.smul_mul, smul_sub])

/-- The curve `r ↦ Ad(exp(rX))Z` as a matrix. -/
theorem adSU_expSU_mat (X Z : Lie N) (r : ℝ) :
    (adSU (expSU (r • X)) Z).mat = NormedSpace.exp (r • X.mat) * Z.mat * NormedSpace.exp (r • -X.mat) := by
  rw [adSU_mat, expSU_smul_mat, star_exp_smul]

theorem hasDerivAt_adSU_expSU (X Z : Lie N) (r : ℝ) :
    HasDerivAt (fun s : ℝ => adSU (expSU (s • X)) Z) (br X (adSU (expSU (r • X)) Z)) r := by
  have e : (fun s : ℝ => adSU (expSU (s • X)) Z) =
      fun s => skewL N (NormedSpace.exp (s • X.mat) * Z.mat * NormedSpace.exp (s • (-X.mat))) := by
    funext s
    rw [← skewL_matL (adSU (expSU (s • X)) Z), YMFlow.Lib.SUChart.iota_apply, adSU_expSU_mat]
  rw [e]
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) X.mat r
  have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X.mat) r
  have h3 := (h1.mul_const Z.mat).mul h2
  have h4 := (skewL N).hasFDerivAt.comp_hasDerivAt r h3
  refine h4.congr_deriv ?_
  show skewL N _ = skewL N _
  rw [adSU_expSU_mat]
  congr 1
  symm
  have key : ∀ (E E' Y W : Mat N), Y * E = E * Y →
      Y * (E * W * E') - E * W * E' * Y = E * Y * W * E' + E * W * (E' * -Y) := by
    intro E E' Y W h
    rw [show E * Y = Y * E from h.symm]
    noncomm_ring
  exact key _ _ _ _ ((Commute.refl X.mat).smul_right r).exp_right.eq

theorem inner_br (X Y Z : Lie N) : inner ℝ Y (br X Z) = -inner ℝ (br X Y) Z := by
  rw [inner_eq_lieInner, inner_eq_lieInner]
  unfold lieInner
  rw [br_mat, br_mat, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub]
  have h1 : (Y.mat * (Z.mat * X.mat)).trace = (X.mat * Y.mat * Z.mat).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have h2 : (Y.mat * (X.mat * Z.mat)).trace = (Y.mat * X.mat * Z.mat).trace := by rw [Matrix.mul_assoc]
  have h3 : (X.mat * Y.mat * Z.mat).trace = (X.mat * (Y.mat * Z.mat)).trace := by rw [Matrix.mul_assoc]
  rw [h1, h2, h3, Complex.sub_re, Complex.sub_re]
  ring

theorem hasDerivAt_adExp (X : Lie N) (c : ℝ) (α β : LieIdx N) :
    HasDerivAt (fun s => adExp X s α β) ((adExp X c * adMat X) α β) c := by
  have e : (fun s => adExp X s α β) = fun s => ∑ γ, adExp X c α γ * adExp X (s - c) γ β := by
    funext s
    rw [← Matrix.mul_apply, ← adExp_add, add_sub_cancel]
  rw [e, Matrix.mul_apply]
  refine HasDerivAt.fun_sum fun γ _ => HasDerivAt.const_mul _ ?_
  have h0 : HasDerivAt (fun s : ℝ => adSUMat (expSU (s • X)) γ β) (adMat X γ β) (c - c) := by
    simpa using YMFlow.Lib.SUChart.hasDerivAt_adSUMat_Scaling X γ β
  have h := HasDerivAt.comp (h := fun s : ℝ => s - c) c h0 ((hasDerivAt_id' c).sub_const c)
  simpa [Function.comp_def, adExp] using h

theorem adLie_eq (X Z : Lie N) : adLie X Z = br X Z := by
  unfold adLie
  rw [(hasDerivAt_adSU_expSU X Z 0).deriv, YMFlow.Lib.SUChart.expSU_smul_zero, adSU_one]

theorem adMat_eq (X : Lie N) : adMat X = matOf (brLin X) := by
  ext α β
  simp only [adMat, matOf, adLie_eq]
  rfl

theorem matAct_adMat (X Z : Lie N) : matAct (adMat X) Z = br X Z := by
  rw [adMat_eq, matAct_matOf]; rfl

theorem expSU_neg_smul (c : ℝ) (X : Lie N) : (expSU (c • X))⁻¹ = expSU ((-c) • X) := by
  rw [inv_eq_iff_mul_eq_one, ← expSU_add_smul, add_neg_cancel, YMFlow.Lib.SUChart.expSU_smul_zero]

theorem inner_basis_matAct_basis (M : LieEnd N) (α β : LieIdx N) :
    inner ℝ (lieBasis N α) (matAct M (lieBasis N β)) = M α β := by
  rw [inner_basis_matAct]
  simp only [YMFlow.Lib.SUChart.Colour.inner_basis, mul_ite, mul_one, mul_zero]
  simp

theorem matAct_ext {M M' : LieEnd N} (h : ∀ Y, matAct M Y = matAct M' Y) : M = M' := by
  ext α β
  have := congrArg (fun Y => inner ℝ (lieBasis N α) Y) (h (lieBasis N β))
  simpa only [inner_basis_matAct_basis] using this

theorem adSUMat_one : adSUMat (1 : SU N) = 1 := by
  funext α β
  simp only [adSUMat, adSU_one, YMFlow.Lib.SUChart.Colour.inner_basis, Matrix.one_apply]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

variable {N : ℕ} {S S' S'' S''' : Type}

theorem adj_mul_Kernels (F : TKer N S S') (G : TKer N S' S'') : (F.mul G).adj = G.adj.mul F.adj := by
  funext n s'' s
  show (F.mul G n s s'').transpose = _
  unfold TKer.mul TKer.adj
  rw [Matrix.transpose_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [add_comm (a : ℕ) b]
  split_ifs
  · rw [Matrix.transpose_tsum]
    exact tsum_congr fun s' => Matrix.transpose_mul _ _
  · exact Matrix.transpose_zero

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix Topology
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

/-- `logSeries (1 + Y)` is the sum of `logPS` at `Y`. -/
theorem logSeries_eq_sum (Y : Matrix (Fin N) (Fin N) ℂ) :
    logSeries (1 + Y) = (logPS N).sum Y := by
  unfold logSeries
  rw [add_sub_cancel_left]
  have h := FormalMultilinearSeries.ofScalars_sum_eq (E := Matrix (Fin N) (Fin N) ℂ) logCoeff Y
  unfold FormalMultilinearSeries.ofScalarsSum at h
  unfold logPS
  rw [h]
  have hsupp : Function.support (fun m : ℕ => logCoeff m • Y ^ m) ⊆ Set.range Nat.succ := by
    intro m hm
    rcases m with _ | m
    · exact absurd (by simp [logCoeff]) hm
    · exact ⟨m, rfl⟩
  rw [← Nat.succ_injective.tsum_eq hsupp]
  refine tsum_congr fun k => ?_
  simp only [logCoeff, Nat.succ_ne_zero, if_false, Nat.succ_sub_one, Nat.cast_succ]

set_option backward.isDefEq.respectTransparency false in
/-- **The derivative of the logarithm series at `1` is the identity.** -/
theorem hasFDerivAt_logSeries :
    HasFDerivAt (𝕜 := ℝ) (logSeries : Matrix (Fin N) (Fin N) ℂ → _)
      (ContinuousLinearMap.id ℝ (Matrix (Fin N) (Fin N) ℂ)) 1 := by
  have h1 := (((logPS N).hasFPowerSeriesOnBall YMFlow.Lib.Laplace.radius_logPS_pos).hasFPowerSeriesAt).hasFDerivAt
  have hL : (continuousMultilinearCurryFin1 ℂ (Matrix (Fin N) (Fin N) ℂ) (Matrix (Fin N) (Fin N) ℂ)
      (logPS N 1)).restrictScalars ℝ = ContinuousLinearMap.id ℝ (Matrix (Fin N) (Fin N) ℂ) := by
    ext1 y
    simp [continuousMultilinearCurryFin1_apply, logPS, FormalMultilinearSeries.ofScalars, logCoeff]
  have h2 := h1.restrictScalars ℝ
  rw [hL] at h2
  have h3 : HasFDerivAt (𝕜 := ℝ) (fun V : Matrix (Fin N) (Fin N) ℂ => V - 1)
      (ContinuousLinearMap.id ℝ (Matrix (Fin N) (Fin N) ℂ)) 1 := (hasFDerivAt_id _).sub_const 1
  have h2' : HasFDerivAt (𝕜 := ℝ) (logPS N).sum (ContinuousLinearMap.id ℝ (Matrix (Fin N) (Fin N) ℂ))
      ((fun V : Matrix (Fin N) (Fin N) ℂ => V - 1) 1) := by
    simpa using h2
  have h4 := HasFDerivAt.comp (f := fun V : Matrix (Fin N) (Fin N) ℂ => V - 1) (1 : Matrix (Fin N) (Fin N) ℂ) h2' h3
  have e : (logSeries : Matrix (Fin N) (Fin N) ℂ → _) = (logPS N).sum ∘ fun V => V - 1 := by
    funext V
    rw [Function.comp_apply, ← logSeries_eq_sum, add_sub_cancel]
  rw [e]
  simpa using h4

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Filter Topology
open scoped ENNReal NNReal
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem matAct_basis (M : LieEnd N) (β : LieIdx N) : matAct M (lieBasis N β) = ∑ γ, M γ β • lieBasis N γ := by
  unfold matAct
  refine Finset.sum_congr rfl fun γ _ => ?_
  congr 1
  simp [YMFlow.Lib.SUChart.Colour.inner_basis, mul_ite, Finset.sum_ite_eq']

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ}

theorem matActL_apply (M : LieEnd N) (Y : Lie N) : YMFlow.Lib.SUChart.matActLin M Y = matAct M Y := rfl

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

theorem adSUMat_eq (g : SU N) : adSUMat g = matOf (adLin g) := rfl

theorem matAct_adSUMat (g : SU N) (Y : Lie N) : matAct (adSUMat g) Y = adSU g Y := by
  rw [adSUMat_eq, matAct_matOf]; rfl

theorem hasDerivAt_adSUMat_entry (X : Lie N) (α β : LieIdx N) (r : ℝ) :
    HasDerivAt (fun s => adSUMat (expSU (s • X)) α β) ((adMat X * adSUMat (expSU (r • X))) α β) r := by
  have h := (hasDerivAt_const r (lieBasis N α)).inner ℝ (hasDerivAt_adSU_expSU X (lieBasis N β) r)
  simp only [inner_zero_left, add_zero] at h
  refine h.congr_deriv ?_
  rw [← inner_basis_matAct_basis (adMat X * adSUMat (expSU (r • X))) α β, matAct_mul, matAct_adMat,
    matAct_adSUMat]

theorem hasDerivAt_adSUMat (X : Lie N) (r : ℝ) :
    HasDerivAt (fun s => adSUMat (expSU (s • X))) (adMat X * adSUMat (expSU (r • X))) r := by
  have h : HasDerivAt (fun s => ∑ α, ∑ β, adSUMat (expSU (s • X)) α β • Matrix.single α β (1 : ℝ))
      (∑ α, ∑ β, (adMat X * adSUMat (expSU (r • X))) α β • Matrix.single α β (1 : ℝ)) r :=
    HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => (hasDerivAt_adSUMat_entry X α β r).smul_const _
  have e : ∀ M : LieEnd N, ∑ α, ∑ β, M α β • Matrix.single α β (1 : ℝ) = M := fun M => by
    conv_rhs => rw [Matrix.matrix_eq_sum_single M]
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  simp only [e] at h
  exact h

theorem adSUMat_expSU (X : Lie N) (r : ℝ) : adSUMat (expSU (r • X)) = Ex X r := by
  set M : ℝ → LieEnd N := fun s => adSUMat (expSU (s • X))
  set G : ℝ → LieEnd N := fun s => NormedSpace.exp (s • (-adMat X)) * M s
  have hd : ∀ s, HasDerivAt G (-adMat X * NormedSpace.exp (s • (-adMat X)) * M s +
      NormedSpace.exp (s • (-adMat X)) * (adMat X * M s)) s := fun s =>
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-adMat X) s).mul (hasDerivAt_adSUMat X s)
  have hz : ∀ s, -adMat X * NormedSpace.exp (s • (-adMat X)) * M s +
      NormedSpace.exp (s • (-adMat X)) * (adMat X * M s) = 0 := by
    intro s
    have hc : Commute (adMat X) (NormedSpace.exp (s • (-adMat X))) :=
      ((Commute.refl (adMat X)).neg_right.smul_right s).exp_right
    rw [neg_mul, neg_mul, hc.eq, mul_assoc, neg_add_cancel]
  have hc : ∀ s, G s = G 0 := fun s => is_const_of_deriv_eq_zero
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv.trans (hz s)) s 0
  have h0 : G 0 = 1 := by
    simp only [G, M, zero_smul, NormedSpace.exp_zero, YMFlow.Lib.SUChart.expSU_zero', adSUMat_one, one_mul]
  have hr := hc r
  rw [h0] at hr
  have e1 : Ex X r * NormedSpace.exp (r • (-adMat X)) = 1 := by
    rw [smul_neg, ← neg_smul]; exact Ex_mul_neg X r
  calc M r = Ex X r * G r := by simp only [G, ← mul_assoc, e1, one_mul]
    _ = Ex X r := by rw [hr, mul_one]

theorem adSU_expSU_eq (X Z : Lie N) (r : ℝ) : adSU (expSU (r • X)) Z = matAct (Ex X r) Z := by
  rw [← adSUMat_expSU, matAct_adSUMat]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix
open YMFlow
variable {N : ℕ}

theorem inner_basis_D (U : SU N) (e : Link ℤ) (x : Pt ℤ) (β γ : LieIdx N) :
    inner ℝ (lieBasis N γ) (-(Pi.single x (lieBasis N β) : Pt ℤ → Lie N) e.1 +
      adSU U ((Pi.single x (lieBasis N β) : Pt ℤ → Lie N) e.tgt)) =
      ((if e.tgt = x then (1 : ℝ) else 0) • adSUMat U - (if e.1 = x then (1 : ℝ) else 0) • (1 : LieEnd N)) γ β := by
  simp only [Pi.single_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  rw [inner_add_right, inner_neg_right]
  split_ifs <;> simp_all [adSUMat, adSU_zero]
  all_goals ring

/-- `𝒟*` in transport frames. -/
def FrD (_t : ℝ) (y : Pt ℤ) (e : Link ℤ) : LieEnd N :=
  ((if e.tgt = y then (1 : ℝ) else 0) - (if e.1 = y then (1 : ℝ) else 0)) • 1

theorem commute_FrD (X : Lie N) (t : ℝ) (y : Pt ℤ) (e : Link ℤ) : Commute (FrD (N := N) t y e) (adMat X) :=
  (Commute.one_left _).smul_left _

theorem FrD_shift (t : ℝ) (u : Pt ℤ) (y : Pt ℤ) (e : Link ℤ) :
    FrD (N := N) t (ptSites.shift u y) (linkSites.shift u e) = FrD t y e := by
  simp only [FrD]
  change (((if Link.tgt (e.1 + u, e.2) = y + u then (1 : ℝ) else 0) - if e.1 + u = y + u then (1 : ℝ) else 0) • _) = _
  have h1 : Link.tgt (e.1 + u, e.2) = y + u ↔ e.tgt = y := by
    simp only [Link.tgt]
    constructor
    · intro h
      have := congrArg (· - u) h
      simp only [add_sub_cancel_right] at this
      rw [← this]
      abel
    · intro h
      rw [← h]
      abel
  have h2 : e.1 + u = y + u ↔ e.1 = y := add_left_inj u
  simp only [h1, h2]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix Topology
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- The derivative of `logSU` along a curve through `1`. -/
theorem hasDerivAt_logSU {P : ℝ → SU N} {V : Matrix (Fin N) (Fin N) ℂ}
    (hP : HasDerivAt (fun s => ((P s : SU N) : Matrix (Fin N) (Fin N) ℂ)) V 0)
    (h0 : ((P 0 : SU N) : Matrix (Fin N) (Fin N) ℂ) = 1) :
    HasDerivAt (fun s => logSU (P s)) (skewPart V) 0 := by
  have hl : HasFDerivAt (𝕜 := ℝ) (logSeries : Matrix (Fin N) (Fin N) ℂ → _)
      (ContinuousLinearMap.id ℝ (Matrix (Fin N) (Fin N) ℂ)) ((P 0 : SU N) : Matrix (Fin N) (Fin N) ℂ) := by
    rw [h0]
    exact hasFDerivAt_logSeries
  have h1 : HasDerivAt (fun s => logSeries ((P s : SU N) : Matrix (Fin N) (Fin N) ℂ)) V 0 := by
    exact hl.comp_hasDerivAt (0 : ℝ) hP
  exact (YMFlow.Lib.SUChart.skewL_F2_6 N).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1

set_option backward.isDefEq.respectTransparency false in
/-- **`𝒟_U(0)φ = -φ(x_e) + Ad(U_e)φ(x_e + e_i)`** (B:17, B:96). -/
theorem gaugeDerivD_zero (U : Field ℤ (SU N)) (φ : Pt ℤ → Lie N) (e : Link ℤ) :
    gaugeDerivD U 0 φ e = -φ e.1 + adSU (U e) (φ e.tgt) := by
  set a := (φ e.1).mat
  set c := (φ e.tgt).mat
  set u := ((U e : SU N) : Matrix (Fin N) (Fin N) ℂ)
  have hM : ∀ s : ℝ, ((gaugeAct (fun x => expSU ((-s) • φ x)) (expMul 0 U) e * (U e)⁻¹ : SU N) :
      Matrix (Fin N) (Fin N) ℂ) = NormedSpace.exp (s • -a) * u * NormedSpace.exp (s • c) * star u := by
    intro s
    have e1 : (expSU ((-s) • φ e.tgt))⁻¹ = expSU (s • φ e.tgt) := by rw [expSU_neg_smul, neg_neg]
    simp only [gaugeAct, expMul, Pi.zero_apply, e1]
    rw [Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, coe_inv_SU, YMFlow.Lib.SUChart.expSU_coe,
      YMFlow.Lib.SUChart.expSU_coe, YMFlow.Lib.SUChart.expSU_coe, YMFlow.Lib.SUChart.mat_smul, YMFlow.Lib.SUChart.mat_smul, YMFlow.Lib.SUChart.mat_zero, NormedSpace.exp_zero, Matrix.one_mul, neg_smul,
      smul_neg]
  have hE : ∀ B : Matrix (Fin N) (Fin N) ℂ, HasDerivAt (fun s : ℝ => NormedSpace.exp (s • B)) B 0 := by
    intro B
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) B (0 : ℝ)
  have hD : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • -a) * u * NormedSpace.exp (s • c) * star u)
      (-a + u * c * star u) 0 := by
    have h := ((((hE (-a)).mul_const u).mul (hE c)).mul_const (star u))
    have e : (-a * u * NormedSpace.exp ((0 : ℝ) • c) + NormedSpace.exp ((0 : ℝ) • -a) * u * c) * star u =
        -a + u * c * star u := by
      simp only [zero_smul, NormedSpace.exp_zero, Matrix.mul_one, Matrix.one_mul, Matrix.add_mul, Matrix.mul_assoc,
        YMFlow.Lib.SUChart.self_mul_star_SU, u]
    rw [e] at h
    exact h
  have hP : HasDerivAt (fun s : ℝ => ((gaugeAct (fun x => expSU ((-s) • φ x)) (expMul 0 U) e * (U e)⁻¹ : SU N) :
      Matrix (Fin N) (Fin N) ℂ)) (-a + u * c * star u) 0 := by
    simp only [hM]
    exact hD
  have h0 : ((gaugeAct (fun x => expSU ((-(0 : ℝ)) • φ x)) (expMul 0 U) e * (U e)⁻¹ : SU N) :
      Matrix (Fin N) (Fin N) ℂ) = 1 := by
    rw [hM]
    simp [u, YMFlow.Lib.SUChart.self_mul_star_SU]
  have h := hasDerivAt_logSU hP h0
  unfold gaugeDerivD
  rw [h.deriv, ← skewL_apply, map_add, map_neg, skewL_apply, skewL_apply, YMFlow.Lib.SUChart.skewPart_mat]
  congr 1
  rw [← adSU_mat, YMFlow.Lib.SUChart.skewPart_mat]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix
open YMFlow
variable {N : ℕ}

theorem eval_mul_eval {S S' S'' : Type} (F : TKer N S S') (G : TKer N S' S'') (t : ℝ) (s : S) (s' : S')
    (s'' : S'') : F.eval t s s' * G.eval t s' s'' =
      ∑ a : Fin 3, ∑ c : Fin 3, t ^ ((a : ℕ) + c) • (F a s s' * G c s' s'') := by
  simp only [TKer.eval, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, pow_add]
  exact Finset.sum_comm

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix
open YMFlow
variable {N : ℕ}
variable {S : Type}

/-- The two-term sum of `F𝒟*`-like products at the end points of `e`. -/
def endSum (F : TKer N S (Pt ℤ)) (G : TKer N (Pt ℤ) (Link ℤ)) (t : ℝ) (s : S) (e : Link ℤ) : LieEnd N :=
  F.eval t s e.1 * G.eval t e.1 e + F.eval t s e.tgt * G.eval t e.tgt e

/-- `G` vanishes away from the end points. -/
def EndSupp (G : TKer N (Pt ℤ) (Link ℤ)) : Prop := ∀ c y e, e.1 ≠ y → e.tgt ≠ y → G c y e = 0

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix
open YMFlow
variable {N : ℕ}

theorem shift_tgt (u : Pt ℤ) (e : Link ℤ) : (linkSites.shift u e).tgt = e.tgt + u := by
  change e.1 + u + unit e.2 = e.1 + unit e.2 + u
  abel

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart.AffLog

open Matrix
open YMFlow
variable {N : ℕ}

theorem mul_const' {φ : ℝ → ℝ} (h : AffLog φ) (c : ℝ) : AffLog (fun R => φ R * c) :=
  (h.const_mul c).congr fun _ _ => mul_comm _ _

theorem sum_mem {ν : Type} (s : Finset ν) {φ : ν → ℝ → ℝ} (h : ∀ i ∈ s, AffLog (φ i)) :
    AffLog (fun R => ∑ i ∈ s, φ i R) := by
  classical
  have h' : ∀ i, AffLog (fun R => if i ∈ s then φ i R else 0) := by
    intro i
    by_cases hi : i ∈ s
    · simp only [hi, if_true]
      exact h i hi
    · simp only [hi, if_false]
      exact AffLog.const 0
  refine (AffLog.sum s h').congr fun R _ => Finset.sum_congr rfl fun i hi => ?_
  simp only [hi, if_true]

end YMFlow.Lib.SUChart.AffLog

namespace YMFlow.Lib.SUChart

open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem br_add_left (X X' Z : Lie N) : br (X + X') Z = br X Z + br X' Z :=
  lie_ext (by rw [YMFlow.Lib.SUChart.lie_mat_add, br_mat, br_mat, br_mat, YMFlow.Lib.SUChart.lie_mat_add, Matrix.add_mul, Matrix.mul_add]; abel)

theorem br_smul_left (r : ℝ) (X Z : Lie N) : br (r • X) Z = r • br X Z :=
  lie_ext (by rw [mat_smul, br_mat, br_mat, mat_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped ContDiff
open YMFlow Matrix
variable {N : ℕ} {S S' S₀ : Type}

theorem adj_adj_Compositions (K : TKer N S S') : K.adj.adj = K := by
  funext n s s'
  simp [TKer.adj]

theorem adj_sub (A B : TKer N S S') : (A - B).adj = A.adj - B.adj := by
  funext n s' s
  simp [TKer.adj, Matrix.transpose_sub]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

theorem Ex_transpose (X : Lie N) (r : ℝ) : (Ex X r).transpose = Ex X (-r) := by
  rw [Ex, ← Matrix.exp_transpose, Matrix.transpose_smul, adMat_transpose, smul_neg, ← neg_smul]

theorem ex_transpose (X : Lie N) (r : ℝ) : (ex (adMat X) r)ᵀ = ex (adMat X) (-r) := by
  simp only [ex]
  rw [← Matrix.exp_transpose, Matrix.transpose_smul, adMat_transpose, smul_neg, neg_smul]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix
open YMFlow
variable {N : ℕ}

theorem tcM_transpose {ι κ : Type} (n : ℕ) (M : ℝ → Matrix ι κ ℝ) :
    YMFlow.Lib.Taylor.tcM_Scaling n (fun t => (M t)ᵀ) = (YMFlow.Lib.Taylor.tcM_Scaling n M)ᵀ := by
  funext a c
  rfl

theorem tcM_pow_smul (k m : ℕ) (M : LieEnd N) : YMFlow.Lib.Taylor.tcM_Scaling k (fun t : ℝ => t ^ m • M) = if k = m then M else 0 := by
  funext a c
  simp only [YMFlow.Lib.Taylor.tcM_Scaling, Matrix.smul_apply, smul_eq_mul, YMFlow.Lib.Taylor.taylorCoeff_pow_mul]
  split_ifs <;> rfl

end YMFlow.Lib.SUChart
