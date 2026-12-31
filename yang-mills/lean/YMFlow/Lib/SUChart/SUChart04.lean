module

public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Normed.Group.Tannery
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Paper.Defs.AppBInt
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.Misc.Misc12
public import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07

/-!
# YMFlow.Lib.SUChart.SUChart04

Library subject `SUChart`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.HSForm.Chart`
- `YMFlow.M2.Proofs.HeatOps.Deg`
- `YMFlow.M2.Proofs.Image.Basic`
- `YMFlow.M2.Proofs.Localisation.Vanish`
- `YMFlow.M2.Proofs.Actions.Log`
- `YMFlow.M2.Proofs.HSForm.Calc`
- `YMFlow.M2.Proofs.CovOps.Ad`
- `YMFlow.M2.Proofs.HSForm.Connect`
- `YMFlow.M3.Proofs.Colour.Fierz`
- `YMFlow.M3.Proofs.Colour.Lie`
- `YMFlow.M2.Proofs.HSForm.Frame`
- `YMFlow.M3.Proofs.Colour.Killing`
- `YMFlow.M2.Proofs.Slope.Cp.ColLie`
- `YMFlow.M2.Proofs.GraphsTorus.Lin`
- `YMFlow.M2.Proofs.Slope.Cp.ColCoord`
- `YMFlow.M3.Proofs.Colour.Coord`
- `YMFlow.M2.Proofs.FieldDensity.Gauge`
- `YMFlow.M2.Proofs.Actions.Lin`
- `YMFlow.M2.Proofs.Covariant.Part1`
- `YMFlow.M2.Proofs.Covariant.InvTI`
- `YMFlow.M2.Proofs.CriticalField.QQ`
- `YMFlow.M2.Proofs.Covariant.RAlg`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.SUChart

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ}

theorem mat_injective : Function.Injective (Lie.mat : Lie N → Mat N) := fun _ _ h => Subtype.ext h

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ}
variable {ι : Type}

/-- The field `U` as a family of matrices. -/
def cf (U : ι → SU N) : ι → Mat N := fun e => ((U e : SU N) : Mat N)

theorem continuous_cf : Continuous (cf : (ι → SU N) → ι → Mat N) :=
  continuous_pi fun e => continuous_subtype_val.comp (continuous_apply e)

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open YMFlow YMFlow.M2
variable {N : ℕ}

/-- The invariant of a nonzero kernel `U_{j,k,d}`. -/
def DegInv (j k d : ℕ) : Prop := d ≤ j + 2 ∧ d + 2 * k ≤ 3 * j ∧ (j + 2 - d) % 2 = 0

theorem trace_zero {Fi Co : Type} (Γ : Fi → Fi → ℝ) {d : ℕ} : MKern.trace Γ (0 : MKern Fi Co N (d + 2)) = 0 := by
  funext s
  simp [MKern.trace]

theorem join_zero_left {Fi Co : Type} (Γ : Fi → Fi → ℝ) {p p' d : ℕ} (h : p + p' = d)
    (G : MKern Fi Co N (p' + 1)) : MKern.join Γ h (0 : MKern Fi Co N (p + 1)) G = 0 := by
  funext s
  simp [MKern.join, joinTerm]

theorem join_zero_right {Fi Co : Type} (Γ : Fi → Fi → ℝ) {p p' d : ℕ} (h : p + p' = d)
    (F : MKern Fi Co N (p + 1)) : MKern.join Γ h F (0 : MKern Fi Co N (p' + 1)) = 0 := by
  funext s
  simp [MKern.join, joinTerm]

theorem deg_step {Fi Co : Type} (Γ : Fi → Fi → ℝ) (Y : ℕ → (d : ℕ) → MKern Fi Co N d) (hY : HeatSeedDeg Y)
    (j : ℕ) (hj : 1 ≤ j)
    (IH : ∀ i < j, 1 ≤ i → ∀ k d, 1 ≤ d → ¬ DegInv i k d → heatU Γ Y i k d = 0) :
    ∀ k d, 1 ≤ d → ¬ DegInv j k d → heatStep Γ Y j (fun i _ => heatU Γ Y i) k d = 0 := by
  intro k
  induction k with
  | zero =>
    intro d hd hn
    simp only [heatStep, show d ≠ 0 by omega, if_false]
    have hY0 : Y j d = 0 := by
      refine hY j hj d ?_
      by_contra hc
      exact hn ⟨by omega, by omega, by omega⟩
    rw [hY0, YMFlow.Lib.Misc.sym_zero]
  | succ k ihk =>
    intro d hd hn
    have hU : heatStep Γ Y j (fun i _ => heatU Γ Y i) k (d + 2) = 0 :=
      ihk (d + 2) (by omega) fun ⟨h1, h2, h3⟩ => hn ⟨by omega, by omega, by omega⟩
    have hQ : heatQuad Γ j (fun i _ => heatU Γ Y i) k d = 0 := by
      funext s
      simp only [heatQuad, Pi.zero_apply]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun p _ => ?_
      split_ifs with hi
      · have ha := a.2
        have hp := p.2
        by_cases h1 : DegInv (i : ℕ) a (p + 1)
        · have h2 : ¬ DegInv (j - i) (k - a) (d - p + 1) := fun h2 => by
            obtain ⟨a1, a2, a3⟩ := h1
            obtain ⟨b1, b2, b3⟩ := h2
            exact hn ⟨by omega, by omega, by omega⟩
          rw [IH (j - i) (by omega) (by omega) (k - a) (d - p + 1) (by omega) h2]
          simp [MKern.bilin, join_zero_right, YMFlow.Lib.Misc.sym_zero]
        · rw [IH i i.2 hi a (p + 1) (by omega) h1]
          simp [MKern.bilin, join_zero_left, YMFlow.Lib.Misc.sym_zero]
      · rfl
    funext s
    simp only [heatStep, show d ≠ 0 by omega, if_false, MKern.lap, hU, trace_zero, hQ, Pi.zero_apply]
    ring

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open YMFlow
variable {N : ℕ}

/-- The gauge transformation `z ↦ E(a z₁ + c)`. -/
def gaugeG (X : Lie N) (a c : ℝ) : Gauge ℤ N := fun z => expSU ((a * (z 1 : ℝ) + c) • X)

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}
variable {β : ℝ} (R : WeaklyLocal N β)

theorem norm_lieBasis (a : LieIdx N) : ‖lieBasis N a‖ = 1 := (lieBasis N).orthonormal.1 a

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open YMFlow
variable {N : ℕ}

theorem expSU_commute (X : Lie N) (a b : ℝ) :
    Commute (expSU (a • X)) (expSU (b • X)) := by
  unfold Commute SemiconjBy
  rw [YMFlow.Lib.SUChart.expSU_mul_smul, YMFlow.Lib.SUChart.expSU_mul_smul, add_comm]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ}
variable {ι : Type}

theorem expMul_zero (U : ι → SU N) : HS.expMul (0 : ι → Lie N) U = U := by
  funext e
  apply Subtype.ext
  show NormedSpace.exp (0 : Lie N).mat * _ = _
  rw [mat_zero, NormedSpace.exp_zero, one_mul]

/-- The group property along a one-parameter curve: `e^{(s+t)v}U = e^{sv}(e^{tv}U)`. -/
theorem expMul_add_smul (v : ι → Lie N) (s t : ℝ) (U : ι → SU N) :
    HS.expMul ((s + t) • v) U = HS.expMul (s • v) (HS.expMul (t • v) U) := by
  funext e
  apply Subtype.ext
  show NormedSpace.exp ((s + t) • v e).mat * _ =
    NormedSpace.exp (s • v e).mat * (NormedSpace.exp (t • v e).mat * _)
  rw [mat_smul, mat_smul, mat_smul, add_smul, ← mul_assoc]
  congr 1
  exact NormedSpace.exp_add_of_commute (((Commute.refl (v e).mat).smul_left s).smul_right t)

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix Filter Topology NormedSpace
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

/-- The coefficients of `log(1 + Y) = Σ_{m ≥ 1} (-1)^{m-1} Y^m / m`. -/
noncomputable def logCoeff (m : ℕ) : ℂ := if m = 0 then 0 else (-1 : ℂ) ^ (m - 1) / (m : ℂ)

/-- The power series of `log(1 + Y)`. -/
noncomputable def logPS (N : ℕ) :
    FormalMultilinearSeries ℂ (Matrix (Fin N) (Fin N) ℂ) (Matrix (Fin N) (Fin N) ℂ) :=
  FormalMultilinearSeries.ofScalars (Matrix (Fin N) (Fin N) ℂ) logCoeff

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The bracket of the Lie algebra, `[X, Y] = XY - YX`. -/
def br_HSForm (X Y : Lie N) : Lie N :=
  ⟨X.mat * Y.mat - Y.mat * X.mat, by
    have hX : star X.mat = -X.mat := X.2.1
    have hY : star Y.mat = -Y.mat := Y.2.1
    refine ⟨?_, ?_⟩
    · rw [star_sub, star_mul, star_mul, hX, hY]
      simp only [neg_mul_neg]
      abel
    · rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]⟩

theorem br_mat_HSForm (X Y : Lie N) : (YMFlow.Lib.SUChart.br_HSForm X Y).mat = X.mat * Y.mat - Y.mat * X.mat := rfl

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

theorem inner_brk (X U V : Lie N) : inner ℝ U (YMFlow.Lib.SUChart.br_HSForm X V) = -inner ℝ (YMFlow.Lib.SUChart.br_HSForm X U) V := by
  simp only [YMFlow.Lib.Misc.inner_eq, YMFlow.Lib.SUChart.br_mat_HSForm, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
  have h1 : (U.mat * (X.mat * V.mat)).trace = (U.mat * X.mat * V.mat).trace := by
    rw [Matrix.mul_assoc]
  have h2 : (U.mat * (V.mat * X.mat)).trace = (X.mat * U.mat * V.mat).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [h1, h2]
  simp only [Complex.sub_re]
  ring

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Complex
open YMFlow
variable {N : ℕ}
open scoped Matrix.Norms.L2Operator
attribute [local instance] YMFlow.Lib.Misc.instCStarMat

theorem exists_skew_exp (u : Matrix (Fin N) (Fin N) ℂ)
    (hu : u ∈ unitary (Matrix (Fin N) (Fin N) ℂ)) :
    ∃ B : Matrix (Fin N) (Fin N) ℂ, star B = -B ∧ NormedSpace.exp B = u := by
  have hc : ContinuousOn arg (spectrum ℂ u) := (Matrix.finite_spectrum u).continuousOn _
  haveI := isStarNormal_of_mem_unitary hu
  refine ⟨I • cfc (arg · : ℂ → ℂ) u, ?_, ?_⟩
  · have hsa : IsSelfAdjoint (cfc (arg · : ℂ → ℂ) u) := IsSelfAdjoint.cfc_arg u
    rw [star_smul, hsa.star_eq]
    simp
  · rw [← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ), ← cfc_comp_smul .., ← cfc_comp' ..]
    conv_rhs => rw [← cfc_id' ℂ u]
    refine cfc_congr fun y hy => ?_
    have : I * y.arg = log y :=
      Complex.ext (by simp [log_re, spectrum.norm_eq_one_of_unitary hu hy]) (by simp [log_im])
    have hy0 : y ≠ 0 := by
      intro h
      have h1 := spectrum.norm_eq_one_of_unitary hu hy
      rw [h, norm_zero] at h1
      exact zero_ne_one h1
    simpa [← exp_eq_exp_ℂ, this] using exp_log hy0

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix
open YMFlow
variable {N : ℕ}

/-- The defect of the completeness relation. -/
def defect (N : ℕ) (P Q : Mat N) : ℂ :=
  ∑ β, (YMFlow.Lib.OneStep.ub N β * P).trace * (YMFlow.Lib.OneStep.ub N β * Q).trace - (P.trace * Q.trace - (N : ℂ) * (P * Q).trace)

theorem defect_add (P Q Q' : Mat N) : defect N P (Q + Q') = defect N P Q + defect N P Q' := by
  simp only [defect, Matrix.trace_add, mul_add, Finset.sum_add_distrib]
  ring

theorem defect_smul (P Q : Mat N) (c : ℂ) : defect N P (c • Q) = c * defect N P Q := by
  simp only [defect, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum, mul_sub]
  refine congrArg₂ _ (Finset.sum_congr rfl fun _ _ => by ring) (by ring)

theorem trace_single' (j i : Fin N) :
    (single j i (1 : ℂ)).trace = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp [Matrix.trace_single_eq_same]
  · simp [Matrix.trace_single_eq_of_ne _ _ _ (Ne.symm h), h]

theorem trace_four (U A U' B : Mat N) :
    (U * A * U' * B).trace = ∑ i, ∑ l, ∑ k, ∑ j, U i j * A j k * U' k l * B l i := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ}

theorem mat_sum {α : Type*} (s : Finset α) (f : α → Lie N) :
    (∑ i ∈ s, f i).mat = ∑ i ∈ s, (f i).mat := map_sum (YMFlow.Lib.SUChart.iota N) f s

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

/-- A continuous linear left inverse of `Lie.mat` (copied from Scaling/Colour.lean). -/
theorem exists_projS (N : ℕ) : ∃ π : Mat N →L[ℝ] Lie N, ∀ Y : Lie N, π Y.mat = Y := by
  have hinj : Function.Injective (YMFlow.Lib.SUChart.iota N).toLinearMap := by
    intro X Y h
    exact Subtype.ext h
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (YMFlow.Lib.SUChart.iota N).toLinearMap
    (LinearMap.ker_eq_bot.2 hinj)
  refine ⟨LinearMap.toContinuousLinearMap g, fun Y => ?_⟩
  exact congrArg (fun L => L Y) hg

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix
open YMFlow
variable {N : ℕ}

theorem sum_inner_smul_mat (Z : Lie N) :
    ∑ β, (inner ℝ (lieBasis N β) Z : ℝ) • YMFlow.Lib.OneStep.ub N β = Z.mat := by
  have h := congrArg (YMFlow.Lib.SUChart.iota N) ((lieBasis N).sum_repr' Z)
  rw [map_sum] at h
  simpa only [map_smul, YMFlow.Lib.SUChart.iota_apply] using h

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped Matrix.Norms.Frobenius ComplexConjugate
open Matrix
open YMFlow
variable {N : ℕ}

theorem lie_trace (X : Lie N) : X.mat.trace = 0 := X.2.2

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix
open YMFlow
variable {N : ℕ}

theorem defect_one (P : Mat N) : defect N P 1 = 0 := by
  simp only [defect, Matrix.mul_one, YMFlow.Lib.SUChart.lie_trace, mul_zero, Finset.sum_const_zero, Matrix.trace_one,
    Fintype.card_fin]
  ring

theorem trace_bracket_sq (Y Y' U : Mat N) :
    ((Y * U - U * Y) * (Y' * U - U * Y')).trace =
      (U * Y' * U * Y).trace + (U * Y * U * Y').trace - (U * 1 * U * (Y' * Y)).trace -
        (U * 1 * U * (Y * Y')).trace := by
  have h1 : (Y * U * (Y' * U)).trace = (U * Y' * U * Y).trace := by
    rw [show Y * U * (Y' * U) = Y * (U * Y' * U) by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  have h2 : (Y * U * (U * Y')).trace = (U * 1 * U * (Y' * Y)).trace := by
    rw [show Y * U * (U * Y') = Y * (U * U * Y') by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.mul_one, Matrix.mul_assoc]
  have h3 : (U * Y * (Y' * U)).trace = (U * 1 * U * (Y * Y')).trace := by
    rw [show U * Y * (Y' * U) = (U * Y * Y') * U by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.mul_one, Matrix.mul_assoc]
  have h4 : (U * Y * (U * Y')).trace = (U * Y * U * Y').trace := by simp only [Matrix.mul_assoc]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, h1, h2, h3, h4]
  ring

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

theorem comm_mem (X Y : Lie N) : X.mat * Y.mat - Y.mat * X.mat ∈ lieSub N := by
  refine ⟨?_, ?_⟩
  · rw [star_sub, star_mul, star_mul, YMFlow.Lib.SUChart.lie_star, YMFlow.Lib.SUChart.lie_star]
    simp only [neg_mul_neg]
    abel
  · rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

theorem star_exp_smul (X : Lie N) (s : ℝ) :
    star (NormedSpace.exp (s • X.mat)) = NormedSpace.exp (s • -X.mat) := by
  rw [Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, ← Matrix.star_eq_conjTranspose, star_smul,
    YMFlow.Lib.SUChart.lie_star, star_trivial]

theorem adSU_expSU_mat_Colour (s : ℝ) (X Y : Lie N) :
    (adSU (expSU (s • X)) Y).mat =
      NormedSpace.exp (s • X.mat) * Y.mat * NormedSpace.exp (s • -X.mat) := by
  rw [← star_exp_smul]; rfl

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart.Colour

open Matrix
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

/-- Copied from Scaling/Colour.lean. -/
theorem differentiableAt_adSU (X Y : Lie N) :
    DifferentiableAt ℝ (fun s : ℝ => adSU (expSU (s • X)) Y) 0 := by
  obtain ⟨π, hπ⟩ := exists_projS N
  have h1 : ∀ A : Mat N, ContDiff ℝ 1 (fun s : ℝ => NormedSpace.exp (s • A)) := fun A =>
    YMFlow.Lib.SUChart.contDiff_exp_mat.comp (contDiff_id.smul contDiff_const)
  have h3 : ContDiff ℝ 1 (fun s : ℝ => (adSU (expSU (s • X)) Y).mat) := by
    simp only [YMFlow.Lib.SUChart.adSU_expSU_mat_Colour]
    exact ((h1 _).mul contDiff_const).mul (h1 _)
  have h4 : (fun s : ℝ => adSU (expSU (s • X)) Y) = fun s => π (adSU (expSU (s • X)) Y).mat := by
    funext s
    rw [hπ]
  rw [h4]
  exact (π.contDiff.comp h3).differentiable one_ne_zero 0

end YMFlow.Lib.SUChart.Colour

namespace YMFlow.Lib.SUChart

open Matrix
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

/-- **The bracket is the commutator.** -/
theorem adLie_mat (X Y : Lie N) : (adLie X Y).mat = X.mat * Y.mat - Y.mat * X.mat := by
  have hf := (YMFlow.Lib.SUChart.Colour.differentiableAt_adSU X Y).hasDerivAt
  have h1 := (YMFlow.Lib.SUChart.iota N).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hf
  have e1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) X.mat (0 : ℝ)
  have e2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X.mat) (0 : ℝ)
  have h2 := (e1.mul_const Y.mat).mul e2
  have hfun : (YMFlow.Lib.SUChart.iota N) ∘ (fun s : ℝ => adSU (expSU (s • X)) Y) =
      fun s => NormedSpace.exp (s • X.mat) * Y.mat * NormedSpace.exp (s • -X.mat) := by
    funext s
    simp only [Function.comp_apply, YMFlow.Lib.SUChart.iota_apply, YMFlow.Lib.SUChart.adSU_expSU_mat_Colour]
  rw [hfun] at h1
  have := h1.unique h2
  rw [adLie, ← YMFlow.Lib.SUChart.iota_apply]
  refine this.trans ?_
  simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one, Matrix.mul_neg]
  abel

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix
open YMFlow
variable {N : ℕ}

theorem trace_mul_conj (Y Z : Lie N) : star ((Y.mat * Z.mat).trace) = (Y.mat * Z.mat).trace := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, ← Matrix.star_eq_conjTranspose,
    ← Matrix.star_eq_conjTranspose, YMFlow.Lib.SUChart.lie_star, YMFlow.Lib.SUChart.lie_star, neg_mul_neg, Matrix.trace_mul_comm]

/-- `tr(YZ) = -N⟨Y,Z⟩` in `ℂ`. -/
theorem trace_mul_eq_inner (hN : N ≠ 0) (Y Z : Lie N) :
    (Y.mat * Z.mat).trace = -((N : ℂ) * (inner ℝ Y Z : ℝ)) := by
  have him : ((Y.mat * Z.mat).trace).im = 0 := Complex.conj_eq_iff_im.mp (trace_mul_conj Y Z)
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  apply Complex.ext
  · simp only [YMFlow.Lib.Misc.inner_eq, Complex.neg_re, Complex.mul_re, Complex.natCast_re, Complex.ofReal_re,
      Complex.natCast_im, Complex.ofReal_im, mul_zero, sub_zero]
    field_simp
  · simp [him]

theorem defect_lie (hN : N ≠ 0) (P : Mat N) (Z : Lie N) : defect N P Z.mat = 0 := by
  have h1 : ∑ β, (YMFlow.Lib.OneStep.ub N β * P).trace * (YMFlow.Lib.OneStep.ub N β * Z.mat).trace = -(N : ℂ) * (Z.mat * P).trace := by
    simp only [YMFlow.Lib.OneStep.ub, trace_mul_eq_inner hN]
    conv_rhs => rw [← sum_inner_smul_mat Z]
    rw [Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul]
    ring
  rw [defect, h1, YMFlow.Lib.SUChart.lie_trace, Matrix.trace_mul_comm P]
  ring

theorem defect_skew (hN : N ≠ 0) (P S : Mat N) (hS : star S = -S) : defect N P S = 0 := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have htr : star S.trace = -S.trace := by
    rw [← Matrix.trace_conjTranspose, ← Matrix.star_eq_conjTranspose, hS, Matrix.trace_neg]
  have hmem : S - (S.trace / N) • (1 : Mat N) ∈ lieSub N := by
    refine ⟨?_, ?_⟩
    · rw [star_sub, star_smul, star_one, hS, star_div₀, htr, star_natCast, neg_div, neg_smul, sub_neg_eq_add,
        neg_sub, neg_add_eq_sub]
    · rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
        div_mul_cancel₀ _ hNc, sub_self]
  let Z : Lie N := ⟨_, hmem⟩
  have hS' : S = Z.mat + (S.trace / N) • (1 : Mat N) := by
    show S = S - (S.trace / N) • (1 : Mat N) + (S.trace / N) • (1 : Mat N)
    abel
  rw [hS', defect_add, defect_smul, defect_lie hN, defect_one, mul_zero, add_zero]

/-- **The completeness relation** of the orthonormal basis `lieBasis`. -/
theorem fierz (hN : N ≠ 0) (P Q : Mat N) :
    ∑ β, (YMFlow.Lib.OneStep.ub N β * P).trace * (YMFlow.Lib.OneStep.ub N β * Q).trace = P.trace * Q.trace - (N : ℂ) * (P * Q).trace := by
  let S1 : Mat N := (1 / 2 : ℂ) • (Q - star Q)
  let S2 : Mat N := (-Complex.I / 2) • (Q + star Q)
  have h1 : star S1 = -S1 := by
    simp only [S1, star_smul, star_sub, star_star, star_div₀, star_one, star_ofNat]
    rw [← smul_neg, neg_sub]
  have h2 : star S2 = -S2 := by
    simp only [S2, star_smul, star_add, star_star, star_div₀, star_neg, Complex.star_def, Complex.conj_I,
      star_ofNat]
    rw [add_comm (star Q), ← neg_smul, neg_div]
  have hQ : Q = S1 + Complex.I • S2 := by
    simp only [S1, S2, smul_smul, smul_sub, smul_add]
    have : Complex.I * (-Complex.I / 2) = 1 / 2 := by
      rw [mul_div_assoc', mul_neg, Complex.I_mul_I, neg_neg]
    rw [this]
    module
  have := defect_add P S1 (Complex.I • S2)
  rw [defect_skew hN P S1 h1, defect_smul, defect_skew hN P S2 h2, mul_zero, add_zero, ← hQ] at this
  rw [defect, sub_eq_zero] at this
  exact this

/-- The completeness relation in entries. -/
theorem fierz_entry (hN : N ≠ 0) (i j k l : Fin N) :
    ∑ β, YMFlow.Lib.OneStep.ub N β i j * YMFlow.Lib.OneStep.ub N β k l =
      (if i = j then 1 else 0) * (if k = l then 1 else 0) - (N : ℂ) * ((if i = l then 1 else 0) *
        (if j = k then 1 else 0)) := by
  have h := fierz hN (single j i 1) (single l k 1)
  simp only [Matrix.trace_mul_single, MulOpposite.op_one, one_smul] at h
  rw [h, trace_single', trace_single', Matrix.single_apply]
  split_ifs <;> simp_all

/-- `Σ_β tr(u_β A u_β B) = tr(AB) - N trA trB`. -/
theorem sum_trace_uAuB (hN : N ≠ 0) (A B : Mat N) :
    ∑ β, (YMFlow.Lib.OneStep.ub N β * A * YMFlow.Lib.OneStep.ub N β * B).trace = (A * B).trace - (N : ℂ) * (A.trace * B.trace) := by
  simp only [trace_four]
  have e : ∀ i l k j, ∑ β, YMFlow.Lib.OneStep.ub N β i j * A j k * YMFlow.Lib.OneStep.ub N β k l * B l i =
      (∑ β, YMFlow.Lib.OneStep.ub N β i j * YMFlow.Lib.OneStep.ub N β k l) * (A j k * B l i) := by
    intro i l k j
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (LieIdx N))) (t := (Finset.univ : Finset (Fin N)))]
  simp only [e, fierz_entry hN, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const_zero]

/-- **The Killing form**: `Σ_β ⟨[Y,u_β],[Y',u_β]⟩ = 2N²⟨Y,Y'⟩`. -/
theorem killing (hN : N ≠ 0) (Y Y' : Lie N) :
    ∑ β, inner ℝ (adLie Y (lieBasis N β)) (adLie Y' (lieBasis N β)) = 2 * (N : ℝ) ^ 2 * inner ℝ Y Y' := by
  have hsum : ∑ β, ((adLie Y (lieBasis N β)).mat * (adLie Y' (lieBasis N β)).mat).trace =
      ((2 * (N : ℝ) ^ 2 : ℝ) : ℂ) * (Y.mat * Y'.mat).trace := by
    simp only [adLie_mat, trace_bracket_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [sum_trace_uAuB hN, YMFlow.Lib.SUChart.lie_trace, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin,
      Matrix.trace_mul_comm Y'.mat Y.mat]
    push_cast
    ring
  simp only [YMFlow.Lib.Misc.inner_eq]
  rw [← Finset.sum_div, Finset.sum_neg_distrib, ← Complex.re_sum, hsum, Complex.re_ofReal_mul]
  ring

theorem adLie_swap (Y Y' : Lie N) : adLie Y Y' = -adLie Y' Y :=
  lie_ext (by rw [YMFlow.Lib.SUChart.lie_mat_neg, adLie_mat, adLie_mat, neg_sub])

/-- Invariance of the inner product: `⟨Y,[Y',Y'']⟩ = ⟨[Y,Y'],Y''⟩`. -/
theorem inner_adLie_assoc (Y Y' Y'' : Lie N) :
    inner ℝ Y (adLie Y' Y'') = inner ℝ (adLie Y Y') Y'' := by
  simp only [YMFlow.Lib.Misc.inner_eq, adLie_mat]
  congr 3
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub]
  congr 1
  · rw [Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

theorem inner_adLie_swap (Y Y' Y'' : Lie N) :
    inner ℝ Y (adLie Y' Y'') = -inner ℝ Y' (adLie Y Y'') := by
  rw [inner_adLie_assoc, inner_adLie_assoc, adLie_swap Y Y', inner_neg_left]

theorem jacobi (a b c : Lie N) :
    adLie a (adLie b c) - adLie b (adLie a c) + adLie c (adLie a b) = 0 :=
  lie_ext (by
    simp only [YMFlow.Lib.SUChart.lie_mat_add, YMFlow.Lib.SUChart.lie_mat_sub, adLie_mat]
    show _ = (0 : Mat N)
    noncomm_ring)

/-- The invariance of the colour tensor under `ad_X` (B:1019), as inner products. -/
theorem jacobi_inner (X a b c : Lie N) :
    inner ℝ (adLie X a) (adLie b c) - inner ℝ (adLie X b) (adLie a c) + inner ℝ (adLie X c) (adLie a b) = 0 := by
  rw [← inner_adLie_assoc, ← inner_adLie_assoc, ← inner_adLie_assoc, ← inner_sub_right, ← inner_add_right, jacobi,
    inner_zero_right]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open YMFlow
variable {N : ℕ}

theorem expSU_smul_zero (X : Lie N) : expSU ((0 : ℝ) • X) = 1 := by
  rw [zero_smul, YMFlow.Lib.SUChart.expSU_zero']

theorem expSU_inv (X : Lie N) (a : ℝ) : (expSU (a • X))⁻¹ = expSU ((-a) • X) := by
  rw [inv_eq_iff_mul_eq_one, YMFlow.Lib.SUChart.expSU_mul_smul, add_neg_cancel, expSU_smul_zero]

theorem expSU_mul_inv (X : Lie N) (a b : ℝ) :
    expSU (a • X) * (expSU (b • X))⁻¹ = expSU ((a - b) • X) := by
  rw [expSU_inv, YMFlow.Lib.SUChart.expSU_mul_smul, sub_eq_add_neg]

theorem gaugeAct_magField (X : Lie N) (s a c : ℝ) :
    gaugeAct (gaugeG X a c) (magField X s) = YMFlow.Lib.Misc.magA X s a := by
  funext e
  obtain ⟨z, j⟩ := e
  simp only [gaugeAct, gaugeG, magField, YMFlow.Lib.Misc.magA, Link.tgt]
  by_cases hj : j = 1
  · subst hj
    simp only [if_true, Pi.add_apply, YMFlow.Lib.Misc.unit_apply_self, Int.cast_add, Int.cast_one]
    rw [YMFlow.Lib.SUChart.expSU_mul_smul, expSU_mul_inv]
    congr 2
    ring
  · have h1 : (unit j : Pt ℤ) 1 = 0 := YMFlow.Lib.Misc.unit_apply_ne (Ne.symm hj)
    simp only [hj, if_false, mul_one, Pi.add_apply, h1, add_zero]
    rw [expSU_mul_inv, sub_self, expSU_smul_zero]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}
variable {Fi Co : Type}

theorem trace_sub (Γ : Fi → Fi → ℝ) {d : ℕ} {F G : MKern Fi Co N (d + 2)} (s : Fin d → MSlot Fi Co N)
    (hF : MKern.TraceSummable Γ F s) (hG : MKern.TraceSummable Γ G s) :
    MKern.trace Γ (fun u => F u - G u) s = MKern.trace Γ F s - MKern.trace Γ G s := by
  simp only [MKern.trace, mul_sub]
  exact hF.of_abs.tsum_sub hG.of_abs

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart.Colour

open YMFlow
variable {N : ℕ}

theorem inner_basis (α β : LieIdx N) :
    inner ℝ (lieBasis N α) (lieBasis N β) = if α = β then 1 else 0 :=
  orthonormal_iff_ite.mp (lieBasis N).orthonormal α β

end YMFlow.Lib.SUChart.Colour

namespace YMFlow.Lib.SUChart

open YMFlow
variable {N : ℕ}

theorem cComp_eq (α β γ : LieIdx N) :
    cComp α β γ = inner ℝ (lieBasis N α) (adLie (lieBasis N β) (lieBasis N γ)) := rfl

theorem adMat_eq_Colour (X : Lie N) (ρ α : LieIdx N) : adMat X ρ α = inner ℝ (lieBasis N ρ) (adLie X (lieBasis N α)) :=
  rfl

theorem cComp_swap12 (α β γ : LieIdx N) : cComp α γ β = -cComp α β γ := by
  rw [cComp_eq, cComp_eq, adLie_swap, inner_neg_right]

theorem cComp_swap01 (α β γ : LieIdx N) : cComp β α γ = -cComp α β γ := by
  rw [cComp_eq, cComp_eq, inner_adLie_swap]

theorem cComp_assoc (α β γ : LieIdx N) :
    cComp α β γ = inner ℝ (lieBasis N γ) (adLie (lieBasis N α) (lieBasis N β)) := by
  rw [cComp_eq, inner_adLie_assoc, real_inner_comm]

theorem adMat_anti (X : Lie N) (α ρ : LieIdx N) : adMat X α ρ = -adMat X ρ α := by
  rw [YMFlow.Lib.SUChart.adMat_eq_Colour, YMFlow.Lib.SUChart.adMat_eq_Colour, inner_adLie_assoc, adLie_swap (lieBasis N α) X, inner_neg_left,
    real_inner_comm (lieBasis N ρ)]

/-- The Killing form in coordinates. -/
theorem killing_coord (hN : N ≠ 0) (α' α : LieIdx N) :
    ∑ β, ∑ γ, cComp α' β γ * cComp α β γ = 2 * (N : ℝ) ^ 2 * if α' = α then 1 else 0 := by
  simp only [cComp_assoc, YMFlow.Lib.Misc.parseval]
  rw [← YMFlow.Lib.SUChart.Colour.inner_basis, ← killing hN]

/-- `tr(a²) = -2N²` for `‖X‖ = 1`. -/
theorem trace_adMat_sq (hN : N ≠ 0) (X : Lie N) (hX : inner ℝ X X = 1) :
    ∑ α, ∑ ρ, adMat X α ρ * adMat X ρ α = -(2 * (N : ℝ) ^ 2) := by
  have h : ∀ α, ∑ ρ, adMat X α ρ * adMat X ρ α =
      -inner ℝ (adLie X (lieBasis N α)) (adLie X (lieBasis N α)) := by
    intro α
    rw [← YMFlow.Lib.Misc.parseval, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [adMat_anti, YMFlow.Lib.SUChart.adMat_eq_Colour]
    ring
  simp only [h, Finset.sum_neg_distrib, killing hN, hX, mul_one]

/-- The invariance of `𝔠` under `ad_X` in coordinates. -/
theorem invariance_coord (X : Lie N) (α β γ : LieIdx N) :
    ∑ ρ, (adMat X ρ α * cComp ρ β γ + adMat X ρ β * cComp α ρ γ + adMat X ρ γ * cComp α β ρ) = 0 := by
  have h2 : ∀ ρ, cComp α ρ γ = -cComp ρ α γ := fun ρ => by rw [cComp_swap01]
  simp only [Finset.sum_add_distrib, h2, mul_neg, Finset.sum_neg_distrib]
  simp only [YMFlow.Lib.SUChart.adMat_eq_Colour, cComp_assoc α β, cComp_eq, YMFlow.Lib.Misc.parseval]
  rw [← jacobi_inner X (lieBasis N α) (lieBasis N β) (lieBasis N γ)]
  ring

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Filter Topology
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

set_option backward.isDefEq.respectTransparency false in
theorem hasDerivAt_expSU_smul (Y : Lie N) :
    HasDerivAt (fun z : ℝ => ((expSU (z • Y) : SU N) : Matrix (Fin N) (Fin N) ℂ)) Y.mat 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) Y.mat (0 : ℝ)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h
  exact h

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The sum of two families of local terms. -/
def addLT {c₁ c₂ : ℝ} {C₁ C₂ : ℕ → ℝ} (W₁ : LocalTerms N c₁ C₁) (W₂ : LocalTerms N c₂ C₂)
    (h₁ : ∀ j, 0 ≤ C₁ j) (h₂ : ∀ j, 0 ≤ C₂ j) : LocalTerms N (min c₁ c₂) (fun j => C₁ j + C₂ j) where
  c_pos := lt_min W₁.c_pos W₂.c_pos
  a := W₁.a + W₂.a
  dep X U U' h := by
    show W₁.a X U + W₂.a X U = W₁.a X U' + W₂.a X U'
    rw [W₁.dep X U U' h, W₂.dep X U U' h]
  smooth X U := (W₁.smooth X U).add (W₂.smooth X U)
  gauge X g U := by
    show W₁.a X _ + W₂.a X _ = W₁.a X U + W₂.a X U
    rw [W₁.gauge X g U, W₂.gauge X g U]
  summable j := by
    calc ∑' X, ENNReal.ofReal (Real.exp (min c₁ c₂ * dOrigin X)) * cNorm ((W₁.a + W₂.a) X) X j
        ≤ ∑' X, (ENNReal.ofReal (Real.exp (c₁ * dOrigin X)) * cNorm (W₁.a X) X j +
            ENNReal.ofReal (Real.exp (c₂ * dOrigin X)) * cNorm (W₂.a X) X j) := by
          refine ENNReal.tsum_le_tsum fun X => ?_
          calc ENNReal.ofReal (Real.exp (min c₁ c₂ * dOrigin X)) * cNorm ((W₁.a + W₂.a) X) X j
              ≤ ENNReal.ofReal (Real.exp (min c₁ c₂ * dOrigin X)) *
                  (cNorm (W₁.a X) X j + cNorm (W₂.a X) X j) :=
                by gcongr; exact YMFlow.Lib.OneStep.cNorm_add_le (W₁.smooth X) (W₂.smooth X) j
            _ ≤ _ := by
                rw [mul_add]
                exact add_le_add (by gcongr; exact min_le_left _ _)
                  (by gcongr; exact min_le_right _ _)
      _ = _ := ENNReal.tsum_add
      _ ≤ ENNReal.ofReal (C₁ j) + ENNReal.ofReal (C₂ j) := add_le_add (W₁.summable j) (W₂.summable j)
      _ = ENNReal.ofReal (C₁ j + C₂ j) := (ENNReal.ofReal_add (h₁ j) (h₂ j)).symm

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open YMFlow Complex
variable {ι ι' ι'' : Type}

theorem ewave_neg (k : Dir → ℝ) (z : Pt ℤ) : ewave k (-z) = (starRingEnd ℂ) (ewave k z) := by
  unfold ewave
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, kdot, Pi.neg_apply, Int.cast_neg,
    mul_neg, Finset.sum_neg_distrib]
  push_cast
  ring

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open YMFlow Complex Set MeasureTheory
variable {ι ι' : Type}

theorem star_ewave_sub (k : Dir → ℝ) (z u : Pt ℤ) :
    star (ewave k (z - u)) = star (ewave k z) * ewave k u := by
  simp only [Complex.star_def]
  rw [← ewave_neg, ← ewave_neg, show -(z - u) = -z + u by abel,
    YMFlow.Lib.Misc.ewave_add']

theorem integral_star_wave (z : Pt ℤ) :
    ∫ k in kbox, star (ewave k z) = if z = 0 then (((2 * Real.pi) ^ 4 : ℝ) : ℂ) else 0 := by
  simp_rw [Complex.star_def, ← ewave_neg]
  rw [integral_wave_box]
  simp [neg_eq_zero]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open YMFlow Complex Set MeasureTheory
variable {ι ι' : Type}
variable [Fintype ι] [DecidableEq ι]

theorem continuous_star_wave (z : Pt ℤ) : Continuous fun k => star (ewave k z) :=
  (YMFlow.Lib.Misc.continuous_wave z).star

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped Topology
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

theorem comp_injI {ι : Type} {b : ℕ} (O : KernelM ι (CellIdx b N)) (j : Fin 3) (y y' : Pt ℤ) (x : ι)
    (a' : FreeIdx b N) :
    (O.comp (injI b N j)) y y' x a' = if j = 0 then O y y' x a'.1 else 0 := by
  unfold KernelM.comp
  rw [tsum_eq_single y' fun y₂ h => by
    ext x' a''; simp [injI, Matrix.mul_apply, h]]
  rw [Matrix.mul_apply]
  by_cases hj : j = 0
  · simp [injI, hj]
  · simp [injI, hj]

theorem injIstar_comp {ι : Type} [Fintype ι] {b : ℕ} (O : KernelM (CellIdx b N) ι) (i : Fin 3) (y y' : Pt ℤ)
    (a : FreeIdx b N) (x : ι) :
    ((injIstar b N i).comp O) y y' a x = if i = 0 then O y y' a.1 x else 0 := by
  unfold KernelM.comp
  rw [tsum_eq_single y fun y₂ h => by
    ext a'' x'; simp [injIstar, TKernel.adj, injI, Matrix.mul_apply, h]]
  rw [Matrix.mul_apply]
  by_cases hi : i = 0
  · simp [injIstar, TKernel.adj, injI, hi]
  · simp [injIstar, TKernel.adj, injI, hi]

theorem mul_injI_apply {ι : Type} {b : ℕ} (M : TKernel ι (CellIdx b N)) (n : Fin 3) (y y' : Pt ℤ) (x : ι)
    (a' : FreeIdx b N) : (M.mul (injI b N)) n y y' x a' = M n y y' x a'.1 := by
  unfold TKernel.mul
  simp only [Matrix.sum_apply]
  have h : ∀ i j : Fin 3, (if (i : ℕ) + j = n then (M i).comp (injI b N j) y y' else 0) x a' =
      if (i : ℕ) + j = n then (if j = 0 then M i y y' x a'.1 else 0) else 0 := by
    intro i j
    split_ifs with h1 <;> simp [comp_injI, *]
  simp only [h]
  fin_cases n <;> simp [Fin.sum_univ_three]

theorem injIstar_mul_apply {ι : Type} [Fintype ι] {b : ℕ} (M : TKernel (CellIdx b N) ι) (n : Fin 3)
    (y y' : Pt ℤ) (a : FreeIdx b N) (x : ι) : ((injIstar b N).mul M) n y y' a x = M n y y' a.1 x := by
  unfold TKernel.mul
  simp only [Matrix.sum_apply]
  have h : ∀ i j : Fin 3, (if (i : ℕ) + j = n then (injIstar b N i).comp (M j) y y' else 0) a x =
      if (i : ℕ) + j = n then (if i = 0 then M j y y' a.1 x else 0) else 0 := by
    intro i j
    split_ifs with h1 <;> simp [injIstar_comp, *]
  simp only [h]
  fin_cases n <;> simp [Fin.sum_univ_three]

/-- **The entries of `𝒞⁻¹`.** -/
theorem cinv_apply (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) (n : Fin 3) (y y' : Pt ℤ)
    (a a' : FreeIdx K.b N) :
    M2.CinvOp K W0 X n y y' a a' =
      Ktilde K.b W0 X n y y' a.1 a'.1 + ((qPrime K X).adj.mul (qPrime K X)) n y y' a.1 a'.1 := by
  unfold M2.CinvOp
  rw [injIstar_mul_apply, mul_injI_apply]
  rfl

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open YMFlow Complex Set Filter Topology
variable {ι ι' ι'' : Type}

theorem adj_adj (X : TKernel ι ι') : X.adj.adj = X := by
  funext n y y'; simp [TKernel.adj]

theorem adj_add (X Y : TKernel ι ι') : (X + Y).adj = X.adj + Y.adj := by
  funext n y y'; simp [TKernel.adj]

theorem adj_mul [Fintype ι'] (X : TKernel ι ι') (Y : TKernel ι' ι'') : (X.mul Y).adj = Y.adj.mul X.adj := by
  funext n y y''
  simp only [TKernel.adj, TKernel.mul, KernelM.comp, Matrix.transpose_sum, apply_ite Matrix.transpose,
    Matrix.transpose_zero, Matrix.transpose_tsum, Matrix.transpose_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [add_comm (b : ℕ)]

end YMFlow.Lib.SUChart
