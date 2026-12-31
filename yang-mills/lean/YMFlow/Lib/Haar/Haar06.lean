module

public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Data.Set.Finite.List
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import YMFlow.M2.Statements.Linear
public import YMFlow.Lib.Haar.Haar02
public import YMFlow.Lib.Haar.Haar04
public import YMFlow.Lib.Haar.Haar05
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc12
public import YMFlow.Lib.OneStep.OneStep04
public import YMFlow.Lib.OneStep.OneStep09
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Taylor.Taylor12

/-!
# YMFlow.Lib.Haar.Haar06

Library subject `Haar`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.HSForm.Frame`
- `YMFlow.M2.Proofs.HSForm.Bochner`
- `YMFlow.M2.Proofs.HSForm.BochnerInt`
- `YMFlow.M2.Proofs.HSForm.PartF`
- `YMFlow.M2.Proofs.HSForm.Poinc`
- `YMFlow.M2.Proofs.Actions.Lin`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius ComplexConjugate
open Matrix
open YMFlow
variable {N : ℕ}

/-- **Casimir**: `Σ_i ‖[A_i, X]‖² = 2N² ‖X‖²`. -/
theorem sum_norm_br_sq (X : Lie N) :
    ∑ i, ‖YMFlow.Lib.SUChart.br_HSForm (bs N i) X‖ ^ 2 = 2 * (N : ℝ) ^ 2 * ‖X‖ ^ 2 := by
  have s1 : ∑ i, ((bs N i).mat * X.mat * (bs N i).mat * X.mat).trace = (X.mat * X.mat).trace := by
    simp_rw [← Matrix.trace_sum, ← Finset.sum_mul, sum_conj, YMFlow.Lib.SUChart.lie_trace, mul_zero, zero_smul,
      sub_zero]
  have s2 : ∑ i, ((bs N i).mat * (bs N i).mat * (X.mat * X.mat)).trace =
      ((1 : ℂ) - (N : ℂ) ^ 2) * (X.mat * X.mat).trace := by
    simp_rw [← Matrix.trace_sum, ← Finset.sum_mul, sum_sq_basis, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, smul_eq_mul]
  have hT : ∑ i, ((YMFlow.Lib.SUChart.br_HSForm (bs N i) X).mat * (YMFlow.Lib.SUChart.br_HSForm (bs N i) X).mat).trace =
      ((2 * (N : ℝ) ^ 2 : ℝ) : ℂ) * (X.mat * X.mat).trace := by
    simp_rw [YMFlow.Lib.SUChart.br_mat_HSForm, trace_br_sq]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, s1, s2]
    push_cast; ring
  have h1 : ∑ i, ‖YMFlow.Lib.SUChart.br_HSForm (bs N i) X‖ ^ 2 =
      -(∑ i, ((YMFlow.Lib.SUChart.br_HSForm (bs N i) X).mat * (YMFlow.Lib.SUChart.br_HSForm (bs N i) X).mat).trace).re / N := by
    simp only [← real_inner_self_eq_norm_sq, YMFlow.Lib.Misc.inner_eq]
    rw [Complex.re_sum, ← Finset.sum_div, Finset.sum_neg_distrib]
  rw [h1, hT, Complex.re_ofReal_mul, ← real_inner_self_eq_norm_sq, YMFlow.Lib.Misc.inner_eq]
  ring

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sum_qf_sq (x : ι → Lie N) :
    ∑ a : HS.VecIdx ι N, ∑ b : HS.VecIdx ι N, qf x a b ^ 2 = (N : ℝ) ^ 2 / 2 * HS.vNormSq x := by
  have h1 : ∀ a : HS.VecIdx ι N, ∑ b : HS.VecIdx ι N, qf x a b ^ 2 =
      (1 / 4) * ‖YMFlow.Lib.SUChart.br_HSForm (bs N a.2) (x a.1)‖ ^ 2 := by
    intro a
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a.1]
    · rw [← (bs N).sum_sq_inner_right (YMFlow.Lib.SUChart.br_HSForm (bs N a.2) (x a.1)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      simp only [qf, if_true]
      rw [real_inner_comm, inner_br_left]
      ring
    · intro f _ hf
      refine Finset.sum_eq_zero fun B _ => ?_
      simp [qf, Ne.symm hf]
    · simp
  simp_rw [h1, HS.vNormSq, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.mul_sum, sum_norm_br_sq]
  ring

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {H : (ι → SU N) → ℝ} (hH : HS.IsSmooth H) {X : (ι → SU N) → (ι → Lie N)}
  (hX : ∀ a, HS.IsSmooth (xc X a))
include hH hX

/-- The pointwise algebra: `Σ T + |d𝖷|² = |∇𝖷|² + Hess H(𝖷,𝖷) + N²/2 ‖𝖷‖²`. -/
theorem final_alg (U : ι → SU N) :
    ∑ a, ∑ b, (vD (xc X b) a U * vD (xc X a) b U + xc X a U * xc X b U * vD (vD H b) a U -
      xc X a U * (vD (vD (xc X b) b) a U - vD (vD (xc X b) a) b U)) + HS.twoNormSq (dX X U) =
    _root_.YMFlow.M2.HSForm.covDerivSq X U + HS.vHess H U (X U) + (N : ℝ) ^ 2 / 2 * HS.vNormSq (X U) := by
  rw [sum_T hH hX U]
  have h1 : HS.twoNormSq (dX X U) = (1 / 2) * ∑ a, ∑ b,
      (vD (xc X b) a U - vD (xc X a) b U + 2 * qf (X U) a b) ^ 2 := by
    simp only [HS.twoNormSq, dX, ite_lbp]
  have h2 : _root_.YMFlow.M2.HSForm.covDerivSq X U = ∑ a, ∑ b, (vD (xc X b) a U + qf (X U) a b) ^ 2 := by
    unfold _root_.YMFlow.M2.HSForm.covDerivSq
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    rw [cov_entry, sub_neg_eq_add]
    rfl
  rw [h1, h2, ← sum_qf_sq]
  have key := alg_bochner (fun a b => vD (xc X b) a U) (fun a b => qf (X U) a b)
  linear_combination key

/-- **The Bochner identity** for smooth fields, with the classical `δ𝖷` and `d𝖷`. -/
theorem bochner_int :
    ∫ U, rho H U * (divH H X U ^ 2 + HS.twoNormSq (dX X U)) ∂HS.haar ι N =
      ∫ U, rho H U * (_root_.YMFlow.M2.HSForm.covDerivSq X U + HS.vHess H U (X U) +
        (N : ℝ) ^ 2 / 2 * HS.vNormSq (X U)) ∂HS.haar ι N := by
  have hg : Continuous (fun U => rho H U * (divH H X U ^ 2 + HS.twoNormSq (dX X U))) :=
    (IsSmooth.continuous (isSmooth_rho hH)).mul
      (((IsSmooth.continuous (isSmooth_divH hH hX)).pow 2).add (continuous_twoNormSq_dX hX))
  have e : (fun U => rho H U * (_root_.YMFlow.M2.HSForm.covDerivSq X U + HS.vHess H U (X U) +
      (N : ℝ) ^ 2 / 2 * HS.vNormSq (X U))) = fun U =>
      rho H U * (divH H X U ^ 2 + HS.twoNormSq (dX X U)) +
      rho H U * (-divH H X U ^ 2 + ∑ a, ∑ b,
        (vD (xc X b) a U * vD (xc X a) b U + xc X a U * xc X b U * vD (vD H b) a U -
          xc X a U * (vD (vD (xc X b) b) a U - vD (vD (xc X b) a) b U))) := by
    funext U
    rw [← final_alg hH hX U]
    ring
  rw [e, integral_add (ic hg) (ic (continuous_T hH hX)), integral_pointwise hH hX, add_zero]

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology ENNReal
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Part (f)**. -/
theorem bochner_part (N : ℕ) : _root_.YMFlow.M2.HSForm.Bochner N := by
  intro ι _ _ μ H hH hprob hμ X hX
  obtain ⟨⟨d, hd⟩⟩ := integral_rho hH hμ
  have hXc := continuous_field hX
  have hdc := IsSmooth.continuous (isSmooth_divH hH hX)
  have hdiv : HS.IsDivergence μ X (divH H X) := by
    refine ⟨memLp_of_continuous hXc μ 2, memLp_of_continuous hdc μ 2, fun F hF => ?_⟩
    rw [d.integral_eq, d.integral_eq, hd]
    exact div_identity hH hX hF
  have hGc : Continuous (dX X) := continuous_pi fun a => continuous_pi fun b =>
    IsSmooth.continuous (isSmooth_dX hX a b)
  have hG2 : MemLp (dX X) 2 μ := memLp_of_continuous hGc μ 2
  have hX' : HS.InFd μ X := ⟨hXc.measurable, memLp_of_continuous hXc μ 2, ⟨_, hdiv⟩,
    ⟨_, isExtDeriv_dX hX, hG2⟩⟩
  refine ⟨hX', ?_⟩
  rw [energy_eq d hX' hdiv (isExtDeriv_dX hX) hG2,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_continuous
      (f := fun U => divH H X U ^ 2 + HS.twoNormSq (dX X U)) ((hdc.pow 2).add
      (continuous_twoNormSq_dX hX)) μ) (Eventually.of_forall fun U => by
        have : 0 ≤ HS.twoNormSq (dX X U) := by
          unfold HS.twoNormSq
          exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ =>
            Finset.sum_nonneg fun b _ => sq_nonneg _)
        simp only [Pi.zero_apply]
        positivity)]
  rw [d.integral_eq, d.integral_eq, hd, bochner_int hH hX]

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Bochner for Haar measure: `N²/2 ∫‖𝖸‖² ≤ ∫ (δ𝖸)² + ∫ |d𝖸|²`. -/
theorem bochner_haar {Y : (ι → SU N) → (ι → Lie N)} (hY : ∀ a, HS.IsSmooth (xc Y a)) :
    (N : ℝ) ^ 2 / 2 * ∫ U, HS.vNormSq (Y U) ∂HS.haar ι N ≤
      ∫ U, divH (fun _ => 0) Y U ^ 2 ∂HS.haar ι N +
        ∫ U, HS.twoNormSq (dX Y U) ∂HS.haar ι N := by
  have h := bochner_int (isSmooth_const (ι := ι) (N := N) 0) hY
  simp only [rho_zero, one_mul, vHess_zero, add_zero] at h
  have c1 : Continuous (fun U => divH (fun _ => 0) Y U ^ 2) :=
    (IsSmooth.continuous (isSmooth_divH (isSmooth_const (ι := ι) (N := N) 0) hY)).pow 2
  have c2 := continuous_twoNormSq_dX hY
  have c3 := continuous_covDerivSq hY
  have c4 := continuous_vNormSq (continuous_field hY)
  rw [← integral_add (ic c1) (ic c2), h, ← integral_const_mul]
  refine integral_mono (ic (continuous_const.mul c4)) (ic (c3.add (continuous_const.mul c4)))
    fun U => ?_
  have := covDerivSq_nonneg Y U
  simp only
  linarith

/-- Bochner for a gradient: `N²/2 Σ_a ∫ (R_a w)² ≤ ∫ (Σ_a R_a R_a w)²`. -/
theorem bochner_grad {w : (ι → SU N) → ℝ} (hw : HS.IsSmooth w) :
    (N : ℝ) ^ 2 / 2 * ∑ a, ∫ U, vD w a U ^ 2 ∂HS.haar ι N ≤
      ∫ U, (∑ a, vD (vD w a) a U) ^ 2 ∂HS.haar ι N := by
  have hxc : ∀ c, xc (HS.grad w) c = vD w c := fun c => funext fun V => cmp_grad hw V c
  have hY : ∀ a, HS.IsSmooth (xc (HS.grad w) a) := fun a => by rw [hxc]; exact isSmooth_vD hw a
  have h := bochner_haar hY
  have e1 : ∀ U, divH (fun _ => 0) (HS.grad w) U = -∑ a, vD (vD w a) a U := by
    intro U
    simp only [divH, hxc, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show vD (fun _ : ι → SU N => (0 : ℝ)) a U = 0 from vDeriv_const 0 U _, mul_zero, add_zero]
  have e2 : ∀ U, HS.twoNormSq (dX (HS.grad w) U) = 0 := by
    intro U
    simp [HS.twoNormSq, dX_grad hw U]
  have e3 : ∀ U, HS.vNormSq (HS.grad w U) = ∑ a, vD w a U ^ 2 := by
    intro U
    rw [vNormSq_eq]
    exact Finset.sum_congr rfl fun a _ => by rw [cmp_grad hw]; rfl
  simp only [e1, e2, e3, integral_zero, add_zero, neg_sq] at h
  rwa [integral_finsetSum _ fun a _ =>
    (ic ((continuous_vD hw a).pow 2) : Integrable (fun U => vD w a U ^ 2) _)] at h

theorem poincare_key (hN : 0 < N) {u : (ι → SU N) → ℝ} (hu : HS.IsSmooth u) {m : ℕ}
    {p : C(ι → SU N, ℝ)} (hp : p ∈ Vm ι N m) :
    ∫ U, (u U - ∫ V, u V ∂HS.haar ι N) * p U ∂HS.haar ι N ≤
      (2 / (N : ℝ) ^ 2) / 2 * ∑ a, ∫ U, vD u a U ^ 2 ∂HS.haar ι N +
        1 / 2 * ∫ U, p U ^ 2 ∂HS.haar ι N := by
  set c := ∫ V, u V ∂HS.haar ι N
  set k := ∫ V, p V ∂HS.haar ι N
  set κ : ℝ := 2 / (N : ℝ) ^ 2
  have hκ : 0 < κ := by positivity
  set v0 : C(ι → SU N, ℝ) := p - k • 1
  have hv0U : ∀ U, v0 U = p U - k := fun U => by simp [v0]
  have hv0 : v0 ∈ Vm ι N m := Submodule.sub_mem _ hp (Submodule.smul_mem _ _ (one_mem_Vm m))
  have cp := p.continuous
  have hmean : ∫ U, v0 U ∂HS.haar ι N = 0 := by
    simp_rw [hv0U]
    rw [integral_sub (ic cp) (integrable_const k)]
    simp [k]
  obtain ⟨w, hw, hwe⟩ := exists_lap_preimage hv0 hmean
  have hws := isSmooth_of_mem_Vm hw
  set f : (ι → SU N) → ℝ := fun U => u U - c
  have hf : HS.IsSmooth f := isSmooth_sub hu (isSmooth_const c)
  have cf := IsSmooth.continuous hf
  have hvDf : ∀ a U, vD f a U = vD u a U := fun a U => by
    unfold vD
    rw [vDeriv_sub hu (isSmooth_const c), vDeriv_const, sub_zero]
  -- `∫ f p = ∫ f v0`
  have s1 : ∫ U, f U * p U ∂HS.haar ι N = ∫ U, f U * v0 U ∂HS.haar ι N := by
    have hf0 : ∫ U, f U ∂HS.haar ι N = 0 := by
      simp only [f]
      rw [integral_sub (ic (IsSmooth.continuous hu)) (integrable_const c)]
      simp [c]
    simp_rw [hv0U, mul_sub]
    have I1 : Integrable (fun U => f U * p U) (HS.haar ι N) := ic (cf.mul cp)
    have I2 : Integrable (fun U => f U * k) (HS.haar ι N) := ic (cf.mul continuous_const)
    rw [integral_sub I1 I2, integral_mul_const, hf0, zero_mul, sub_zero]
  -- `∫ f v0 = Σ_a ∫ R_a u R_a w`
  have s2 : ∫ U, f U * v0 U ∂HS.haar ι N =
      ∑ a, ∫ U, vD u a U * vD (w : (ι → SU N) → ℝ) a U ∂HS.haar ι N := by
    simp_rw [← hwe]
    rw [integral_mul_lap2 hf hws]
    simp_rw [hvDf]
  -- the arithmetic–geometric inequality
  have s3 : ∑ a, ∫ U, vD u a U * vD (w : (ι → SU N) → ℝ) a U ∂HS.haar ι N ≤
      κ / 2 * ∑ a, ∫ U, vD u a U ^ 2 ∂HS.haar ι N +
        1 / (2 * κ) * ∑ a, ∫ U, vD (w : (ι → SU N) → ℝ) a U ^ 2 ∂HS.haar ι N := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have c1 := continuous_vD hu a
    have c2 := continuous_vD hws a
    have I1 : Integrable (fun U => κ / 2 * vD u a U ^ 2) (HS.haar ι N) :=
      ic (continuous_const.mul (c1.pow 2))
    have I2 : Integrable (fun U => 1 / (2 * κ) * vD (w : (ι → SU N) → ℝ) a U ^ 2)
      (HS.haar ι N) := ic (continuous_const.mul (c2.pow 2))
    have I3 : Integrable (fun U => vD u a U * vD (w : (ι → SU N) → ℝ) a U) (HS.haar ι N) :=
      ic (c1.mul c2)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add I1 I2]
    refine integral_mono I3 (I1.add I2) fun U => ?_
    have h0 : 0 ≤ (κ * vD u a U - vD (w : (ι → SU N) → ℝ) a U) ^ 2 / (2 * κ) := by positivity
    have : κ / 2 * vD u a U ^ 2 + 1 / (2 * κ) * vD (w : (ι → SU N) → ℝ) a U ^ 2 -
        vD u a U * vD (w : (ι → SU N) → ℝ) a U =
        (κ * vD u a U - vD (w : (ι → SU N) → ℝ) a U) ^ 2 / (2 * κ) := by
      field_simp; ring
    simp only
    linarith
  -- Bochner for the gradient of `w`
  have s4 : ∑ a, ∫ U, vD (w : (ι → SU N) → ℝ) a U ^ 2 ∂HS.haar ι N ≤
      κ * ∫ U, v0 U ^ 2 ∂HS.haar ι N := by
    have h := bochner_grad hws
    have e : ∀ U, (∑ a, vD (vD (w : (ι → SU N) → ℝ) a) a U) ^ 2 = v0 U ^ 2 := fun U => by
      rw [← hwe U, neg_sq]
    simp_rw [e] at h
    have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    rw [show κ = 2 / (N : ℝ) ^ 2 from rfl, div_mul_eq_mul_div, le_div_iff₀ hN2]
    linarith
  -- `∫ v0² ≤ ∫ p²`
  have s5 : ∫ U, v0 U ^ 2 ∂HS.haar ι N ≤ ∫ U, p U ^ 2 ∂HS.haar ι N := by
    have e : ∀ U, v0 U ^ 2 = p U ^ 2 - 2 * k * p U + k ^ 2 := fun U => by rw [hv0U]; ring
    simp_rw [e]
    have I1 : Integrable (fun U => p U ^ 2) (HS.haar ι N) := ic (cp.pow 2)
    have I2 : Integrable (fun U => 2 * k * p U) (HS.haar ι N) := (ic cp).const_mul _
    have I3 : Integrable (fun U => p U ^ 2 - 2 * k * p U) (HS.haar ι N) := I1.sub I2
    rw [integral_add I3 (integrable_const _), integral_sub I1 I2, integral_const_mul]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    nlinarith [sq_nonneg k]
  calc ∫ U, (u U - c) * p U ∂HS.haar ι N = ∫ U, f U * p U ∂HS.haar ι N := rfl
    _ ≤ κ / 2 * ∑ a, ∫ U, vD u a U ^ 2 ∂HS.haar ι N +
        1 / (2 * κ) * (κ * ∫ U, v0 U ^ 2 ∂HS.haar ι N) := by
      rw [s1, s2]
      refine s3.trans ?_
      gcongr
    _ ≤ κ / 2 * ∑ a, ∫ U, vD u a U ^ 2 ∂HS.haar ι N + 1 / 2 * ∫ U, p U ^ 2 ∂HS.haar ι N := by
      rw [← mul_assoc, show 1 / (2 * κ) * κ = 1 / 2 by field_simp]
      gcongr

/-- **Poincaré** for Haar measure: `∫ (u - ∫u)² ≤ 2/N² Σ_a ∫ (R_a u)²`. -/
theorem poincare (hN : 0 < N) {u : (ι → SU N) → ℝ} (hu : HS.IsSmooth u) :
    ∫ U, (u U - ∫ V, u V ∂HS.haar ι N) ^ 2 ∂HS.haar ι N ≤
      2 / (N : ℝ) ^ 2 * ∑ a, ∫ U, vD u a U ^ 2 ∂HS.haar ι N := by
  set c := ∫ V, u V ∂HS.haar ι N
  have hf2 : MemLp (fun U => u U - c) 2 (HS.haar ι N) :=
    memLp_of_continuous ((IsSmooth.continuous hu).sub continuous_const) _ 2
  set S := ∑ a, ∫ U, vD u a U ^ 2 ∂HS.haar ι N
  have key := closure_principle (ν := HS.haar ι N)
    (fun x => ⟪hf2.toLp _, x⟫ ≤ (2 / (N : ℝ) ^ 2) / 2 * S + 1 / 2 * ‖x‖ ^ 2)
    (isClosed_le (continuous_const.inner continuous_id)
      (continuous_const.add (continuous_const.mul (continuous_norm.pow 2))))
    (fun m p hp => by
      rw [YMFlow.Lib.Misc.inner_toLp_cont, YMFlow.Lib.Misc.norm_sq_toLp_cont]
      exact poincare_key hN hu hp) (hf2.toLp _)
  rw [real_inner_self_eq_norm_sq, YMFlow.Lib.Misc.norm_sq_toLp] at key
  linarith

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem chart_adY {f : Field ℤ (SU N) → ℝ} (hf : ∀ V U, f (gaugeAct (fun _ => V) U) = f U) (V : SU N)
    (Y : Finset (Link ℤ)) : chart f Y 1 ∘ adY V Y = chart f Y 1 := by
  funext b
  unfold chart
  simp only [Function.comp_apply]
  conv_rhs => rw [← hf V]
  congr 1
  funext e
  simp only [expMul, gaugeAct, extendZero, Pi.one_apply, mul_one]
  split_ifs with he
  · rw [adY_apply, YMFlow.Lib.SUChart.expSU_adSU]
  · rw [YMFlow.Lib.SUChart.expSU_zero']
    simp

theorem derivForm_conj {f : Field ℤ (SU N) → ℝ} (hf : ∀ V U, f (gaugeAct (fun _ => V) U) = f U)
    (Y : Finset (Link ℤ)) (l : ℕ) (es : Fin l → Link ℤ) (V : SU N) (Xs : Fin l → Lie N) :
    derivForm f Y l es (fun s => adSU V (Xs s)) = derivForm f Y l es Xs := by
  by_cases h : ∀ i, es i ∈ Y
  · rw [YMFlow.Lib.Taylor.derivForm_apply_mem _ _ _ _ h, YMFlow.Lib.Taylor.derivForm_apply_mem _ _ _ _ h]
    unfold derivX
    have h1 := YMFlow.Lib.Taylor.iteratedFDeriv_comp_equiv_right (adY V Y).toContinuousLinearEquiv (chart f Y 1) 0 l
    rw [show ((adY V Y).toContinuousLinearEquiv : _ → _) = adY V Y from rfl, chart_adY hf,
      map_zero] at h1
    conv_rhs => rw [h1]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    exact (adY_single V Y _ _).symm
  · rw [YMFlow.Lib.Taylor.derivForm_of_not_mem _ _ _ _ h]
    rfl

theorem coverForm_conjInv (W : LocalTerms N c Cj) {l : ℕ} (hl : 1 ≤ l) :
    (coverForm W.a l hl).ConjInv := by
  intro V es Xs
  rw [YMFlow.Lib.OneStep.coverForm_eq, YMFlow.Lib.LatticeSym.tsum_cml_apply (YMFlow.Lib.OneStep.summable_sm W l hl es), YMFlow.Lib.LatticeSym.tsum_cml_apply (YMFlow.Lib.OneStep.summable_sm W l hl es)]
  refine tsum_congr fun t => ?_
  have hf : ∀ (V' : SU N) (U : Field ℤ (SU N)), W.a t.2 (translate t.1 (gaugeAct (fun _ => V') U)) =
      W.a t.2 (translate t.1 U) := fun V' U => by
    rw [translate_gaugeAct_const]
    exact W.gauge t.2 _ _
  exact derivForm_conj (f := fun U => W.a t.2 (translate t.1 U)) hf (shiftLinks t.1 t.2) l es V Xs

end YMFlow.Lib.Haar
