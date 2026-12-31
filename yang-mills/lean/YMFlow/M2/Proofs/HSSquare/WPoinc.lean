module
public import YMFlow.Paper.Defs.HS
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Algebra.Algebra.Operations
public import YMFlow.M2.Statements.Linear
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import YMFlow.Lib.Haar.Haar02
public import YMFlow.Lib.Haar.Haar04
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.Haar.Haar05
import YMFlow.Lib.Haar.Haar06
import YMFlow.Lib.Haar.PB1
import YMFlow.Lib.Misc.Misc12

/-!
# The Poincaré inequality for weak gradients (x.hssquare, step 1)

For `v ∈ L²(haar)` with a weak gradient `𝖸` (`HS.IsWeakGrad`), `∫ (v - ∫v)² ≤ 2/N² Σ_a ∫ (𝖸^a)²`:
the proof of `poincare`, with `∫ v (-Δw) = Σ_a ∫ 𝖸^a R_a w` from the definition of the weak gradient.
For a law `μ` and `E_μ v = 0`: `E_μ v² ≤ C E_μ Σ_a (𝖸^a)²`.
-/

public section

noncomputable section

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory

namespace YMFlow.M2.Proofs.HSSquare

open YMFlow

variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `∫ v (-Δw) = Σ_a ∫ 𝖸^a R_a w` for a weak gradient. -/
private theorem weak_lap {v : (ι → SU N) → ℝ} {Y : (ι → SU N) → (ι → Lie N)}
    (hv : MemLp v 2 (HS.haar ι N)) (hw : HS.IsWeakGrad v Y) {w : (ι → SU N) → ℝ}
    (hws : HS.IsSmooth w) :
    ∫ U, v U * -∑ a, Lib.Haar.vD (Lib.Haar.vD w a) a U ∂HS.haar ι N =
      ∑ a, ∫ U, Lib.Haar.xc Y a U * Lib.Haar.vD w a U ∂HS.haar ι N := by
  have hI : ∀ a, Integrable (fun U => v U * Lib.Haar.vD (Lib.Haar.vD w a) a U) (HS.haar ι N) := fun a =>
    Lib.Haar.integrable_mul_L2 hv (Lib.Haar.memLp_of_continuous (Lib.Haar.continuous_vD (Lib.Haar.isSmooth_vD hws a) a) _ 2)
  have e : ∀ U, v U * -∑ a, Lib.Haar.vD (Lib.Haar.vD w a) a U = -∑ a, v U * Lib.Haar.vD (Lib.Haar.vD w a) a U := fun U => by
    rw [mul_neg, Finset.mul_sum]
  simp_rw [e]
  rw [integral_neg, integral_finsetSum _ fun a _ => hI a, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := hw.2.2 (Lib.Haar.vD w a) (Lib.Haar.isSmooth_vD hws a) a
  rw [show ∫ U, Lib.Haar.xc Y a U * Lib.Haar.vD w a U ∂HS.haar ι N =
    ∫ U, inner ℝ (Y U a.1) (lieBasis N a.2) * Lib.Haar.vD w a U ∂HS.haar ι N from rfl, this]
  rfl

private theorem wpoinc_key (hN : 0 < N) {v : (ι → SU N) → ℝ} {Y : (ι → SU N) → (ι → Lie N)}
    (hv : MemLp v 2 (HS.haar ι N)) (hY : ∀ c, MemLp (Lib.Haar.xc Y c) 2 (HS.haar ι N))
    (hw : HS.IsWeakGrad v Y) {m : ℕ} {p : C(ι → SU N, ℝ)} (hp : p ∈ Lib.Haar.Vm ι N m) :
    ∫ U, (v U - ∫ V, v V ∂HS.haar ι N) * p U ∂HS.haar ι N ≤
      (2 / (N : ℝ) ^ 2) / 2 * ∑ a, ∫ U, Lib.Haar.xc Y a U ^ 2 ∂HS.haar ι N +
        1 / 2 * ∫ U, p U ^ 2 ∂HS.haar ι N := by
  set c := ∫ V, v V ∂HS.haar ι N
  set k := ∫ V, p V ∂HS.haar ι N
  set κ : ℝ := 2 / (N : ℝ) ^ 2
  have hκ : 0 < κ := by positivity
  set v0 : C(ι → SU N, ℝ) := p - k • 1
  have hv0U : ∀ U, v0 U = p U - k := fun U => by simp [v0]
  have hv0 : v0 ∈ Lib.Haar.Vm ι N m := Submodule.sub_mem _ hp (Submodule.smul_mem _ _ (Lib.Haar.one_mem_Vm m))
  have cp := p.continuous
  have hmean : ∫ U, v0 U ∂HS.haar ι N = 0 := by
    simp_rw [hv0U]
    rw [integral_sub (Lib.Haar.ic cp) (integrable_const k)]
    simp [k]
  obtain ⟨w, hw', hwe⟩ := Lib.Haar.exists_lap_preimage hv0 hmean
  have hws := Lib.Haar.isSmooth_of_mem_Vm hw'
  have Iv : Integrable v (HS.haar ι N) := hv.integrable one_le_two
  -- `∫ (v - c) p = ∫ v v0`
  have s1 : ∫ U, (v U - c) * p U ∂HS.haar ι N = ∫ U, v U * v0 U ∂HS.haar ι N := by
    have e : ∀ U, (v U - c) * p U = v U * v0 U + (k * v U - c * p U) := fun U => by
      rw [hv0U]; ring
    simp_rw [e]
    have I1 : Integrable (fun U => v U * v0 U) (HS.haar ι N) :=
      Lib.Haar.integrable_mul_L2 hv (Lib.Haar.memLp_of_continuous v0.continuous _ 2)
    have I2 : Integrable (fun U => k * v U - c * p U) (HS.haar ι N) :=
      (Iv.const_mul k).sub ((Lib.Haar.ic cp).const_mul c)
    rw [integral_add I1 I2,
      integral_sub (Iv.const_mul k) ((Lib.Haar.ic cp).const_mul c), integral_const_mul,
      integral_const_mul]
    simp only [c, k]
    ring
  -- `∫ v v0 = Σ_a ∫ 𝖸^a R_a w`
  have s2 : ∫ U, v U * v0 U ∂HS.haar ι N =
      ∑ a, ∫ U, Lib.Haar.xc Y a U * Lib.Haar.vD (w : (ι → SU N) → ℝ) a U ∂HS.haar ι N := by
    simp_rw [← hwe]
    exact weak_lap hv hw hws
  -- the arithmetic–geometric inequality
  have s3 : ∑ a, ∫ U, Lib.Haar.xc Y a U * Lib.Haar.vD (w : (ι → SU N) → ℝ) a U ∂HS.haar ι N ≤
      κ / 2 * ∑ a, ∫ U, Lib.Haar.xc Y a U ^ 2 ∂HS.haar ι N +
        1 / (2 * κ) * ∑ a, ∫ U, Lib.Haar.vD (w : (ι → SU N) → ℝ) a U ^ 2 ∂HS.haar ι N := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have c2 := Lib.Haar.continuous_vD hws a
    have I0 : Integrable (fun U => Lib.Haar.xc Y a U ^ 2) (HS.haar ι N) :=
      (memLp_two_iff_integrable_sq (hY a).1).1 (hY a)
    have I1 : Integrable (fun U => κ / 2 * Lib.Haar.xc Y a U ^ 2) (HS.haar ι N) := I0.const_mul _
    have I2 : Integrable (fun U => 1 / (2 * κ) * Lib.Haar.vD (w : (ι → SU N) → ℝ) a U ^ 2)
      (HS.haar ι N) := Lib.Haar.ic (continuous_const.mul (c2.pow 2))
    have I3 : Integrable (fun U => Lib.Haar.xc Y a U * Lib.Haar.vD (w : (ι → SU N) → ℝ) a U) (HS.haar ι N) :=
      Lib.Haar.integrable_mul_L2 (hY a) (Lib.Haar.memLp_of_continuous c2 _ 2)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add I1 I2]
    refine integral_mono I3 (I1.add I2) fun U => ?_
    have h0 : 0 ≤ (κ * Lib.Haar.xc Y a U - Lib.Haar.vD (w : (ι → SU N) → ℝ) a U) ^ 2 / (2 * κ) := by positivity
    have : κ / 2 * Lib.Haar.xc Y a U ^ 2 + 1 / (2 * κ) * Lib.Haar.vD (w : (ι → SU N) → ℝ) a U ^ 2 -
        Lib.Haar.xc Y a U * Lib.Haar.vD (w : (ι → SU N) → ℝ) a U =
        (κ * Lib.Haar.xc Y a U - Lib.Haar.vD (w : (ι → SU N) → ℝ) a U) ^ 2 / (2 * κ) := by
      field_simp; ring
    simp only
    linarith
  -- Bochner for the gradient of `w`
  have s4 : ∑ a, ∫ U, Lib.Haar.vD (w : (ι → SU N) → ℝ) a U ^ 2 ∂HS.haar ι N ≤
      κ * ∫ U, v0 U ^ 2 ∂HS.haar ι N := by
    have h := Lib.Haar.bochner_grad hws
    have e : ∀ U, (∑ a, Lib.Haar.vD (Lib.Haar.vD (w : (ι → SU N) → ℝ) a) a U) ^ 2 = v0 U ^ 2 := fun U => by
      rw [← hwe U, neg_sq]
    simp_rw [e] at h
    have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    rw [show κ = 2 / (N : ℝ) ^ 2 from rfl, div_mul_eq_mul_div, le_div_iff₀ hN2]
    linarith
  -- `∫ v0² ≤ ∫ p²`
  have s5 : ∫ U, v0 U ^ 2 ∂HS.haar ι N ≤ ∫ U, p U ^ 2 ∂HS.haar ι N := by
    have e : ∀ U, v0 U ^ 2 = p U ^ 2 - 2 * k * p U + k ^ 2 := fun U => by rw [hv0U]; ring
    simp_rw [e]
    have I1 : Integrable (fun U => p U ^ 2) (HS.haar ι N) := Lib.Haar.ic (cp.pow 2)
    have I2 : Integrable (fun U => 2 * k * p U) (HS.haar ι N) := (Lib.Haar.ic cp).const_mul _
    have I3 : Integrable (fun U => p U ^ 2 - 2 * k * p U) (HS.haar ι N) := I1.sub I2
    rw [integral_add I3 (integrable_const _), integral_sub I1 I2, integral_const_mul]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    nlinarith [sq_nonneg k]
  calc ∫ U, (v U - c) * p U ∂HS.haar ι N = ∫ U, v U * v0 U ∂HS.haar ι N := s1
    _ ≤ κ / 2 * ∑ a, ∫ U, Lib.Haar.xc Y a U ^ 2 ∂HS.haar ι N +
        1 / (2 * κ) * (κ * ∫ U, v0 U ^ 2 ∂HS.haar ι N) := by
      rw [s2]
      refine s3.trans ?_
      gcongr
    _ ≤ κ / 2 * ∑ a, ∫ U, Lib.Haar.xc Y a U ^ 2 ∂HS.haar ι N + 1 / 2 * ∫ U, p U ^ 2 ∂HS.haar ι N := by
      rw [← mul_assoc, show 1 / (2 * κ) * κ = 1 / 2 by field_simp]
      gcongr

/-- **Weak Poincaré** for Haar measure: `∫ (v - ∫v)² ≤ 2/N² Σ_a ∫ (𝖸^a)²`. -/
theorem wpoincare (hN : 0 < N) {v : (ι → SU N) → ℝ} {Y : (ι → SU N) → (ι → Lie N)}
    (hv : MemLp v 2 (HS.haar ι N)) (hY : ∀ c, MemLp (Lib.Haar.xc Y c) 2 (HS.haar ι N))
    (hw : HS.IsWeakGrad v Y) :
    ∫ U, (v U - ∫ V, v V ∂HS.haar ι N) ^ 2 ∂HS.haar ι N ≤
      2 / (N : ℝ) ^ 2 * ∑ a, ∫ U, Lib.Haar.xc Y a U ^ 2 ∂HS.haar ι N := by
  set c := ∫ V, v V ∂HS.haar ι N
  have hf2 : MemLp (fun U => v U - c) 2 (HS.haar ι N) := hv.sub (memLp_const c)
  set S := ∑ a, ∫ U, Lib.Haar.xc Y a U ^ 2 ∂HS.haar ι N
  have key := Lib.Haar.closure_principle (ν := HS.haar ι N)
    (fun x => ⟪hf2.toLp _, x⟫ ≤ (2 / (N : ℝ) ^ 2) / 2 * S + 1 / 2 * ‖x‖ ^ 2)
    (isClosed_le (continuous_const.inner continuous_id)
      (continuous_const.add (continuous_const.mul (continuous_norm.pow 2))))
    (fun m p hp => by
      rw [Lib.Misc.inner_toLp_cont, Lib.Misc.norm_sq_toLp_cont]
      exact wpoinc_key hN hv hY hw hp) (hf2.toLp _)
  rw [real_inner_self_eq_norm_sq, Lib.Misc.norm_sq_toLp] at key
  linarith

/-! ## Laws -/

omit [DecidableEq ι] in
/-- `∫ g dhaar ≤ a⁻¹ ∫ g dμ` for `g ≥ 0`. -/
private theorem integral_haar_le {μ : Measure (ι → SU N)} (d : Lib.Haar.LawData μ) {g : (ι → SU N) → ℝ}
    (hg0 : ∀ U, 0 ≤ g U) (hg : Integrable g μ) :
    ∫ U, g U ∂HS.haar ι N ≤ d.a⁻¹ * ∫ U, g U ∂μ := by
  have h := integral_mono_measure d.haar_le (Eventually.of_forall hg0)
    (hg.smul_measure ENNReal.ofReal_ne_top)
  rwa [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 d.ha.le), smul_eq_mul] at h

omit [Fintype ι] [DecidableEq ι] in
private theorem fields_subsingleton (U V : ι → SU 0) : U = V := by
  funext e
  apply Subtype.ext
  ext i
  exact Fin.elim0 i

/-- **Poincaré** for a law: `E v² ≤ C E Σ_a (𝖸^a)²` when `E v = 0`. -/
theorem poincare_law {μ : Measure (ι → SU N)} [IsProbabilityMeasure μ] (d : Lib.Haar.LawData μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : (ι → SU N) → ℝ) (Y : (ι → SU N) → (ι → Lie N)),
      MemLp v 2 μ → MemLp Y 2 μ → HS.IsWeakGrad v Y → ∫ U, v U ∂μ = 0 →
        ∫ U, v U ^ 2 ∂μ ≤ C * ∫ U, ∑ c, Lib.Haar.xc Y c U ^ 2 ∂μ := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    refine ⟨0, le_rfl, fun v Y _ _ _ hm => ?_⟩
    have hv : ∀ U, v U = v (fun _ => 1) := fun U => by rw [fields_subsingleton U (fun _ => 1)]
    have h0 : v (fun _ => 1) = 0 := by
      rw [← hm]
      simp_rw [hv]
      simp
    simp [hv, h0]
  refine ⟨d.A * (2 / (N : ℝ) ^ 2) * d.a⁻¹, by have := d.hA; have := d.ha; positivity,
    fun v Y hv hY hw hm => ?_⟩
  have hvh := d.memLp_haar hv
  have hYc : ∀ c, MemLp (Lib.Haar.xc Y c) 2 μ := Lib.Haar.memLp_xc hY
  have hYh : ∀ c, MemLp (Lib.Haar.xc Y c) 2 (HS.haar ι N) := fun c => d.memLp_haar (hYc c)
  set mh := ∫ V, v V ∂HS.haar ι N
  have Iv : Integrable v μ := hv.integrable one_le_two
  have Iv2 : Integrable (fun U => v U ^ 2) μ := (memLp_two_iff_integrable_sq hv.1).1 hv
  have Ih : Integrable (fun U => (v U - mh) ^ 2) (HS.haar ι N) :=
    (memLp_two_iff_integrable_sq (hvh.sub (memLp_const mh)).1).1 (hvh.sub (memLp_const mh))
  -- `E v² ≤ E (v - mh)²`
  have h1 : ∫ U, v U ^ 2 ∂μ ≤ ∫ U, (v U - mh) ^ 2 ∂μ := by
    have e : ∀ U, (v U - mh) ^ 2 = v U ^ 2 + (mh ^ 2 - 2 * mh * v U) := fun U => by ring
    simp_rw [e]
    have I2 : Integrable (fun U => mh ^ 2 - 2 * mh * v U) μ :=
      (integrable_const _).sub (Iv.const_mul _)
    rw [integral_add Iv2 I2,
      integral_sub (integrable_const _) (Iv.const_mul _), integral_const_mul, hm]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_zero, sub_zero]
    nlinarith [sq_nonneg mh]
  have h2 := Lib.Haar.integral_mu_le d (fun U => sq_nonneg (v U - mh)) Ih
  have h3 := wpoincare hN hvh hYh hw
  have IS : ∀ c, Integrable (fun U => Lib.Haar.xc Y c U ^ 2) μ := fun c =>
    (memLp_two_iff_integrable_sq (hYc c).1).1 (hYc c)
  have h4 := integral_haar_le d (g := fun U => ∑ c, Lib.Haar.xc Y c U ^ 2)
    (fun U => Finset.sum_nonneg fun c _ => sq_nonneg (Lib.Haar.xc Y c U))
    (integrable_finsetSum Finset.univ fun c _ => IS c)
  rw [integral_finsetSum _ fun c _ => (memLp_two_iff_integrable_sq (hYh c).1).1 (hYh c)] at h4
  have hA := d.hA
  have hN2 : (0 : ℝ) ≤ 2 / (N : ℝ) ^ 2 := by positivity
  calc ∫ U, v U ^ 2 ∂μ ≤ d.A * ∫ U, (v U - mh) ^ 2 ∂HS.haar ι N := h1.trans h2
    _ ≤ d.A * (2 / (N : ℝ) ^ 2 * ∑ a, ∫ U, Lib.Haar.xc Y a U ^ 2 ∂HS.haar ι N) := by gcongr
    _ ≤ d.A * (2 / (N : ℝ) ^ 2 * (d.a⁻¹ * ∫ U, ∑ c, Lib.Haar.xc Y c U ^ 2 ∂μ)) := by gcongr
    _ = d.A * (2 / (N : ℝ) ^ 2) * d.a⁻¹ * ∫ U, ∑ c, Lib.Haar.xc Y c U ^ 2 ∂μ := by ring

end YMFlow.M2.Proofs.HSSquare
