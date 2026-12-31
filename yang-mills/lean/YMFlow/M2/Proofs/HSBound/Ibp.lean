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
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.L2Space
public import YMFlow.Lib.Haar.Haar02
public import YMFlow.Lib.Haar.Haar04
public import YMFlow.Lib.Haar.Haar01
import YMFlow.Lib.Haar.Haar05
import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Misc.Misc18

/-!
# Integration by parts for `H¹` functions (l.hs, 02:136)

For `F ∈ H¹(μ)` with weak gradient `𝖸` and a field `Z` with divergence `g`: `E⟨𝖸, Z⟩ = E[F g]`.
The projections `p_m` of `F` onto `V_m` in `L²(haar)` are smooth, `R_a p_m` is the projection of `𝖸^a`
(`V_m` is invariant under `R_a`, which is antisymmetric for Haar measure), and `p_m → F`,
`R_a p_m → 𝖸^a` in `L²(haar)`, hence in `L²(μ)`; the identity holds for `p_m` by the definition of the
divergence.
-/

public section

noncomputable section

open scoped Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory

namespace YMFlow.M2.Proofs.HSBound

open YMFlow

variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `R_a p_m` is the projection of `𝖸^a`. -/
private theorem vD_proj {F : (ι → SU N) → ℝ} {Y : (ι → SU N) → (ι → Lie N)}
    (hF : MemLp F 2 (HS.haar ι N)) (hY : MemLp Y 2 (HS.haar ι N)) (hw : HS.IsWeakGrad F Y)
    (m : ℕ) (a : HS.VecIdx ι N) :
    Lib.Haar.vD (Lib.Misc.proj hF m : (ι → SU N) → ℝ) a = Lib.Misc.proj (Lib.Haar.memLp_xc hY a) m := by
  obtain ⟨g, hg, hge⟩ := Lib.Haar.vD_mem_Vm a (Lib.Misc.proj_mem hF m)
  set q : C(ι → SU N, ℝ) := g - Lib.Misc.proj (Lib.Haar.memLp_xc hY a) m
  have hq : q ∈ Lib.Haar.Vm ι N m := Submodule.sub_mem _ hg (Lib.Misc.proj_mem _ m)
  have hp := Lib.Haar.isSmooth_of_mem_Vm (Lib.Misc.proj_mem hF m)
  have key : ∀ ψ ∈ Lib.Haar.Vm ι N m, ∫ U, q U * ψ U ∂HS.haar ι N = 0 := by
    intro ψ hψ
    have hψs := Lib.Haar.isSmooth_of_mem_Vm hψ
    obtain ⟨h, hh, hhe⟩ := Lib.Haar.vD_mem_Vm a hψ
    have e1 : ∫ U, g U * ψ U ∂HS.haar ι N = ∫ U, Lib.Haar.xc Y a U * ψ U ∂HS.haar ι N := by
      have i1 := Lib.Haar.integral_vDeriv_mul hp hψs (HS.basisAt a)
      have i2 := Lib.Misc.integral_proj hF hh
      have i3 := hw.2.2 ψ hψs a
      rw [hhe] at i2
      calc ∫ U, g U * ψ U ∂HS.haar ι N
          = ∫ U, HS.vDeriv (Lib.Misc.proj hF m : (ι → SU N) → ℝ) U (HS.basisAt a) * ψ U ∂HS.haar ι N := by
            rw [hge]; rfl
        _ = -∫ U, F U * HS.vDeriv ψ U (HS.basisAt a) ∂HS.haar ι N := by
            rw [i1]; exact congrArg _ i2.symm
        _ = ∫ U, Lib.Haar.xc Y a U * ψ U ∂HS.haar ι N := i3.symm
    have e2 := Lib.Misc.integral_proj (Lib.Haar.memLp_xc hY a) hψ
    simp only [q, ContinuousMap.sub_apply, sub_mul]
    rw [integral_sub (Lib.Haar.integrable_of_continuous (f := fun U => g U * ψ U)
        (g.continuous.mul ψ.continuous) _)
      (Lib.Haar.integrable_of_continuous (f := fun U => Lib.Misc.proj (Lib.Haar.memLp_xc hY a) m U * ψ U)
        ((Lib.Misc.proj (Lib.Haar.memLp_xc hY a) m).continuous.mul ψ.continuous) _), e1, e2, sub_self]
  have h0 := key q hq
  have hz := Lib.Haar.eq_zero_of_integral_sq q.continuous (by simpa only [sq] using h0)
  rw [← hge]
  funext U
  have := congrFun hz U
  simp only [q, ContinuousMap.sub_apply, Pi.zero_apply, sub_eq_zero] at this
  exact this

omit [Fintype ι] [DecidableEq ι] in
theorem inner_toLp_toLp {ν : Measure (ι → SU N)} {f g : (ι → SU N) → ℝ} (hf : MemLp f 2 ν)
    (hg : MemLp g 2 ν) : ⟪hf.toLp f, hg.toLp g⟫ = ∫ U, f U * g U ∂ν := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with U h1 h2
  simp only [h1, h2, RCLike.inner_apply, conj_trivial]
  rw [mul_comm]

omit [Fintype ι] [DecidableEq ι] in
/-- `L²` convergence passes to the integrals against a fixed `L²` function. -/
theorem tendsto_integral_mul {ν : Measure (ι → SU N)} {fs : ℕ → (ι → SU N) → ℝ}
    {f g : (ι → SU N) → ℝ} (hfs : ∀ n, MemLp (fs n) 2 ν) (hf : MemLp f 2 ν) (hg : MemLp g 2 ν)
    (h : Tendsto (fun n => ∫ U, (f U - fs n U) ^ 2 ∂ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ U, fs n U * g U ∂ν) atTop (𝓝 (∫ U, f U * g U ∂ν)) := by
  have hL : Tendsto (fun n => (hfs n).toLp (fs n)) atTop (𝓝 (hf.toLp f)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have e : ∀ n, ‖(hfs n).toLp (fs n) - hf.toLp f‖ =
        Real.sqrt (∫ U, (f U - fs n U) ^ 2 ∂ν) := by
      intro n
      rw [← MemLp.toLp_sub, ← Real.sqrt_sq (norm_nonneg _), Lib.Misc.norm_sq_toLp]
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun U => by simp only [Pi.sub_apply]; ring)
    simp_rw [e]
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h
  have := Filter.Tendsto.inner (𝕜 := ℝ) hL (tendsto_const_nhds (x := hg.toLp g))
  simp only [inner_toLp_toLp] at this
  exact this

omit [DecidableEq ι] in
theorem tendsto_law {μ : Measure (ι → SU N)} (d : Lib.Haar.LawData μ) {fs : ℕ → (ι → SU N) → ℝ}
    {f : (ι → SU N) → ℝ} (hfs : ∀ n, MemLp (fs n) 2 (HS.haar ι N)) (hf : MemLp f 2 (HS.haar ι N))
    (h : Tendsto (fun n => ∫ U, (f U - fs n U) ^ 2 ∂HS.haar ι N) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ U, (f U - fs n U) ^ 2 ∂μ) atTop (𝓝 0) := by
  have hb : ∀ n, ∫ U, (f U - fs n U) ^ 2 ∂μ ≤ d.A * ∫ U, (f U - fs n U) ^ 2 ∂HS.haar ι N := by
    intro n
    have hm := hf.sub (hfs n)
    have I : Integrable (fun U => (f U - fs n U) ^ 2) (HS.haar ι N) :=
      (memLp_two_iff_integrable_sq hm.1).1 hm
    rw [d.integral_eq, ← integral_const_mul]
    exact integral_mono_of_nonneg
      (Eventually.of_forall fun U => mul_nonneg (d.ha.le.trans (d.hb U).1) (sq_nonneg _))
      (I.const_mul _)
      (Eventually.of_forall fun U => mul_le_mul_of_nonneg_right (d.hb U).2 (sq_nonneg _))
  have h2 := h.const_mul d.A
  rw [mul_zero] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun n => integral_nonneg fun U => sq_nonneg _) hb

/-- **Integration by parts**: `E⟨𝖸, Z⟩ = E[F ∂*Z]` for `F ∈ H¹(μ)` with weak gradient `𝖸`. -/
theorem ibp {μ : Measure (ι → SU N)} [IsProbabilityMeasure μ] (d : Lib.Haar.LawData μ)
    {F : (ι → SU N) → ℝ} {Y Z : (ι → SU N) → (ι → Lie N)} {g : (ι → SU N) → ℝ}
    (hF : MemLp F 2 μ) (hw : HS.IsWeakGrad F Y) (hY : MemLp Y 2 μ) (hZ : HS.IsDivergence μ Z g) :
    ∫ U, ∑ e, inner ℝ (Y U e) (Z U e) ∂μ = ∫ U, F U * g U ∂μ := by
  have hFh := d.memLp_haar hF
  have hYh := d.memLp_haar hY
  set p : ℕ → (ι → SU N) → ℝ := fun m => (Lib.Misc.proj hFh m : (ι → SU N) → ℝ)
  set P : HS.VecIdx ι N → ℕ → (ι → SU N) → ℝ := fun a m => (Lib.Misc.proj (Lib.Haar.memLp_xc hYh a) m : _)
  have hpc : ∀ m, Continuous (p m) := fun m => (Lib.Misc.proj hFh m).continuous
  have hPc : ∀ a m, Continuous (P a m) := fun a m => (Lib.Misc.proj (Lib.Haar.memLp_xc hYh a) m).continuous
  -- the identity for `p_m`
  have hid : ∀ m, ∫ U, p m U * g U ∂μ = ∑ a, ∫ U, P a m U * Lib.Haar.xc Z a U ∂μ := by
    intro m
    have hs := Lib.Haar.isSmooth_of_mem_Vm (Lib.Misc.proj_mem hFh m)
    rw [← hZ.2.2 _ hs, ← integral_finsetSum _ fun a _ =>
      Lib.Haar.integrable_mul_L2 (Lib.Haar.memLp_of_continuous (hPc a m) μ 2) (Lib.Haar.memLp_xc hZ.1 a)]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only
    rw [Lib.Haar.gradPair_eq hs]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := congrFun (vD_proj hFh hYh hw m a) U
    simp only [Lib.Haar.vD] at this
    rw [this]; rfl
  -- the limits
  have hl1 : Tendsto (fun m => ∫ U, p m U * g U ∂μ) atTop (𝓝 (∫ U, F U * g U ∂μ)) :=
    tendsto_integral_mul (fun m => Lib.Haar.memLp_of_continuous (hpc m) μ 2) hF hZ.2.1
      (tendsto_law d (fun m => Lib.Haar.memLp_of_continuous (hpc m) _ 2) hFh (Lib.Misc.tendsto_proj hFh))
  have hl2 : Tendsto (fun m => ∑ a, ∫ U, P a m U * Lib.Haar.xc Z a U ∂μ) atTop
      (𝓝 (∑ a, ∫ U, Lib.Haar.xc Y a U * Lib.Haar.xc Z a U ∂μ)) :=
    tendsto_finsetSum _ fun a _ =>
      tendsto_integral_mul (fun m => Lib.Haar.memLp_of_continuous (hPc a m) μ 2) (Lib.Haar.memLp_xc hY a)
        (Lib.Haar.memLp_xc hZ.1 a) (tendsto_law d (fun m => Lib.Haar.memLp_of_continuous (hPc a m) _ 2)
          (Lib.Haar.memLp_xc hYh a) (Lib.Misc.tendsto_proj (Lib.Haar.memLp_xc hYh a)))
  simp_rw [hid] at hl1
  rw [tendsto_nhds_unique hl1 hl2, ← integral_finsetSum _ fun a _ =>
    Lib.Haar.integrable_mul_L2 (Lib.Haar.memLp_xc hY a) (Lib.Haar.memLp_xc hZ.1 a)]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only
  rw [Lib.Haar.inner_recon]
  rfl

end YMFlow.M2.Proofs.HSBound
