module

public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Data.Set.Finite.List
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import YMFlow.M2.Statements.Linear
public import YMFlow.Lib.Haar.Haar02
public import YMFlow.Lib.Haar.Haar04
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.OneStep.OneStep04
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart06

/-!
# YMFlow.Lib.Haar.Haar05

Library subject `Haar`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.HSForm.Lap`
- `YMFlow.M2.Proofs.HSForm.Chart`
- `YMFlow.M2.Proofs.HSForm.Calc`
- `YMFlow.M2.Proofs.HSForm.Haar`
- `YMFlow.M2.Proofs.HSForm.Fields`
- `YMFlow.M2.Proofs.HSForm.Bochner`
- `YMFlow.M2.Proofs.HSForm.BochnerInt`
- `YMFlow.M2.Proofs.HSForm.PartF`
- `YMFlow.M2.Proofs.HSForm.Poinc`
- `YMFlow.M2.Proofs.HSForm.Frame`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `R_a` as a linear map of `V_m`. -/
def dV (a : HS.VecIdx ι N) (m : ℕ) : Vm ι N m →ₗ[ℝ] Vm ι N m where
  toFun f := ⟨Classical.choose (vD_mem_Vm a f.2), (Classical.choose_spec (vD_mem_Vm a f.2)).1⟩
  map_add' f g := by
    apply Subtype.ext
    apply DFunLike.coe_injective
    simp only [Submodule.coe_add, ContinuousMap.coe_add]
    rw [(Classical.choose_spec (vD_mem_Vm a (f + g).2)).2,
      (Classical.choose_spec (vD_mem_Vm a f.2)).2, (Classical.choose_spec (vD_mem_Vm a g.2)).2]
    funext U
    exact vDeriv_add (isSmooth_of_mem_Vm f.2) (isSmooth_of_mem_Vm g.2) U _
  map_smul' c f := by
    apply Subtype.ext
    apply DFunLike.coe_injective
    simp only [SetLike.val_smul, ContinuousMap.coe_smul, RingHom.id_apply]
    rw [(Classical.choose_spec (vD_mem_Vm a (c • f).2)).2,
      (Classical.choose_spec (vD_mem_Vm a f.2)).2]
    funext U
    exact vDeriv_const_mul (isSmooth_of_mem_Vm f.2) c U _

theorem dV_apply (a : HS.VecIdx ι N) {m : ℕ} (f : Vm ι N m) :
    ((dV a m f : Vm ι N m) : (ι → SU N) → ℝ) = vD (f : (ι → SU N) → ℝ) a :=
  (Classical.choose_spec (vD_mem_Vm a f.2)).2

/-- `-Δ = -Σ_a R_a R_a` on `V_m`. -/
def lapV (m : ℕ) : Vm ι N m →ₗ[ℝ] Vm ι N m := -∑ a, (dV a m).comp (dV a m)

theorem lapV_apply {m : ℕ} (f : Vm ι N m) (U : ι → SU N) :
    ((lapV m f : Vm ι N m) : (ι → SU N) → ℝ) U = -∑ a, vD (vD (f : (ι → SU N) → ℝ) a) a U := by
  simp only [lapV, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    Submodule.coe_neg, Submodule.coe_sum, ContinuousMap.coe_neg, ContinuousMap.coe_sum,
    Pi.neg_apply, Finset.sum_apply, dV_apply]

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ}
variable {ι : Type}

/-- **Key lemma.** A smooth function of the field agrees near `U` with an ambient function which is
`C^∞` at `U`. -/
theorem exists_chart [Fintype ι] {F : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) (U : ι → SU N) :
    ∃ G : (ι → YMFlow.Lib.SUChart.Mat N) → ℝ, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G (YMFlow.Lib.SUChart.cf U) ∧
      ∀ᶠ M in 𝓝 (YMFlow.Lib.SUChart.cf U), ∀ V : ι → SU N, YMFlow.Lib.SUChart.cf V = M → F V = G M := by
  set φ : (ι → Lie N) → ℝ := fun a => F (HS.expMul a U)
  set L : (ι → YMFlow.Lib.SUChart.Mat N) → (ι → Lie N) := fun M e => YMFlow.Lib.SUChart.lg N (M e * star (U e : YMFlow.Lib.SUChart.Mat N))
  have hU1 : ∀ e, (U e : YMFlow.Lib.SUChart.Mat N) * star (U e : YMFlow.Lib.SUChart.Mat N) = 1 := fun e =>
    Unitary.mul_star_self_of_mem (Matrix.mem_specialUnitaryGroup_iff.1 (U e).2).1
  have hL0 : L (YMFlow.Lib.SUChart.cf U) = 0 := by
    funext e
    simp only [L, YMFlow.Lib.SUChart.cf, hU1, YMFlow.Lib.SUChart.lg_one, Pi.zero_apply]
  refine ⟨φ ∘ L, ?_, ?_⟩
  · have hφ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ (L (YMFlow.Lib.SUChart.cf U)) := by
      rw [hL0]; exact hF U
    refine hφ.comp (YMFlow.Lib.SUChart.cf U) (contDiffAt_pi.2 fun e => ?_)
    have hlin : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun M : ι → YMFlow.Lib.SUChart.Mat N => M e * star (U e : YMFlow.Lib.SUChart.Mat N)) :=
      (contDiff_apply ℝ (YMFlow.Lib.SUChart.Mat N) e).mul contDiff_const
    have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (YMFlow.Lib.SUChart.lg N) (YMFlow.Lib.SUChart.cf U e * star (U e : YMFlow.Lib.SUChart.Mat N)) := by
      rw [show YMFlow.Lib.SUChart.cf U e * star (U e : YMFlow.Lib.SUChart.Mat N) = 1 from hU1 e]; exact YMFlow.Lib.SUChart.contDiffAt_lg
    exact ContDiffAt.comp (g := YMFlow.Lib.SUChart.lg N) (f := fun M : ι → YMFlow.Lib.SUChart.Mat N => M e * star (U e : YMFlow.Lib.SUChart.Mat N)) (YMFlow.Lib.SUChart.cf U)
      h1 hlin.contDiffAt
  · have hev : ∀ e, ∀ᶠ M in 𝓝 (YMFlow.Lib.SUChart.cf U), ∀ h : M e * star (U e : YMFlow.Lib.SUChart.Mat N) ∈
        Matrix.specialUnitaryGroup (Fin N) ℂ,
        expSU (YMFlow.Lib.SUChart.lg N (M e * star (U e : YMFlow.Lib.SUChart.Mat N))) = ⟨_, h⟩ := by
      intro e
      have ht : Tendsto (fun M : ι → YMFlow.Lib.SUChart.Mat N => M e * star (U e : YMFlow.Lib.SUChart.Mat N)) (𝓝 (YMFlow.Lib.SUChart.cf U)) (𝓝 1) := by
        have hc : Continuous (fun M : ι → YMFlow.Lib.SUChart.Mat N => M e * star (U e : YMFlow.Lib.SUChart.Mat N)) :=
          (continuous_apply e).mul continuous_const
        have := hc.tendsto (YMFlow.Lib.SUChart.cf U)
        rwa [show YMFlow.Lib.SUChart.cf U e * star (U e : YMFlow.Lib.SUChart.Mat N) = 1 from hU1 e] at this
      exact ht.eventually YMFlow.Lib.SUChart.eventually_expSU_lg
    filter_upwards [Filter.eventually_all.2 hev] with M hM V hV
    subst hV
    show F V = F (HS.expMul (L (YMFlow.Lib.SUChart.cf V)) U)
    congr 1
    funext e
    have hmem : (V e : YMFlow.Lib.SUChart.Mat N) * star (U e : YMFlow.Lib.SUChart.Mat N) ∈ Matrix.specialUnitaryGroup (Fin N) ℂ :=
      (V e * (U e)⁻¹).2
    have h : expSU (YMFlow.Lib.SUChart.lg N ((V e : YMFlow.Lib.SUChart.Mat N) * star (U e : YMFlow.Lib.SUChart.Mat N))) = ⟨_, hmem⟩ := hM e hmem
    apply Subtype.ext
    show (V e : YMFlow.Lib.SUChart.Mat N) = ((expSU (YMFlow.Lib.SUChart.lg N ((V e : YMFlow.Lib.SUChart.Mat N) * star (U e : YMFlow.Lib.SUChart.Mat N))) : SU N) : YMFlow.Lib.SUChart.Mat N) *
      (U e : YMFlow.Lib.SUChart.Mat N)
    rw [h]
    show (V e : YMFlow.Lib.SUChart.Mat N) = (V e : YMFlow.Lib.SUChart.Mat N) * star (U e : YMFlow.Lib.SUChart.Mat N) * (U e : YMFlow.Lib.SUChart.Mat N)
    rw [mul_assoc, Unitary.star_mul_self_of_mem
      (Matrix.mem_specialUnitaryGroup_iff.1 (U e).2).1, mul_one]

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The chart of a smooth function on the ambient space `Amb ι N`, with the derivative formula
near `U`. -/
theorem exists_chart' {F : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) (U : ι → SU N) :
    ∃ G : Amb ι N → ℝ, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G (cfA U) ∧
      (∀ᶠ V in 𝓝 U, ∀ᶠ M in 𝓝 (cfA V), ∀ V' : ι → SU N, cfA V' = M → F V' = G M) ∧
      (∀ᶠ V in 𝓝 U, DifferentiableAt ℝ G (cfA V)) ∧
      ∀ᶠ V in 𝓝 U, ∀ v, HasDerivAt (fun t : ℝ => F (HS.expMul (t • v) V))
        (fderiv ℝ G (cfA V) (dirA v V)) 0 := by
  obtain ⟨G₀, hG₀, hev₀⟩ := exists_chart hF U
  set G : Amb ι N → ℝ := fun M => G₀ (ofAmb ι N M)
  have hG : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G (cfA U) :=
    hG₀.comp (cfA U) (ofAmb ι N).contDiff.contDiffAt
  have hev : ∀ᶠ M in 𝓝 (cfA U), ∀ V : ι → SU N, cfA V = M → F V = G M := by
    have ht : Tendsto (ofAmb ι N) (𝓝 (cfA U)) (𝓝 (YMFlow.Lib.SUChart.cf U)) := (ofAmb ι N).continuous.tendsto _
    filter_upwards [ht.eventually hev₀] with M hM V hV
    exact hM V (by rw [← hV]; rfl)
  have h1 : ∀ᶠ V in 𝓝 U, ∀ᶠ M in 𝓝 (cfA V), ∀ V' : ι → SU N, cfA V' = M → F V' = G M :=
    (continuous_cfA.tendsto U).eventually (eventually_eventually_nhds.2 hev)
  have h2 : ∀ᶠ V in 𝓝 U, DifferentiableAt ℝ G (cfA V) := by
    have := (hG.of_le (by simp : ((1 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).eventually
      (by simp)
    exact ((continuous_cfA.tendsto U).eventually this).mono fun V hV =>
      hV.differentiableAt (by simp)
  refine ⟨G, hG, h1, h2, ?_⟩
  filter_upwards [h1, h2] with V hV1 hV2 v
  have hc := hasDerivAt_cfA_curve v V
  have hd : HasDerivAt (fun t : ℝ => G (cfA (HS.expMul (t • v) V)))
      (fderiv ℝ G (cfA V) (dirA v V)) 0 :=
    hV2.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc (by rw [zero_smul, YMFlow.Lib.SUChart.expMul_zero])
  refine hd.congr_of_eventuallyEq ?_
  have ht : Tendsto (fun t : ℝ => cfA (HS.expMul (t • v) V)) (𝓝 0) (𝓝 (cfA V)) :=
    (continuous_cfA.tendsto V).comp (tendsto_cf_curve v V)
  filter_upwards [ht.eventually hV1] with t ht
  exact ht _ rfl

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar.IsSmooth

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem continuous {F : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun U => ?_
  obtain ⟨G, hG, h1, -, -⟩ := exists_chart' hF U
  have hcG : ContinuousAt (fun V => G (cfA V)) U :=
    hG.continuousAt.comp continuous_cfA.continuousAt
  refine hcG.congr ?_
  filter_upwards [h1] with V hV
  exact (hV.self_of_nhds V rfl).symm

omit [DecidableEq ι] in
/-- The derivative of a smooth function in a fixed direction is smooth. -/
theorem vDeriv {F : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) (v : ι → Lie N) :
    HS.IsSmooth (fun V => HS.vDeriv F V v) := by
  intro U
  obtain ⟨G, hG, -, -, h4⟩ := exists_chart' hF U
  have hdG : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ G) (cfA U) :=
    hG.fderiv_right (by simp)
  have hcurve : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun a : ι → Lie N => cfA (HS.expMul a U)) 0 := (contDiff_cfA_expMul U).contDiffAt
  have hdG' : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun a : ι → Lie N => fderiv ℝ G (cfA (HS.expMul a U))) 0 := by
    have h0 : cfA (HS.expMul (0 : ι → Lie N) U) = cfA U := by rw [YMFlow.Lib.SUChart.expMul_zero]
    rw [← h0] at hdG
    exact hdG.comp (0 : ι → Lie N) hcurve
  have hdir : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun a : ι → Lie N => dirA v (HS.expMul a U)) 0 := by
    have hlin : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun M : ι → YMFlow.Lib.SUChart.Mat N => toAmb ι N (fun e => (v e).mat * M e)) :=
      (toAmb ι N).contDiff.comp (contDiff_pi.2 fun e =>
        contDiff_const.mul (contDiff_apply ℝ (YMFlow.Lib.SUChart.Mat N) e))
    exact (hlin.comp (contDiff_cf_expMul U)).contDiffAt
  refine (hdG'.clm_apply hdir).congr_of_eventuallyEq ?_
  filter_upwards [(tendsto_expMul U).eventually h4] with a ha
  exact (ha v).deriv

omit [DecidableEq ι] in
theorem continuous_vDeriv {F : (ι → SU N) → ℝ} (hF : HS.IsSmooth F)
    (v : ι → Lie N) : Continuous (fun V => HS.vDeriv F V v) :=
  IsSmooth.continuous (IsSmooth.vDeriv hF v)

end YMFlow.Lib.Haar.IsSmooth

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- **The commutator** `R_v R_w F - R_w R_v F = R_{[w,v]} F` (linkwise bracket). -/
theorem vDeriv_comm {F : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) (U : ι → SU N)
    (v w : ι → Lie N) :
    HS.vDeriv (fun V => HS.vDeriv F V w) U v - HS.vDeriv (fun V => HS.vDeriv F V v) U w =
      HS.vDeriv F U (fun e => YMFlow.Lib.SUChart.br_HSForm (w e) (v e)) := by
  obtain ⟨G, hG, -, -, h4⟩ := exists_chart' hF U
  have h5 : HS.vDeriv F U (fun e => YMFlow.Lib.SUChart.br_HSForm (w e) (v e)) =
      fderiv ℝ G (cfA U) (dirA (fun e => YMFlow.Lib.SUChart.br_HSForm (w e) (v e)) U) := (h4.self_of_nhds _).deriv
  rw [vDeriv_vDeriv_chart U hG h4 v w, vDeriv_vDeriv_chart U hG h4 w v,
    (hG.isSymmSndFDerivAt (by simpa using YMFlow.Lib.OneStep.h2top)) (dirA v U) (dirA w U), h5]
  rw [add_sub_add_left_eq_sub, ← map_sub]
  congr 1
  funext e
  simp only [dirA, YMFlow.Lib.SUChart.br_mat_HSForm, toAmb, lmulL, dir, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk]
  change (w e).mat * ((v e).mat * (U e : YMFlow.Lib.SUChart.Mat N)) - (v e).mat * ((w e).mat * (U e : YMFlow.Lib.SUChart.Mat N)) = _
  noncomm_ring

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι]

/-- `∫ R_v F = 0` for a smooth `F` (the flow of `R_v` preserves Haar measure). -/
theorem integral_vDeriv_eq_zero {F : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) (v : ι → Lie N) :
    ∫ U, HS.vDeriv F U v ∂HS.haar ι N = 0 := by
  have hc := IsSmooth.continuous hF
  have hc' := IsSmooth.continuous_vDeriv hF v
  obtain ⟨C, hC⟩ := exists_bound hc'
  have hmeas : ∀ t : ℝ, AEStronglyMeasurable (fun U => F (HS.expMul (t • v) U)) (HS.haar ι N) :=
    fun t => (hc.comp (continuous_expMul_right (t • v))).aestronglyMeasurable
  have hconst : ∀ t : ℝ, ∫ U, F (HS.expMul (t • v) U) ∂HS.haar ι N = ∫ U, F U ∂HS.haar ι N :=
    fun t => integral_expMul (t • v) hc.aestronglyMeasurable
  have hD := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := (0 : ℝ))
    (F := fun t U => F (HS.expMul (t • v) U))
    (F' := fun t U => HS.vDeriv F (HS.expMul (t • v) U) v) (bound := fun _ => C)
    Filter.univ_mem (Eventually.of_forall hmeas) (integrable_of_continuous
      (hc.comp (continuous_expMul_right _)) _)
    ((hc'.comp (continuous_expMul_right _)).aestronglyMeasurable)
    (Eventually.of_forall fun U t _ => by
      simpa [Real.norm_eq_abs] using hC (HS.expMul (t • v) U))
    (integrable_const C)
    (Eventually.of_forall fun U t _ => hasDerivAt_curve hF U v t)).2
  simp only [hconst, zero_smul, YMFlow.Lib.SUChart.expMul_zero] at hD
  exact (hD.unique (hasDerivAt_const (0 : ℝ) _))

/-- Integration by parts: `∫ R_v F · G = -∫ F · R_v G` for smooth `F`, `G`. -/
theorem integral_vDeriv_mul {F G : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) (hG : HS.IsSmooth G)
    (v : ι → Lie N) :
    ∫ U, HS.vDeriv F U v * G U ∂HS.haar ι N = -∫ U, F U * HS.vDeriv G U v ∂HS.haar ι N := by
  have h0 := integral_vDeriv_eq_zero (isSmooth_mul hF hG) v
  have e : (fun U => HS.vDeriv (fun V => F V * G V) U v) =
      fun U => HS.vDeriv F U v * G U + F U * HS.vDeriv G U v :=
    funext fun U => vDeriv_mul hF hG U v
  rw [e, integral_add] at h0
  · linarith
  · exact integrable_of_continuous ((IsSmooth.continuous_vDeriv hF v).mul
      (IsSmooth.continuous hG)) _
  · exact integrable_of_continuous ((IsSmooth.continuous hF).mul
      (IsSmooth.continuous_vDeriv hG v)) _

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem continuous_grad {F : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) : Continuous (HS.grad F) := by
  have : HS.grad F = fun U e => ∑ A, HS.vDeriv F U (HS.basisAt (e, A)) • bs N A :=
    funext fun U => funext fun e => grad_eq hF U e
  rw [this]
  exact continuous_pi fun e => continuous_finsetSum _ fun A _ =>
    (IsSmooth.continuous_vDeriv hF _).smul continuous_const

theorem isSmooth_vD {F : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) (a : HS.VecIdx ι N) :
    HS.IsSmooth (vD F a) := IsSmooth.vDeriv hF _

theorem continuous_vD {F : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) (a : HS.VecIdx ι N) :
    Continuous (vD F a) := IsSmooth.continuous (isSmooth_vD hF a)

/-- `Σ_a 𝖷^a [R_a, R_b] F = -2 Σ_c Q_bc R_c F`. -/
theorem sum_comm_frame {F : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) (x : ι → Lie N)
    (U : ι → SU N) (b : HS.VecIdx ι N) :
    ∑ a, cmp x a * (vD (vD F b) a U - vD (vD F a) b U) =
      -2 * ∑ c, qf x b c * vD F c U := by
  have h1 : ∀ a, vD (vD F b) a U - vD (vD F a) b U =
      HS.vDeriv F U (fun e => YMFlow.Lib.SUChart.br_HSForm (HS.basisAt b e) (HS.basisAt a e)) :=
    fun a => vDeriv_comm hF U (HS.basisAt a) (HS.basisAt b)
  simp_rw [h1]
  rw [show ∑ a, cmp x a * HS.vDeriv F U (fun e => YMFlow.Lib.SUChart.br_HSForm (HS.basisAt b e) (HS.basisAt a e)) =
      HS.vDeriv F U (∑ a : HS.VecIdx ι N, cmp x a •
        (fun e => YMFlow.Lib.SUChart.br_HSForm (HS.basisAt b e) (HS.basisAt a e))) by
    rw [vDeriv_sum_dir hF]
    exact Finset.sum_congr rfl fun a _ => (vDeriv_smul_dir hF U _ _).symm]
  rw [sum_cmp_br, vDeriv_eq_sum hF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [cmp_single_br]
  unfold vD; ring

omit [DecidableEq ι] in
theorem continuous_field {X : (ι → SU N) → (ι → Lie N)} (hX : ∀ a, HS.IsSmooth (xc X a)) :
    Continuous X := continuous_of_cmp fun a => IsSmooth.continuous (hX a)

theorem isSmooth_divH {H : (ι → SU N) → ℝ} (hH : HS.IsSmooth H) {X : (ι → SU N) → (ι → Lie N)}
    (hX : ∀ a, HS.IsSmooth (xc X a)) : HS.IsSmooth (divH H X) :=
  isSmooth_sum _ fun a _ => isSmooth_add (isSmooth_neg (isSmooth_vD (hX a) a))
    (isSmooth_mul (hX a) (isSmooth_vD hH a))

theorem isSmooth_dX {X : (ι → SU N) → (ι → Lie N)} (hX : ∀ a, HS.IsSmooth (xc X a))
    (a b : HS.VecIdx ι N) : HS.IsSmooth (fun U => dX X U a b) := by
  have : (fun U => dX X U a b) =
      fun U => vD (xc X b) a U - vD (xc X a) b U + 2 * qf (X U) a b := by
    funext U; simp only [dX, ite_lbp]
  rw [this]
  exact isSmooth_add (isSmooth_sub (isSmooth_vD (hX b) a) (isSmooth_vD (hX a) b))
    (isSmooth_mul (isSmooth_const 2) (isSmooth_qf hX a b))

/-- The derivative of the divergence. -/
theorem vD_divH {H : (ι → SU N) → ℝ} (hH : HS.IsSmooth H) {X : (ι → SU N) → (ι → Lie N)}
    (hX : ∀ a, HS.IsSmooth (xc X a)) (a : HS.VecIdx ι N) (U : ι → SU N) :
    vD (divH H X) a U = ∑ b, (-vD (vD (xc X b) b) a U +
      (vD (xc X b) a U * vD H b U + xc X b U * vD (vD H b) a U)) := by
  have h := vDeriv_sum Finset.univ
    (F := fun b V => -vD (xc X b) b V + xc X b V * vD H b V)
    (fun b _ => isSmooth_add (isSmooth_neg (isSmooth_vD (hX b) b))
      (isSmooth_mul (hX b) (isSmooth_vD hH b))) U (HS.basisAt a)
  refine h.trans (Finset.sum_congr rfl fun b _ => ?_)
  rw [vDeriv_add (isSmooth_neg (isSmooth_vD (hX b) b)) (isSmooth_mul (hX b) (isSmooth_vD hH b)),
    vDeriv_neg (isSmooth_vD (hX b) b), vDeriv_mul (hX b) (isSmooth_vD hH b)]
  rfl

theorem integral_vD_eq_zero {F : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) (a : HS.VecIdx ι N) :
    ∫ U, vD F a U ∂HS.haar ι N = 0 := integral_vDeriv_eq_zero hF _

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {H : (ι → SU N) → ℝ} (hH : HS.IsSmooth H) {X : (ι → SU N) → (ι → Lie N)}
  (hX : ∀ a, HS.IsSmooth (xc X a))
include hH hX

theorem step_one (U : ι → SU N) :
    ∑ a, vD (fun V => rho H V * (xc X a V * divH H X V)) a U =
      -rho H U * divH H X U ^ 2 + ∑ a, rho H U * (xc X a U * ∑ b, (-vD (vD (xc X b) b) a U +
        (vD (xc X b) a U * vD H b U + xc X b U * vD (vD H b) a U))) := by
  have e1 : ∀ a, vD (fun V => rho H V * (xc X a V * divH H X V)) a U =
      rho H U * (vD (xc X a) a U * divH H X U + xc X a U * ∑ b, (-vD (vD (xc X b) b) a U +
        (vD (xc X b) a U * vD H b U + xc X b U * vD (vD H b) a U)) -
        xc X a U * divH H X U * vD H a U) := by
    intro a
    rw [vD_rho_mul hH (isSmooth_mul (hX a) (isSmooth_divH hH hX)), ← vD_divH hH hX]
    unfold vD
    rw [vDeriv_mul (hX a) (isSmooth_divH hH hX)]
  rw [Finset.sum_congr rfl fun a _ => e1 a]
  exact alg_delta _ _ (fun a => vD (xc X a) a U) (fun a => xc X a U) (fun a => vD H a U) _ rfl

theorem step_two (U : ι → SU N) (a b : HS.VecIdx ι N) :
    vD (fun V => rho H V * (xc X a V * vD (xc X b) a V)) b U =
      rho H U * (vD (xc X a) b U * vD (xc X b) a U + xc X a U * vD (vD (xc X b) a) b U -
        xc X a U * vD (xc X b) a U * vD H b U) := by
  rw [vD_rho_mul hH (isSmooth_mul (hX a) (isSmooth_vD (hX b) a))]
  unfold vD
  rw [vDeriv_mul (F := xc X a) (G := fun V => HS.vDeriv (xc X b) V (HS.basisAt a)) (hX a)
    (isSmooth_vD (hX b) a)]

/-- The pointwise identity: a sum of derivatives `R_a(·)` is `ρ (-(δ𝖷)² + Σ_ab T_ab)`. -/
theorem pointwise (U : ι → SU N) :
    ∑ a, vD (fun V => rho H V * (xc X a V * divH H X V)) a U +
      ∑ a, ∑ b, vD (fun V => rho H V * (xc X a V * vD (xc X b) a V)) b U =
    rho H U * (-divH H X U ^ 2 + ∑ a, ∑ b, (vD (xc X b) a U * vD (xc X a) b U +
      xc X a U * xc X b U * vD (vD H b) a U -
      xc X a U * (vD (vD (xc X b) b) a U - vD (vD (xc X b) a) b U))) := by
  rw [step_one hH hX U]
  simp_rw [step_two hH hX U]
  rw [mul_add, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · ring
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem integral_pointwise :
    ∫ U, rho H U * (-divH H X U ^ 2 + ∑ a, ∑ b, (vD (xc X b) a U * vD (xc X a) b U +
      xc X a U * xc X b U * vD (vD H b) a U -
      xc X a U * (vD (vD (xc X b) b) a U - vD (vD (xc X b) a) b U))) ∂HS.haar ι N = 0 := by
  have s1 : ∀ a, HS.IsSmooth (fun V => rho H V * (xc X a V * divH H X V)) := fun a =>
    isSmooth_mul (isSmooth_rho hH) (isSmooth_mul (hX a) (isSmooth_divH hH hX))
  have s2 : ∀ a b, HS.IsSmooth (fun V => rho H V * (xc X a V * vD (xc X b) a V)) := fun a b =>
    isSmooth_mul (isSmooth_rho hH) (isSmooth_mul (hX a) (isSmooth_vD (hX b) a))
  simp_rw [← pointwise hH hX]
  rw [integral_add (integrable_finsetSum _ fun a _ => ic (continuous_vD (s1 a) a))
    (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      ic (continuous_vD (s2 a b) b)),
    integral_finsetSum _ fun a _ => ic (continuous_vD (s1 a) a),
    integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      ic (continuous_vD (s2 a b) b)]
  rw [Finset.sum_eq_zero fun a _ => integral_vD_eq_zero (s1 a) a, zero_add]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => ic (continuous_vD (s2 a b) b)]
  exact Finset.sum_eq_zero fun b _ => integral_vD_eq_zero (s2 a b) b

omit hX in
/-- The Hessian in the frame. -/
theorem vHess_frame (U : ι → SU N) :
    HS.vHess H U (X U) = ∑ a, ∑ b, xc X a U * xc X b U * vD (vD H b) a U := by
  rw [vHess_eq hH]
  have h1 : (fun V => HS.vDeriv H V (X U)) = fun V => ∑ b, cmp (X U) b * vD H b V :=
    funext fun V => vDeriv_eq_sum hH V (X U)
  rw [h1, vDeriv_sum _ (fun b _ => isSmooth_mul (isSmooth_const _) (isSmooth_vD hH b))]
  have h2 : ∀ b, HS.vDeriv (fun V => cmp (X U) b * vD H b V) U (X U) =
      ∑ a, cmp (X U) b * (cmp (X U) a * vD (vD H b) a U) := by
    intro b
    rw [vDeriv_const_mul (isSmooth_vD hH b), vDeriv_eq_sum (isSmooth_vD hH b), Finset.mul_sum]
    rfl
  rw [Finset.sum_congr rfl fun b _ => h2 b, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [xc]
  ring

/-- The integrand of the pointwise identity, in the final form. -/
theorem sum_T (U : ι → SU N) :
    ∑ a, ∑ b, (vD (xc X b) a U * vD (xc X a) b U + xc X a U * xc X b U * vD (vD H b) a U -
      xc X a U * (vD (vD (xc X b) b) a U - vD (vD (xc X b) a) b U)) =
    ∑ a, ∑ b, vD (xc X b) a U * vD (xc X a) b U + 2 * ∑ a, ∑ b, qf (X U) a b * vD (xc X a) b U
      + HS.vHess H U (X U) := by
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← vHess_frame hH (X := X) U]
  have hc : ∑ a, ∑ b, xc X a U * (vD (vD (xc X b) b) a U - vD (vD (xc X b) a) b U) =
      -2 * ∑ a, ∑ b, qf (X U) a b * vD (xc X a) b U := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => sum_comm_frame (hX b) (X U) U b
  rw [hc]
  ring

theorem continuous_T : Continuous (fun U => rho H U * (-divH H X U ^ 2 + ∑ a, ∑ b,
    (vD (xc X b) a U * vD (xc X a) b U + xc X a U * xc X b U * vD (vD H b) a U -
      xc X a U * (vD (vD (xc X b) b) a U - vD (vD (xc X b) a) b U)))) := by
  have c0 := IsSmooth.continuous (isSmooth_rho hH)
  have c1 := IsSmooth.continuous (isSmooth_divH hH hX)
  have c2 : ∀ a b, Continuous (vD (xc X b) a) := fun a b => continuous_vD (hX b) a
  have c3 : ∀ a, Continuous (xc X a) := fun a => IsSmooth.continuous (hX a)
  have c4 : ∀ a b, Continuous (vD (vD H b) a) := fun a b => continuous_vD (isSmooth_vD hH b) a
  have c5 : ∀ a b c, Continuous (vD (vD (xc X b) c) a) := fun a b c =>
    continuous_vD (isSmooth_vD (hX b) c) a
  refine c0.mul ((c1.pow 2).neg.add (continuous_finsetSum _ fun a _ =>
    continuous_finsetSum _ fun b _ => ?_))
  exact (((c2 a b).mul (c2 b a)).add (((c3 a).mul (c3 b)).mul (c4 a b))).sub
    ((c3 a).mul ((c5 a b b).sub (c5 b b a)))

omit hH in
theorem continuous_twoNormSq_dX : Continuous (fun U => HS.twoNormSq (dX X U)) := by
  simp only [HS.twoNormSq]
  exact continuous_const.mul (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    (IsSmooth.continuous (isSmooth_dX hX a b)).pow 2)

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology ENNReal
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The divergence is unique almost everywhere. -/
theorem div_unique {μ : Measure (ι → SU N)} [IsFiniteMeasure μ] {X : (ι → SU N) → (ι → Lie N)}
    {g g' : (ι → SU N) → ℝ} (h : HS.IsDivergence μ X g) (h' : HS.IsDivergence μ X g') :
    g =ᵐ[μ] g' := by
  have hd := ae_zero_of_smooth μ (h.2.1.sub h'.2.1) fun F hF => by
    have hF2 := memLp_of_continuous (IsSmooth.continuous hF) μ 2
    simp only [Pi.sub_apply, mul_sub]
    rw [integral_sub (integrable_mul_L2 hF2 h.2.1) (integrable_mul_L2 hF2 h'.2.1),
      ← h.2.2 F hF, ← h'.2.2 F hF, sub_self]
  filter_upwards [hd] with U hU
  simpa [sub_eq_zero] using hU

/-- The exterior derivative is unique almost everywhere (for Haar measure). -/
theorem ext_unique {X : (ι → SU N) → (ι → Lie N)} {G G' : (ι → SU N) → HS.TwoForm ι N}
    (h : HS.IsExtDeriv X G) (h' : HS.IsExtDeriv X G') (hG : MemLp G 2 (HS.haar ι N))
    (hG' : MemLp G' 2 (HS.haar ι N)) : G =ᵐ[HS.haar ι N] G' := by
  have hab : ∀ a b, (fun U => G U a b) =ᵐ[HS.haar ι N] fun U => G' U a b := by
    intro a b
    have hd := ae_zero_of_smooth (HS.haar ι N) ((memLp_twoForm hG a b).sub (memLp_twoForm hG' a b))
      fun φ hφ => by
        have hφ2 := memLp_of_continuous (IsSmooth.continuous hφ) (HS.haar ι N) 2
        simp only [Pi.sub_apply, mul_sub]
        rw [integral_sub (integrable_mul_L2 hφ2 (memLp_twoForm hG a b))
          (integrable_mul_L2 hφ2 (memLp_twoForm hG' a b))]
        simp_rw [mul_comm (φ _)]
        rw [h.2.2 φ hφ a b, h'.2.2 φ hφ a b, sub_self]
    filter_upwards [hd] with U hU
    simpa [sub_eq_zero] using hU
  have hall : ∀ᵐ U ∂HS.haar ι N, ∀ a b, G U a b = G' U a b := by
    rw [ae_all_iff]; intro a; rw [ae_all_iff]; exact hab a
  filter_upwards [hall] with U hU
  funext a b
  exact hU a b

/-- The energy is the value at any pair of square integrable witnesses. -/
theorem energy_eq {μ : Measure (ι → SU N)} (d : LawData μ) [IsFiniteMeasure μ]
    {X : (ι → SU N) → (ι → Lie N)} (hX : HS.InFd μ X) {g : (ι → SU N) → ℝ}
    {G : (ι → SU N) → HS.TwoForm ι N} (hg : HS.IsDivergence μ X g) (hG : HS.IsExtDeriv X G)
    (hG2 : MemLp G 2 μ) :
    HS.energy μ X = ∫⁻ U, ENNReal.ofReal (g U ^ 2 + HS.twoNormSq (G U)) ∂μ := by
  refine le_antisymm (iInf_le_of_le g (iInf_le_of_le G (iInf_le _ ⟨hX, hg, hG, hG2⟩)))
    (le_iInf fun g' => le_iInf fun G' => le_iInf fun h => ?_)
  obtain ⟨-, hg', hG', hG2'⟩ := h
  have e1 := div_unique hg hg'
  have e2 : G =ᵐ[μ] G' := d.ac (ext_unique hG hG' (d.memLp_haar hG2) (d.memLp_haar hG2'))
  refine le_of_eq (lintegral_congr_ae ?_)
  filter_upwards [e1, e2] with U h1 h2
  rw [h1, h2]

omit [DecidableEq ι] in
theorem integral_rho {H : (ι → SU N) → ℝ} (hH : HS.IsSmooth H) {μ : Measure (ι → SU N)}
    (hμ : μ = (HS.haar ι N).withDensity (fun U => ENNReal.ofReal (Real.exp (-H U)))) :
    Nonempty {d : LawData μ // d.w = rho H} := by
  obtain ⟨C, hC⟩ := exists_bound (IsSmooth.continuous hH)
  refine ⟨⟨⟨rho H, Real.exp (-C), Real.exp C, Real.exp_pos _,
    (IsSmooth.continuous (isSmooth_rho hH)).measurable, fun U => ⟨?_, ?_⟩, hμ⟩, rfl⟩⟩
  · exact Real.exp_le_exp.2 (neg_le_neg ((le_abs_self _).trans (hC U)))
  · exact Real.exp_le_exp.2 ((neg_le_abs _).trans (hC U))

/-- The weak divergence identity for the classical divergence. -/
theorem div_identity {H : (ι → SU N) → ℝ} (hH : HS.IsSmooth H) {X : (ι → SU N) → (ι → Lie N)}
    (hX : ∀ a, HS.IsSmooth (xc X a)) {F : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) :
    ∫ U, rho H U * HS.gradPair F U (X U) ∂HS.haar ι N =
      ∫ U, rho H U * (F U * divH H X U) ∂HS.haar ι N := by
  have hρX : ∀ a, HS.IsSmooth (fun V => rho H V * xc X a V) := fun a =>
    isSmooth_mul (isSmooth_rho hH) (hX a)
  have cρ := IsSmooth.continuous (isSmooth_rho hH)
  calc ∫ U, rho H U * HS.gradPair F U (X U) ∂HS.haar ι N
      = ∫ U, ∑ a, HS.vDeriv F U (HS.basisAt a) * (rho H U * xc X a U) ∂HS.haar ι N := by
        refine integral_congr_ae (Eventually.of_forall fun U => ?_)
        simp only
        rw [gradPair_eq hF, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by unfold xc; ring
    _ = ∑ a, ∫ U, HS.vDeriv F U (HS.basisAt a) * (rho H U * xc X a U) ∂HS.haar ι N :=
        integral_finsetSum _ fun a _ => ic ((IsSmooth.continuous_vDeriv hF _).mul
          (IsSmooth.continuous (hρX a)))
    _ = ∑ a, ∫ U, rho H U * (F U * (-vD (xc X a) a U + xc X a U * vD H a U)) ∂HS.haar ι N := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [integral_vDeriv_mul hF (hρX a), ← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun U => ?_)
        simp only
        rw [show HS.vDeriv (fun V => rho H V * xc X a V) U (HS.basisAt a) =
          vD (fun V => rho H V * xc X a V) a U from rfl, vD_rho_mul hH (hX a)]
        ring
    _ = ∫ U, ∑ a, rho H U * (F U * (-vD (xc X a) a U + xc X a U * vD H a U)) ∂HS.haar ι N :=
        (integral_finsetSum _ fun a _ => ic (cρ.mul ((IsSmooth.continuous hF).mul
          ((continuous_vD (hX a) a).neg.add ((IsSmooth.continuous (hX a)).mul
            (continuous_vD hH a)))))).symm
    _ = ∫ U, rho H U * (F U * divH H X U) ∂HS.haar ι N := by
        refine integral_congr_ae (Eventually.of_forall fun U => ?_)
        simp only [divH, Finset.mul_sum]

/-- The classical exterior derivative is the weak one. -/
theorem isExtDeriv_dX {X : (ι → SU N) → (ι → Lie N)} (hX : ∀ a, HS.IsSmooth (xc X a)) :
    HS.IsExtDeriv X (dX X) := by
  refine ⟨integrable_of_continuous (continuous_field hX) _,
    fun a b => ic (IsSmooth.continuous (isSmooth_dX hX a b)), fun φ hφ a b => ?_⟩
  have cφ := IsSmooth.continuous hφ
  have cq : Continuous (fun U => (if a.1 = b.1 then
      lieBracketPair (X U a.1) (lieBasis N a.2) (lieBasis N b.2) else 0)) := by
    have : (fun U => (if a.1 = b.1 then
        lieBracketPair (X U a.1) (lieBasis N a.2) (lieBasis N b.2) else 0)) =
        fun U => 2 * qf (X U) a b := funext fun U => ite_lbp _ _ _
    rw [this]
    exact continuous_const.mul (IsSmooth.continuous (isSmooth_qf hX a b))
  have i1 := integral_vDeriv_mul (hX b) hφ (HS.basisAt a)
  have i2 := integral_vDeriv_mul (hX a) hφ (HS.basisAt b)
  have e1 : (fun U => dX X U a b * φ U) = fun U =>
      (HS.vDeriv (xc X b) U (HS.basisAt a) * φ U - HS.vDeriv (xc X a) U (HS.basisAt b) * φ U) +
        (if a.1 = b.1 then lieBracketPair (X U a.1) (lieBasis N a.2) (lieBasis N b.2) else 0) *
          φ U := by
    funext U; simp only [dX, vD]; ring
  have e2 : (fun U => -(inner ℝ (X U b.1) (lieBasis N b.2)) * HS.vDeriv φ U (HS.basisAt a)
      + inner ℝ (X U a.1) (lieBasis N a.2) * HS.vDeriv φ U (HS.basisAt b)
      + (if a.1 = b.1 then lieBracketPair (X U a.1) (lieBasis N a.2) (lieBasis N b.2) else 0) *
        φ U) = fun U =>
      (-(xc X b U * HS.vDeriv φ U (HS.basisAt a)) + xc X a U * HS.vDeriv φ U (HS.basisAt b)) +
        (if a.1 = b.1 then lieBracketPair (X U a.1) (lieBasis N a.2) (lieBasis N b.2) else 0) *
          φ U := by
    funext U; simp only [xc, cmp]; ring
  have cx := fun c => IsSmooth.continuous (hX c)
  have cd := fun (v : ι → Lie N) => IsSmooth.continuous_vDeriv hφ v
  have cdx := fun c d => continuous_vD (hX c) d
  have I1 : Integrable (fun U => HS.vDeriv (xc X b) U (HS.basisAt a) * φ U) (HS.haar ι N) :=
    ic ((cdx b a).mul cφ)
  have I2 : Integrable (fun U => HS.vDeriv (xc X a) U (HS.basisAt b) * φ U) (HS.haar ι N) :=
    ic ((cdx a b).mul cφ)
  have I3 : Integrable (fun U => (if a.1 = b.1 then
      lieBracketPair (X U a.1) (lieBasis N a.2) (lieBasis N b.2) else 0) * φ U) (HS.haar ι N) :=
    ic (cq.mul cφ)
  have I4 : Integrable (fun U => -(xc X b U * HS.vDeriv φ U (HS.basisAt a))) (HS.haar ι N) :=
    ic ((cx b).mul (cd _)).neg
  have I5 : Integrable (fun U => xc X a U * HS.vDeriv φ U (HS.basisAt b)) (HS.haar ι N) :=
    ic ((cx a).mul (cd _))
  have I12 : Integrable (fun U => HS.vDeriv (xc X b) U (HS.basisAt a) * φ U -
      HS.vDeriv (xc X a) U (HS.basisAt b) * φ U) (HS.haar ι N) := I1.sub I2
  have I45 : Integrable (fun U => -(xc X b U * HS.vDeriv φ U (HS.basisAt a)) +
      xc X a U * HS.vDeriv φ U (HS.basisAt b)) (HS.haar ι N) := I4.add I5
  rw [e1, e2, integral_add I12 I3, integral_add I45 I3, integral_sub I1 I2, integral_add I4 I5,
    integral_neg, i1, i2]
  ring

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `∫ f (-Δf) = Σ_a ∫ (R_a f)²`. -/
theorem integral_mul_lap {f : (ι → SU N) → ℝ} (hf : HS.IsSmooth f) :
    ∫ U, f U * -∑ a, vD (vD f a) a U ∂HS.haar ι N = ∑ a, ∫ U, vD f a U ^ 2 ∂HS.haar ι N := by
  have hI : ∀ a, Integrable (fun U => f U * vD (vD f a) a U) (HS.haar ι N) := fun a =>
    ic ((IsSmooth.continuous hf).mul (continuous_vD (isSmooth_vD hf a) a))
  have e : ∀ U, f U * -∑ a, vD (vD f a) a U = -∑ a, f U * vD (vD f a) a U := fun U => by
    rw [mul_neg, Finset.mul_sum]
  simp_rw [e]
  rw [integral_neg, integral_finsetSum _ fun a _ => hI a, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := integral_vDeriv_mul hf (isSmooth_vD hf a) (HS.basisAt a)
  rw [show ∫ U, f U * vD (vD f a) a U ∂HS.haar ι N =
    ∫ U, f U * HS.vDeriv (vD f a) U (HS.basisAt a) ∂HS.haar ι N from rfl, ← this]
  simp only [sq]
  rfl

theorem integral_lap {f : (ι → SU N) → ℝ} (hf : HS.IsSmooth f) :
    ∫ U, -∑ a, vD (vD f a) a U ∂HS.haar ι N = 0 := by
  rw [integral_neg, integral_finsetSum _ fun a _ => ic (continuous_vD (isSmooth_vD hf a) a)]
  simp [integral_vD_eq_zero (isSmooth_vD hf _)]

theorem lapV_maps (m : ℕ) : ∀ x ∈ V0 (ι := ι) (N := N) m, lapV m x ∈ V0 m := by
  intro x _
  simp only [V0, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, meanL,
    LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [lapV_apply]
  exact integral_lap (isSmooth_of_mem_Vm x.2)

/-- `-Δ` on the functions of mean zero. -/
def lap0 (m : ℕ) : V0 (ι := ι) (N := N) m →ₗ[ℝ] V0 (ι := ι) (N := N) m :=
  (lapV m).restrict (lapV_maps m)

theorem lapV_injective (m : ℕ) : Function.Injective (lap0 (ι := ι) (N := N) m) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have hx0 : (lapV m (x : Vm ι N m)) = 0 := congrArg Subtype.val hx
  set f : (ι → SU N) → ℝ := ⇑((x : Vm ι N m) : C(ι → SU N, ℝ))
  have hf : HS.IsSmooth f := isSmooth_of_mem_Vm (x : Vm ι N m).2
  have hlap : ∀ U, -∑ a, vD (vD f a) a U = 0 := fun U => by
    rw [← lapV_apply]; rw [hx0]; rfl
  have hsum : ∑ a, ∫ U, vD f a U ^ 2 ∂HS.haar ι N = 0 := by
    rw [← integral_mul_lap hf]; simp [hlap]
  have hzero : ∀ a, vD f a = 0 := by
    intro a
    refine eq_zero_of_integral_sq (continuous_vD hf a) ?_
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      integral_nonneg fun U => sq_nonneg _)).1 hsum a (Finset.mem_univ a)
  have hc : ∀ U, f U = f (fun _ => 1) := fun U =>
    const_of_vD_zero hf (fun a U => by rw [hzero a]; rfl) U _
  have hmean : ∫ U, f U ∂HS.haar ι N = 0 := x.2
  have : f = fun _ => 0 := by
    funext U
    rw [hc U]
    have : ∫ U, f U ∂HS.haar ι N = f (fun _ => 1) := by
      simp_rw [hc]; simp
    rw [← this, hmean]
  ext U
  exact congrFun this U

/-- `-Δ` is onto the functions of mean zero in `V_m`. -/
theorem exists_lap_preimage {m : ℕ} {v : C(ι → SU N, ℝ)} (hv : v ∈ Vm ι N m)
    (hmean : ∫ U, v U ∂HS.haar ι N = 0) :
    ∃ w ∈ Vm ι N m, ∀ U, -∑ a, vD (vD (w : (ι → SU N) → ℝ) a) a U = v U := by
  haveI : FiniteDimensional ℝ (V0 (ι := ι) (N := N) m) := inferInstance
  have hsurj := (LinearMap.injective_iff_surjective (K := ℝ) (V := V0 (ι := ι) (N := N) m)
    (f := lap0 m)).1 (lapV_injective (ι := ι) (N := N) m)
  obtain ⟨w, hw⟩ := hsurj ⟨⟨v, hv⟩, by simpa [V0, meanL] using hmean⟩
  refine ⟨((w : Vm ι N m) : C(ι → SU N, ℝ)), (w : Vm ι N m).2, fun U => ?_⟩
  rw [← lapV_apply]
  exact congrArg (fun z : V0 (ι := ι) (N := N) m => ((z : Vm ι N m) : C(ι → SU N, ℝ)) U) hw

theorem continuous_covDerivSq {Y : (ι → SU N) → (ι → Lie N)} (hY : ∀ a, HS.IsSmooth (xc Y a)) :
    Continuous (fun U => _root_.YMFlow.M2.HSForm.covDerivSq Y U) := by
  simp_rw [covDerivSq_eq]
  exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    ((continuous_vD (hY b) a).add (IsSmooth.continuous (isSmooth_qf hY a b))).pow 2

/-- The exterior derivative of a gradient vanishes. -/
theorem dX_grad {w : (ι → SU N) → ℝ} (hw : HS.IsSmooth w) (U : ι → SU N) (a b : HS.VecIdx ι N) :
    dX (HS.grad w) U a b = 0 := by
  have hxc : ∀ c, xc (HS.grad w) c = vD w c := fun c => funext fun V => cmp_grad hw V c
  simp only [dX, hxc]
  have hc := vDeriv_comm hw U (HS.basisAt a) (HS.basisAt b)
  rw [show vD (vD w b) a U - vD (vD w a) b U = HS.vDeriv (fun V => HS.vDeriv w V (HS.basisAt b)) U
    (HS.basisAt a) - HS.vDeriv (fun V => HS.vDeriv w V (HS.basisAt a)) U (HS.basisAt b) from rfl,
    hc, dir_br]
  split_ifs with h
  · rw [lieBracketPair_eq, inner_grad hw, ← vDeriv_add_dir hw, ← Pi.single_add, h]
    have : YMFlow.Lib.SUChart.br_HSForm (bs N b.2) (bs N a.2) + YMFlow.Lib.SUChart.br_HSForm (bs N a.2) (bs N b.2) = 0 :=
      YMFlow.Lib.SUChart.mat_injective (by simp only [YMFlow.Lib.SUChart.br_mat_HSForm, YMFlow.Lib.SUChart.lie_mat_add, YMFlow.Lib.SUChart.mat_zero]; noncomm_ring)
    rw [← h, this, Pi.single_zero, vDeriv_zero_dir]
  · rw [vDeriv_zero_dir, add_zero]

/-- `∫ f (-Δg) = Σ_a ∫ R_a f R_a g`. -/
theorem integral_mul_lap2 {f g : (ι → SU N) → ℝ} (hf : HS.IsSmooth f) (hg : HS.IsSmooth g) :
    ∫ U, f U * -∑ a, vD (vD g a) a U ∂HS.haar ι N =
      ∑ a, ∫ U, vD f a U * vD g a U ∂HS.haar ι N := by
  have hI : ∀ a, Integrable (fun U => f U * vD (vD g a) a U) (HS.haar ι N) := fun a =>
    ic ((IsSmooth.continuous hf).mul (continuous_vD (isSmooth_vD hg a) a))
  have e : ∀ U, f U * -∑ a, vD (vD g a) a U = -∑ a, f U * vD (vD g a) a U := fun U => by
    rw [mul_neg, Finset.mul_sum]
  simp_rw [e]
  rw [integral_neg, integral_finsetSum _ fun a _ => hI a, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := integral_vDeriv_mul hf (isSmooth_vD hg a) (HS.basisAt a)
  rw [show ∫ U, f U * vD (vD g a) a U ∂HS.haar ι N =
    ∫ U, f U * HS.vDeriv (vD g a) U (HS.basisAt a) ∂HS.haar ι N from rfl, ← this]
  rfl

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius ComplexConjugate
open Matrix
open YMFlow
variable {N : ℕ}

/-- `tr(A_i Y) = -N ⟪A_i, Y⟫` for `Y` in the Lie algebra. -/
theorem trace_eq_inner (A Y : Lie N) :
    (A.mat * Y.mat).trace = ((-(N : ℝ) * inner ℝ A Y : ℝ) : ℂ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Matrix.trace]
  apply Complex.ext
  · simp only [YMFlow.Lib.Misc.inner_eq, Complex.ofReal_re]
    have : (N : ℝ) ≠ 0 := by positivity
    field_simp
  · simp only [Complex.ofReal_im]
    exact trace_mul_im_eq_zero (YMFlow.Lib.SUChart.lie_star A) (YMFlow.Lib.SUChart.lie_star Y)

theorem complete_lie (Y : Lie N) :
    ∑ i, (((bs N i).mat * Y.mat).trace) • (bs N i).mat = (-(N : ℂ)) • Y.mat := by
  have h := congrArg Lie.mat ((bs N).sum_repr' Y)
  rw [YMFlow.Lib.SUChart.mat_sum] at h
  simp_rw [trace_eq_inner, YMFlow.Lib.SUChart.mat_smul] at h ⊢
  conv_rhs => rw [← h]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.coe_smul (inner ℝ (bs N i) Y), smul_smul]
  congr 1
  push_cast; ring

/-- Completeness for a skew-Hermitian matrix (not necessarily traceless). -/
theorem complete_skew {S : YMFlow.Lib.SUChart.Mat N} (hS : star S = -S) :
    ∑ i, (((bs N i).mat * S).trace) • (bs N i).mat = (-(N : ℂ)) • S + S.trace • (1 : YMFlow.Lib.SUChart.Mat N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Subsingleton.elim _ _
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set c : ℂ := S.trace / N
  have hcs : star c = -c := by
    have ht : star S.trace = -S.trace := by
      rw [← Matrix.trace_conjTranspose]; change (star S).trace = _; rw [hS, Matrix.trace_neg]
    simp only [c, star_div₀, ht, Complex.star_def, Complex.conj_natCast, neg_div]
  set S' : YMFlow.Lib.SUChart.Mat N := S - c • (1 : YMFlow.Lib.SUChart.Mat N)
  have hmem : S' ∈ lieSub N := by
    refine ⟨?_, ?_⟩
    · simp only [S', star_sub, star_smul, star_one, hS, hcs, neg_smul, sub_neg_eq_add]; abel
    · simp only [S', Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        smul_eq_mul, c]
      field_simp; ring
  have h : ∑ i, (((bs N i).mat * S').trace) • (bs N i).mat = (-(N : ℂ)) • S' :=
    complete_lie (⟨S', hmem⟩ : Lie N)
  have e : ∀ i, ((bs N i).mat * S).trace = ((bs N i).mat * S').trace := by
    intro i
    simp only [S', Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
      Matrix.trace_smul, YMFlow.Lib.SUChart.lie_trace, smul_zero, sub_zero]
  simp_rw [e]
  rw [h]
  simp only [S', smul_sub, smul_smul, c]
  rw [show -(N : ℂ) * (S.trace / N) = -S.trace by field_simp]
  simp only [neg_smul, sub_neg_eq_add]

/-- **Completeness of the basis**: `Σ_i tr(A_i P) A_i = -N P + tr(P) 1`. -/
theorem complete (P : YMFlow.Lib.SUChart.Mat N) :
    ∑ i, (((bs N i).mat * P).trace) • (bs N i).mat = (-(N : ℂ)) • P + P.trace • (1 : YMFlow.Lib.SUChart.Mat N) := by
  set S1 : YMFlow.Lib.SUChart.Mat N := (2⁻¹ : ℂ) • (P - star P)
  set S2 : YMFlow.Lib.SUChart.Mat N := (-(Complex.I / 2)) • (P + star P)
  have h1 : star S1 = -S1 := by
    simp only [S1, star_smul, star_sub, star_star]
    rw [show star (2⁻¹ : ℂ) = 2⁻¹ by simp]
    rw [← smul_neg, neg_sub]
  have h2 : star S2 = -S2 := by
    simp only [S2, star_smul, star_add, star_star]
    rw [show star (-(Complex.I / 2)) = Complex.I / 2 by apply Complex.ext <;> (simp; try norm_num)]
    rw [add_comm (star P), neg_smul, neg_neg]
  have hP : P = S1 + Complex.I • S2 := by
    ext i j
    simp only [S1, S2, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    linear_combination (1 / 2 : ℂ) * (P i j + (star P) i j) * Complex.I_sq
  have e : ∀ i, ((bs N i).mat * P).trace =
      ((bs N i).mat * S1).trace + Complex.I * ((bs N i).mat * S2).trace := by
    intro i
    conv_lhs => rw [hP]
    simp only [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  simp_rw [e, add_smul, Finset.sum_add_distrib, mul_smul]
  rw [← Finset.smul_sum, complete_skew h1, complete_skew h2]
  conv_rhs => rw [hP]
  simp only [smul_add, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, add_smul, smul_smul]
  rw [mul_comm Complex.I (-(N : ℂ))]
  abel

/-- `Σ_i A_i M A_i = M - N tr(M) 1`. -/
theorem sum_conj (M : YMFlow.Lib.SUChart.Mat N) :
    ∑ i, (bs N i).mat * M * (bs N i).mat = M - ((N : ℂ) * M.trace) • (1 : YMFlow.Lib.SUChart.Mat N) := by
  ext r s
  have key : ∀ p q : Fin N, (∑ i, (bs N i).mat r p * (bs N i).mat q s) =
      -(N : ℂ) * (if p = q ∧ r = s then 1 else 0) + (if p = r ∧ q = s then 1 else 0) := by
    intro p q
    have h := congrFun (congrFun (complete (Matrix.single p r (1 : ℂ))) q) s
    have htr : (Matrix.single p r (1 : ℂ)).trace = if p = r then 1 else 0 := by
      by_cases hpr : p = r
      · subst hpr; simp
      · simp [hpr]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
      Matrix.one_apply, htr, Matrix.single_apply] at h
    have ht : ∀ i, ((bs N i).mat * Matrix.single p r (1 : ℂ)).trace = (bs N i).mat r p := by
      intro i
      rw [Matrix.trace_mul_comm, Matrix.trace_single_mul, one_smul]
    simp only [ht] at h
    rw [h]
    by_cases hpq : p = q <;> by_cases hrs : r = s <;> by_cases hpr : p = r <;>
      by_cases hqs : q = s <;> simp_all
  simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.trace]
  have e : ∀ i, ∑ q, ∑ p, (bs N i).mat r p * M p q * (bs N i).mat q s =
      ∑ q, ∑ p, M p q * ((bs N i).mat r p * (bs N i).mat q s) := fun i =>
    Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
  simp_rw [e]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := LieIdx N), ← Finset.mul_sum, key]
  simp only [mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
  simp only [ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases hrs : r = s
  · subst hrs; simp; rw [← Finset.sum_mul]; ring
  · simp [hrs]

theorem sum_sq_basis : ∑ i, (bs N i).mat * (bs N i).mat = ((1 : ℂ) - (N : ℂ) ^ 2) • (1 : YMFlow.Lib.SUChart.Mat N) := by
  have h := sum_conj (N := N) 1
  simp only [Matrix.mul_one, Matrix.trace_one, Fintype.card_fin] at h
  rw [h, sub_smul, one_smul, sq]

end YMFlow.Lib.Haar
