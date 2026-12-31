module

public import Phi44.Defs.S12.WeakCalculus
public import Phi44.Defs.S7b.HelfferSjostrand
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! The weighted Sobolev graph, realized as a closed subspace of a finite sum of
copies of complex `L²`. The value coordinate can be scaled by the square root
of the positive resolvent parameter. -/

public section

open MeasureTheory
open scoped ENNReal ContDiff ComplexConjugate InnerProductSpace

namespace Phi44.Proofs.S12Exist

variable {X : Type*} [Fintype X] [DecidableEq X]

noncomputable abbrev ScalarL2 (μ : Measure (X → ℝ)) := Lp ℂ 2 μ

noncomputable abbrev GraphAmbient (μ : Measure (X → ℝ)) := PiLp 2 (fun _ : Option X => ScalarL2 μ)

omit [Fintype X] [DecidableEq X] in
theorem l2Inner_toLp {μ : Measure (X → ℝ)} {f g : (X → ℝ) → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    l2Inner μ f g = ⟪hf.toLp f, hg.toLp g⟫_ℂ := by
  rw [l2Inner, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply']

omit [Fintype X] [DecidableEq X] in
theorem integrableL2Inner {μ : Measure (X → ℝ)} {f g : (X → ℝ) → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun z => conj (f z) * g z) μ := by
  refine (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply']

private noncomputable def testWeight (H ψ : (X → ℝ) → ℝ) (z : X → ℝ) : ℂ :=
  ((∫ y, Real.exp (-H y)) * Real.exp (H z) * ψ z : ℝ)

omit [DecidableEq X] in
private theorem testWeight_memLp {H ψ : (X → ℝ) → ℝ} (hH : Continuous H)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    MemLp (testWeight H ψ) 2 (gibbsLaw H) := by
  have : IsFiniteMeasure (gibbsLaw H) := by unfold gibbsLaw; infer_instance
  apply Continuous.memLp_of_hasCompactSupport
  · exact Complex.continuous_ofReal.comp ((continuous_const.mul hH.rexp).mul hψ)
  · exact hc.mul_left.comp_left Complex.ofReal_zero

omit [DecidableEq X] in
private theorem testPairing {H ψ : (X → ℝ) → ℝ} (hd : HasGibbsDensity H)
    (ht : MemLp (testWeight H ψ) 2 (gibbsLaw H))
    {a : (X → ℝ) → ℂ} (ha : MemLp a 2 (gibbsLaw H)) :
    Integrable (fun z => a z * (ψ z : ℂ)) volume ∧
    (∫ z, a z * (ψ z : ℂ)) = ⟪ht.toLp _, ha.toLp a⟫_ℂ := by
  let Z := ∫ z, Real.exp (-H z)
  have he (z : X → ℝ) : Real.exp (-H z) • (conj (testWeight H ψ z) * a z) =
      Z • (a z * (ψ z : ℂ)) := by
    change Real.exp (-H z) • (conj ((Z * Real.exp (H z) * ψ z : ℝ) : ℂ) * a z) = _
    have hprod : Real.exp (-H z) * (Z * Real.exp (H z) * ψ z) = Z * ψ z := by
      calc
        _ = Z * (Real.exp (-H z) * Real.exp (H z)) * ψ z := by ring
        _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [Complex.conj_ofReal, Complex.real_smul, Complex.real_smul, ← mul_assoc,
      ← Complex.ofReal_mul, hprod, Complex.ofReal_mul]
    ring
  have hi := (integrable_tilted_iff hd.1 _).mp (integrableL2Inner ht ha)
  simp_rw [he] at hi
  refine ⟨(integrable_fun_smul_iff hd.2.ne' _).mp hi, ?_⟩
  rw [← l2Inner_toLp ht ha, l2Inner, gibbsLaw, integral_tilted]
  apply integral_congr_ae (ae_of_all _ fun z => ?_)
  rw [div_eq_inv_mul, ← smul_smul, he, smul_smul, inv_mul_cancel₀ hd.2.ne', one_smul]

/-- Passing to other representatives preserves the distributional identity. -/
theorem weakGrad_congr {H : (X → ℝ) → ℝ} (hd : HasGibbsDensity H)
    {f f' : (X → ℝ) → ℂ} {G G' : (X → ℝ) → X → ℂ}
    (h : IsWeakGrad (gibbsLaw H) f G) (hf : f =ᵐ[gibbsLaw H] f')
    (hG : ∀ i, (fun z => G z i) =ᵐ[gibbsLaw H] fun z => G' z i) :
    IsWeakGrad (gibbsLaw H) f' G' := by
  have hac : (volume : Measure (X → ℝ)) ≪ gibbsLaw H := absolutelyContinuous_tilted hd.1
  refine ⟨h.1.ae_eq hf, fun i => (h.2.1 i).ae_eq (hG i), fun ψ hs hc i => ?_⟩
  obtain ⟨h₁, h₂, he⟩ := h.2.2 ψ hs hc i
  have hv : f =ᵐ[volume] f' := hac.ae_le hf
  have hw : (fun z => G z i) =ᵐ[volume] fun z => G' z i := hac.ae_le (hG i)
  have e₁ : (fun z => f z * ((partialAt ψ i z : ℝ) : ℂ)) =ᵐ[volume]
      fun z => f' z * ((partialAt ψ i z : ℝ) : ℂ) := hv.mono fun z ez => congrArg (· * _) ez
  have e₂ : (fun z => G z i * (ψ z : ℂ)) =ᵐ[volume]
      fun z => G' z i * (ψ z : ℂ) := hw.mono fun z ez => congrArg (· * _) ez
  exact ⟨h₁.congr e₁, h₂.congr e₂, by rw [← integral_congr_ae e₁, ← integral_congr_ae e₂, he]⟩

private noncomputable def coordinate (μ : Measure (X → ℝ)) (i : Option X) :
    GraphAmbient μ →L[ℂ] ScalarL2 μ where
  toLinearMap :=
    { toFun := fun u => u i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  cont := PiLp.continuous_apply 2 _ i

omit [Fintype X] [DecidableEq X] in
private theorem coordinate_apply (μ : Measure (X → ℝ)) (i : Option X) (u : GraphAmbient μ) :
    coordinate μ i u = u i := rfl

private theorem partialTest_memLp {H ψ : (X → ℝ) → ℝ} (hH : Continuous H)
    (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (i : X) :
    MemLp (testWeight H (partialAt ψ i)) 2 (gibbsLaw H) :=
  testWeight_memLp hH
    ((hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
    (hc.fderiv_apply (𝕜 := ℝ) (Pi.single i 1))

/-- The subspace with value coordinate `c • f` and gradient coordinates `G i`. -/
noncomputable def sobolevGraph {H : (X → ℝ) → ℝ} (hH : Continuous H) (c : ℂ) :
    Submodule ℂ (GraphAmbient (gibbsLaw H)) :=
  ⨅ (ψ : (X → ℝ) → ℝ) (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (i : X),
    let ht := partialTest_memLp hH hs hc i
    let hu := testWeight_memLp hH hs.continuous hc
    ((innerSL ℂ (ht.toLp _)).comp (c⁻¹ • coordinate (gibbsLaw H) none) +
      (innerSL ℂ (hu.toLp _)).comp (coordinate (gibbsLaw H) (some i))).ker

/-- Completeness follows because the graph is an intersection of kernels of
continuous linear functionals, one for each distributional test. -/
theorem sobolevGraph_isClosed {H : (X → ℝ) → ℝ} (hH : Continuous H) (c : ℂ) :
    IsClosed (sobolevGraph hH c : Set (GraphAmbient (gibbsLaw H))) := by
  simp only [sobolevGraph, Submodule.coe_iInf]
  exact isClosed_iInter fun ψ => isClosed_iInter fun hs => isClosed_iInter fun hc =>
    isClosed_iInter fun i => ContinuousLinearMap.isClosed_ker _

theorem mem_sobolevGraph_iff {H : (X → ℝ) → ℝ} (hH : Continuous H)
    (hd : HasGibbsDensity H) (c : ℂ) (u : GraphAmbient (gibbsLaw H)) :
    u ∈ sobolevGraph hH c ↔
      IsWeakGrad (gibbsLaw H) (⇑(c⁻¹ • u none)) (fun z i => u (some i) z) := by
  simp only [sobolevGraph, Submodule.mem_iInf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    innerSL_apply_apply, coordinate_apply]
  have hf := Lp.memLp (c⁻¹ • u none)
  have hG (i : X) := Lp.memLp (u (some i))
  refine ⟨fun h => ⟨hf, hG, fun ψ hs hc i => ?_⟩, fun h ψ hs hc i => ?_⟩
  all_goals
    have e₁ := testPairing hd (partialTest_memLp hH hs hc i) hf
    have e₂ := testPairing hd (testWeight_memLp hH hs.continuous hc) (hG i)
    rw [Lp.toLp_coeFn] at e₁
    rw [Lp.toLp_coeFn] at e₂
  · refine ⟨e₁.1, e₂.1, ?_⟩
    rw [e₁.2, e₂.2]
    exact eq_neg_of_add_eq_zero_left (h ψ hs hc i)
  · rw [← e₁.2, ← e₂.2, (h.2.2 ψ hs hc i).2.2, neg_add_cancel]

/-- The weighted graph coordinates associated with a function and its gradient. -/
@[expose] noncomputable def graphVector {μ : Measure (X → ℝ)} (c : ℂ)
    {f : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ}
    (hf : MemLp f 2 μ) (hG : ∀ i, MemLp (fun z => G z i) 2 μ) : GraphAmbient μ :=
  WithLp.toLp 2 fun i => match i with
    | none => c • hf.toLp f
    | some j => (hG j).toLp (fun z => G z j)

omit [Fintype X] [DecidableEq X] in
@[simp] theorem graphVector_none {μ : Measure (X → ℝ)} (c : ℂ)
    {f : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ}
    (hf : MemLp f 2 μ) (hG : ∀ i, MemLp (fun z => G z i) 2 μ) :
    graphVector c hf hG none = c • hf.toLp f := rfl

omit [Fintype X] [DecidableEq X] in
@[simp] theorem graphVector_some {μ : Measure (X → ℝ)} (c : ℂ)
    {f : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ}
    (hf : MemLp f 2 μ) (hG : ∀ i, MemLp (fun z => G z i) 2 μ) (i : X) :
    graphVector c hf hG (some i) = (hG i).toLp (fun z => G z i) := rfl

theorem graphVector_mem {H : (X → ℝ) → ℝ} (hH : Continuous H) (hd : HasGibbsDensity H)
    {c : ℂ} (hc : c ≠ 0) {f : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ}
    (h : IsWeakGrad (gibbsLaw H) f G) :
    graphVector c h.1 h.2.1 ∈ sobolevGraph hH c := by
  rw [mem_sobolevGraph_iff hH hd]
  refine weakGrad_congr hd h ?_ fun i => ?_
  · simpa only [graphVector_none, smul_smul, inv_mul_cancel₀ hc, one_smul]
      using h.1.coeFn_toLp.symm
  · simpa only [graphVector_some] using (h.2.1 i).coeFn_toLp.symm

omit [DecidableEq X] in
theorem l2InnerField_toLp {μ : Measure (X → ℝ)} {G K : (X → ℝ) → X → ℂ}
    (hG : ∀ i, MemLp (fun z => G z i) 2 μ) (hK : ∀ i, MemLp (fun z => K z i) 2 μ) :
    l2InnerField μ G K =
      ∑ i, ⟪(hG i).toLp (fun z => G z i), (hK i).toLp (fun z => K z i)⟫_ℂ := by
  unfold l2InnerField
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => l2Inner_toLp (hG i) (hK i)
  · exact fun i _ => integrableL2Inner (hG i) (hK i)

omit [DecidableEq X] in
theorem graphVector_inner {μ : Measure (X → ℝ)} (c : ℝ)
    {f z : (X → ℝ) → ℂ} {G K : (X → ℝ) → X → ℂ}
    (hf : MemLp f 2 μ) (hz : MemLp z 2 μ)
    (hG : ∀ i, MemLp (fun x => G x i) 2 μ) (hK : ∀ i, MemLp (fun x => K x i) 2 μ) :
    ⟪graphVector (c : ℂ) hf hG, graphVector (c : ℂ) hz hK⟫_ℂ =
      l2InnerField μ G K + ((c ^ 2 : ℝ) : ℂ) * l2Inner μ f z := by
  rw [PiLp.inner_apply, Fintype.sum_option, l2InnerField_toLp hG hK, l2Inner_toLp hf hz]
  simp only [graphVector_none, graphVector_some, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, Complex.ofReal_pow]
  ring

end Phi44.Proofs.S12Exist
