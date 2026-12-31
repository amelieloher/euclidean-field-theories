module

public import Phi44.Defs.S1314.Corrector
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
# The closed graph of the weak derivatives and coordinate weights

Compactly supported distribution tests give continuous functionals on Gibbs
`L²`. A bounded multiplier equation enforces each coordinate weight.
-/

noncomputable section

open MeasureTheory Filter InnerProductSpace
open scoped ENNReal ContDiff Topology ComplexConjugate

namespace Phi44.Proofs.HRes

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

public abbrev Scalar (μ : Measure (ι → ℝ)) := Lp ℂ 2 μ

public abbrev Index (ι : Type*) := ι ⊕ ((ι × ι) ⊕ ι)

public abbrev Ambient (μ : Measure (ι → ℝ)) := PiLp 2 fun _ : Index ι => Scalar μ

public abbrev valIndex (y : ι) : Index ι := .inl y
public abbrev gradIndex (y x : ι) : Index ι := .inr (.inl (y, x))
public abbrev weightIndex (y : ι) : Index ι := .inr (.inr y)

omit [Fintype ι] [DecidableEq ι] in
public theorem hres_pair_integrable {μ : Measure (ι → ℝ)} {a b : (ι → ℝ) → ℂ}
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    Integrable (fun z => conj (a z) * b z) μ := by
  refine (L2.integrable_inner (𝕜 := ℂ) (ha.toLp a) (hb.toLp b)).congr ?_
  filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with z hza hzb
  rw [hza, hzb]
  exact mul_comm _ _

omit [Fintype ι] [DecidableEq ι] in
public theorem hres_inner_toLp {μ : Measure (ι → ℝ)} {a b : (ι → ℝ) → ℂ}
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    inner ℂ (ha.toLp a) (hb.toLp b) = l2Inner μ a b := by
  rw [L2.inner_def, l2Inner]
  apply integral_congr_ae
  filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with z hza hzb
  rw [hza, hzb]
  exact mul_comm _ _

public abbrev gibbs (V : (ι → ℝ) → ℝ) := (volume : Measure (ι → ℝ)).tilted (-V)

variable {V : (ι → ℝ) → ℝ}

private def testFun (V ψ : (ι → ℝ) → ℝ) (z : ι → ℝ) : ℂ :=
  ((∫ w, Real.exp (-V w)) * Real.exp (V z) * ψ z : ℝ)

omit [DecidableEq ι] in
private theorem test_memLp (hZ : Integrable (fun z => Real.exp (-V z))) (hV : Continuous V) {ψ : (ι → ℝ) → ℝ}
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    MemLp (testFun V ψ) 2 (gibbs V) := by
  have hcont : Continuous (testFun V ψ) := by
    unfold testFun
    fun_prop
  have hs : HasCompactSupport (testFun V ψ) := by
    apply HasCompactSupport.of_support_subset_isCompact hc
    intro z hz
    by_contra hn
    have hzψ := image_eq_zero_of_notMem_tsupport hn
    exact hz (by simp [testFun, hzψ])
  have : IsProbabilityMeasure (gibbs V) := isProbabilityMeasure_tilted (f := -V) hZ
  exact hcont.memLp_of_hasCompactSupport hs

omit [DecidableEq ι] in
private theorem test_factor (hZ : Integrable (fun z => Real.exp (-V z)))
    (ψ : (ι → ℝ) → ℝ) (z : ι → ℝ) (a : ℂ) :
    ((Real.exp (-V z) / ∫ w, Real.exp (-V w)) : ℝ) • (conj (testFun V ψ z) * a) =
      a * (ψ z : ℂ) := by
  have hz : (∫ w, Real.exp (-V w)) ≠ 0 := (integral_exp_pos hZ).ne'
  let Z : ℝ := ∫ w, Real.exp (-V w)
  change (Real.exp (-V z) / Z) • (conj ((Z * Real.exp (V z) * ψ z : ℝ) : ℂ) * a) = _
  rw [Complex.real_smul, Complex.conj_ofReal, Real.exp_neg]
  simp only [Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_mul]
  have hZc : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  have hec : (Real.exp (V z) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  field_simp

omit [DecidableEq ι] in
private theorem test_integrable (hZ : Integrable (fun z => Real.exp (-V z))) (hV : Continuous V)
    {ψ : (ι → ℝ) → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    {a : (ι → ℝ) → ℂ} (ha : MemLp a 2 (gibbs V)) :
    Integrable (fun z => a z * (ψ z : ℂ)) volume := by
  have h := hres_pair_integrable (test_memLp hZ hV hψ hc) ha
  have h' := (integrable_tilted_iff (f := -V) hZ _).mp h
  refine (h'.smul (∫ w, Real.exp (-V w))⁻¹).congr ?_
  filter_upwards [] with z
  rw [Pi.smul_apply, smul_smul, ← div_eq_inv_mul]
  exact test_factor hZ ψ z (a z)

private def testCLM (hZ : Integrable (fun z => Real.exp (-V z))) (hV : Continuous V) {ψ : (ι → ℝ) → ℝ}
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Scalar (gibbs V) →L[ℂ] ℂ :=
  innerSL ℂ ((test_memLp hZ hV hψ hc).toLp (testFun V ψ))

omit [DecidableEq ι] in
private theorem testCLM_apply (hZ : Integrable (fun z => Real.exp (-V z))) (hV : Continuous V)
    {ψ : (ι → ℝ) → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (a : Scalar (gibbs V)) :
    testCLM hZ hV hψ hc a = ∫ z, a z * (ψ z : ℂ) := by
  rw [testCLM, innerSL_apply_apply]
  have ha : (Lp.memLp a).toLp (fun z => a z) = a :=
    Lp.ext (Lp.memLp a).coeFn_toLp
  conv_lhs => rw [← ha, hres_inner_toLp, l2Inner]
  change (∫ z, _ ∂(volume.tilted (-V))) = _
  rw [integral_tilted]
  exact integral_congr_ae (Eventually.of_forall fun z => test_factor hZ ψ z (a z))

omit [DecidableEq ι] in
private theorem multiplierMem {μ : Measure (ι → ℝ)} (b : (ι → ℝ) → ℂ)
    (hb : Continuous b) (hbound : ∀ z, ‖b z‖ ≤ 1) (a : Scalar μ) :
    MemLp (fun z => b z * a z) 2 μ :=
  (Lp.memLp a).of_le (hb.aestronglyMeasurable.mul (Lp.aestronglyMeasurable a))
    (Eventually.of_forall fun z => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hbound z))

omit [DecidableEq ι] in
private def multiplier {μ : Measure (ι → ℝ)} (b : (ι → ℝ) → ℂ)
    (hb : Continuous b) (hbound : ∀ z, ‖b z‖ ≤ 1) : Scalar μ →L[ℂ] Scalar μ :=
  LinearMap.mkContinuous
    { toFun := fun a => (multiplierMem b hb hbound a).toLp _
      map_add' := fun a c => by
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_add a c] with z hz
        simp only [hz, Pi.add_apply, mul_add]
      map_smul' := fun r a => by
        change _ = r • _
        rw [← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_smul r a] with z hz
        simp only [hz, Pi.smul_apply, smul_eq_mul]
        ring }
    1 fun a => by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [(multiplierMem b hb hbound a).coeFn_toLp] with z hz
      change ‖(multiplierMem b hb hbound a).toLp _ z‖ ≤ _
      rw [hz, norm_mul]
      exact mul_le_mul_of_nonneg_right (hbound z) (norm_nonneg _)

omit [DecidableEq ι] in
private theorem multiplier_apply_ae {μ : Measure (ι → ℝ)} (b : (ι → ℝ) → ℂ)
    (hb : Continuous b) (hbound : ∀ z, ‖b z‖ ≤ 1) (a : Scalar μ) :
    (fun z => multiplier b hb hbound a z) =ᵐ[μ] fun z => b z * a z :=
  (multiplierMem b hb hbound a).coeFn_toLp

private def denom (y : ι) (z : ι → ℝ) : ℝ := 1 + |z y|

omit [Fintype ι] [DecidableEq ι] in
private theorem denom_pos (y : ι) (z : ι → ℝ) : 0 < denom y z := by
  unfold denom
  positivity

private def invWeight {μ : Measure (ι → ℝ)} (y : ι) : Scalar μ →L[ℂ] Scalar μ :=
  multiplier (fun z => ((denom y z)⁻¹ : ℝ)) (by
    apply Complex.continuous_ofReal.comp
    exact (by unfold denom; fun_prop : Continuous (denom y)).inv₀ (fun z => (denom_pos y z).ne'))
    (fun z => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (denom_pos y z)), inv_le_one₀ (denom_pos y z)]
      exact le_add_of_nonneg_right (abs_nonneg _))

private def boundedWeight {μ : Measure (ι → ℝ)} (y : ι) : Scalar μ →L[ℂ] Scalar μ :=
  multiplier (fun z => (z y / denom y z : ℝ)) (by
    apply Complex.continuous_ofReal.comp
    exact (continuous_apply y).div (by unfold denom; fun_prop) (fun z => (denom_pos y z).ne'))
    (fun z => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (denom_pos y z), div_le_one (denom_pos y z)]
      exact le_add_of_nonneg_left zero_le_one)

private def weightEquation {μ : Measure (ι → ℝ)} (y : ι) : Ambient μ →L[ℂ] Scalar μ :=
  (invWeight y).comp (PiLp.proj _ _ (weightIndex y)) -
    (boundedWeight y).comp (PiLp.proj _ _ (valIndex y))

omit [DecidableEq ι] in
private theorem weightEquation_iff {μ : Measure (ι → ℝ)} (y : ι) (a : Ambient μ) :
    weightEquation y a = 0 ↔
      (fun z => a (weightIndex y) z) =ᵐ[μ] fun z => (z y : ℂ) * a (valIndex y) z := by
  change invWeight y (a (weightIndex y)) - boundedWeight y (a (valIndex y)) = 0 ↔ _
  rw [sub_eq_zero]
  have hi : (fun z => invWeight y (a (weightIndex y)) z) =ᵐ[μ]
      fun z => ((denom y z)⁻¹ : ℝ) * (a (weightIndex y) z) :=
    multiplier_apply_ae _ _ _ _
  have hb : (fun z => boundedWeight y (a (valIndex y)) z) =ᵐ[μ]
      fun z => (z y / denom y z : ℝ) * (a (valIndex y) z) :=
    multiplier_apply_ae _ _ _ _
  refine ⟨fun h => ?_, fun h => Lp.ext ?_⟩
  · filter_upwards [hi, hb] with z hzi hzb
    rw [h, hzb, Complex.ofReal_inv, Complex.ofReal_div] at hzi
    have hd : (denom y z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (denom_pos y z).ne'
    field_simp at hzi
    linear_combination -hzi
  · filter_upwards [hi, hb, h] with z hzi hzb hz
    rw [hzi, hzb, hz, Complex.ofReal_inv, Complex.ofReal_div, div_eq_mul_inv]
    ring

private structure Test (ι : Type*) [Fintype ι] where
  fun' : (ι → ℝ) → ℝ
  smooth : ContDiff ℝ ∞ fun'
  compact : HasCompactSupport fun'

private theorem test_cont_partial (ψ : Test ι) (x : ι) :
    Continuous (fun z => partialAt ψ.fun' x z) :=
  ψ.smooth.continuous_fderiv (by simp) |>.clm_apply continuous_const

private theorem test_compact_partial (ψ : Test ι) (x : ι) :
    HasCompactSupport (fun z => partialAt ψ.fun' x z) :=
  HasCompactSupport.fderiv_apply ℝ ψ.compact (Pi.single x 1)

private def weakEquation (hZ : Integrable (fun z => Real.exp (-V z))) (hV : Continuous V)
    (y x : ι) (ψ : Test ι) : Ambient (gibbs V) →L[ℂ] ℂ :=
  (testCLM hZ hV (test_cont_partial ψ x) (test_compact_partial ψ x)).comp
      (PiLp.proj _ _ (valIndex y)) +
    (testCLM hZ hV ψ.smooth.continuous ψ.compact).comp (PiLp.proj _ _ (gradIndex y x))

private theorem weakEquation_iff (hZ : Integrable (fun z => Real.exp (-V z)))
    (hV : Continuous V) (y x : ι) (ψ : Test ι) (a : Ambient (gibbs V)) :
    weakEquation hZ hV y x ψ a = 0 ↔
      (∫ z, a (valIndex y) z * ((partialAt ψ.fun' x z : ℝ) : ℂ)) =
        -(∫ z, a (gradIndex y x) z * (ψ.fun' z : ℂ)) := by
  simp only [weakEquation, add_apply, ContinuousLinearMap.comp_apply,
    PiLp.proj_apply, testCLM_apply, add_eq_zero_iff_eq_neg]

/-- The graph in the Hilbert space of values, gradients and coordinate weights. -/
public def graph (V : (ι → ℝ) → ℝ) (hV : Continuous V)
    (hZ : Integrable (fun z => Real.exp (-V z))) : Submodule ℂ (Ambient (gibbs V)) :=
  (⨅ y, (weightEquation y).ker) ⊓ (⨅ y, ⨅ x, ⨅ ψ, (weakEquation hZ hV y x ψ).ker)

/-- The graph is closed in the product of the three square-integrable spaces. -/
public theorem hres_graph_closed (hV : Continuous V)
    (hZ : Integrable (fun z => Real.exp (-V z))) :
    IsClosed (graph V hV hZ : Set (Ambient (gibbs V))) := by
  simp only [graph, Submodule.coe_inf, Submodule.coe_iInf]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun y => isClosed_eq (weightEquation y).continuous continuous_const
  · exact isClosed_iInter fun y => isClosed_iInter fun x => isClosed_iInter fun ψ =>
      isClosed_eq (weakEquation hZ hV y x ψ).continuous continuous_const

/-- Membership is equivalent to the distributional equations and coordinate multiplication. -/
public theorem hres_mem_graph (hV : Continuous V) (hZ : Integrable (fun z => Real.exp (-V z)))
    (a : Ambient (gibbs V)) :
    a ∈ graph V hV hZ ↔
      ∀ y, IsWeakGrad (gibbs V) (fun z => a (valIndex y) z) (fun z x => a (gradIndex y x) z) ∧
        (fun z => a (weightIndex y) z) =ᵐ[gibbs V] fun z => (z y : ℂ) * a (valIndex y) z := by
  simp only [graph, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    weightEquation_iff, weakEquation_iff]
  constructor
  · intro ⟨hw, hg⟩ y
    refine ⟨⟨Lp.memLp _, fun x => Lp.memLp (a (gradIndex y x)), ?_⟩, hw y⟩
    intro ψ hs hc x
    let ψ' : Test ι := ⟨ψ, hs, hc⟩
    exact ⟨test_integrable hZ hV (test_cont_partial ψ' x) (test_compact_partial ψ' x) (Lp.memLp _),
      test_integrable hZ hV hs.continuous hc (Lp.memLp _), hg y x ψ'⟩
  · intro h
    exact ⟨fun y => (h y).2, fun y x ψ => ((h y).1.2.2 ψ.fun' ψ.smooth ψ.compact x).2.2⟩

/-- Distributional weak gradients respect almost-everywhere representatives. -/
public theorem hres_weakGrad_congr (hZ : Integrable (fun z => Real.exp (-V z)))
    {f f' : (ι → ℝ) → ℂ} {G G' : (ι → ℝ) → ι → ℂ}
    (hf : f =ᵐ[gibbs V] f') (hG : ∀ x, (fun z => G z x) =ᵐ[gibbs V] fun z => G' z x)
    (h : IsWeakGrad (gibbs V) f G) : IsWeakGrad (gibbs V) f' G' := by
  refine ⟨h.1.ae_eq hf, fun x => (h.2.1 x).ae_eq (hG x), ?_⟩
  intro ψ hs hc x
  have ha := (absolutelyContinuous_tilted (f := -V) hZ).ae_eq hf
  have hb := (absolutelyContinuous_tilted (f := -V) hZ).ae_eq (hG x)
  have he := h.2.2 ψ hs hc x
  have e₁ := ha.mul (EventuallyEq.rfl (f := fun z => ((partialAt ψ x z : ℝ) : ℂ)))
  have e₂ := hb.mul (EventuallyEq.rfl (f := fun z => (ψ z : ℂ)))
  exact ⟨he.1.congr e₁, he.2.1.congr e₂,
    (integral_congr_ae e₁).symm.trans (he.2.2.trans (congrArg Neg.neg (integral_congr_ae e₂)))⟩

end Phi44.Proofs.HRes
