module

public import SigmaModel.Proofs.Del.DiskChange.DeepTools
public import SigmaModel.Statements.Del.Recovery
public import SigmaModel.Statements.Join.Lattice
public import SigmaModel.Statements.Hist.Law
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import SigmaModel.Proofs.Compact.LocalCentres.Decay

/-!
# Assembly of p.del.disk
The last pair for i < k: recovery at the microscopic level. P2:L4529-4532.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace SigmaModel.DelDiskChange

theorem omitted_support {R n : ℕ} [NeZero R] {t : Tests}
    (b : ℝ) (U : Spins R n → ℝ) (D : Finset (Site R R)) :
    ∀ᵐ q ∂omittedLaw t b U D, q ∈ chart t.τ ∧ Ecut t.rate q < 8*t.T := by
  have hopen : MeasurableSet (chart t.τ : Set (Spins R n)) :=
    (CompactLocalCentres.isOpen_chart _).measurableSet
  have hEm : Measurable (fun q : Spins R n => Ecut t.rate q) := by
    unfold Ecut
    refine Measurable.iSup fun x => ?_
    unfold weightedEnergy
    refine Finset.measurable_sum _ fun e _ => ?_
    refine measurable_const.mul (Measurable.pow_const ?_ _)
    unfold chord
    exact (Continuous.norm (by fun_prop)).measurable
  have hs : MeasurableSet {q : Spins R n | q ∈ chart t.τ ∧ Ecut t.rate q < 8*t.T} :=
    hopen.inter (measurableSet_lt hEm measurable_const)
  unfold omittedLaw
  rw [ae_iff]
  change ((productUnif (Site R R) n).withDensity _)
    {q : Spins R n | q ∈ chart t.τ ∧ Ecut t.rate q < 8*t.T}ᶜ = 0
  rw [withDensity_apply _ hs.compl]
  refine setLIntegral_eq_zero hs.compl fun q hq => ?_
  have h0 : omittedWeight t b U D q = 0 := by
    unfold omittedWeight
    exact ite_eq_right hq
  simp [h0]

/-- The history law as a kernel. -/
theorem history_kernel (hN : HistoryNormalisation.Stmt) {R : ℕ} [NeZero R] (hR : 3 ≤ R)
    {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype J] [LinearOrder J] (d : StepData X Y (Site R R) J 3) {C : ℝ} {P : ℕ}
    {c₀ cPath : ℝ} (hC : 1 ≤ C) (hc : 0 < c₀) (hcP : 0 < cPath)
    (hP : RuleProperties d C P c₀ cPath) (hS : RuleSmooth d C P) :
    ∃ K : Kernel (State X Y 3) d.Collection, IsSFiniteKernel K ∧ (∀ r, K r = d.π ∅ r) ∧
      Measurable (fun z : State X Y 3 × d.Collection => (Collection.undo z.2 z.1).1) ∧
      ∀ r ∈ d.chart, IsProbabilityMeasure (d.π ∅ r) := by
  obtain ⟨hfin,-,hw,hu,-,hpi⟩ := hN 3 le_rfl C P c₀ cPath hC hc hcP R hR X Y J d hP hS ∅
    MeasurableSet.empty
  have := hfin
  have hZm : Measurable (d.Z ∅) := by
    have h := hw.stronglyMeasurable.integral_prod_right' (ν := (d.weights ∅).reference)
    exact h.measurable
  let k : State X Y 3 → d.Collection → ℝ≥0∞ := fun r γ =>
    ENNReal.ofReal (d.weight ∅ r γ/d.Z ∅ r)
  have hk : Measurable (Function.uncurry k) :=
    (Measurable.div hw (hZm.comp measurable_fst)).ennreal_ofReal
  refine ⟨(Kernel.const _ (d.weights ∅).reference).withDensity k,
    Kernel.IsSFiniteKernel.withDensity _ fun _ _ => ENNReal.ofReal_ne_top,fun r => ?_,?_,
    fun r hr => (hpi r hr).2.2.1⟩
  · rw [Kernel.withDensity_apply _ hk,Kernel.const_apply]
    rfl
  · exact hu

theorem jensen_sq {Γ : Type*} [MeasurableSpace Γ] (μ : Measure Γ) [IsProbabilityMeasure μ]
    {F : Γ → ℂ} (hF : Measurable F) :
    ENNReal.ofReal (‖∫ γ, F γ ∂μ‖^2) ≤ ∫⁻ γ, ENNReal.ofReal (‖F γ‖^2) ∂μ := by
  have e : ∀ z : ℂ, ENNReal.ofReal (‖z‖^2) = ‖z‖ₑ^2 := fun z => by
    rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
  simp only [e]
  have h1 : ‖∫ γ, F γ ∂μ‖ₑ ≤ ∫⁻ γ, ‖F γ‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hF.enorm.aemeasurable (aemeasurable_const (b := (1:ℝ≥0∞)))
  simp only [Pi.mul_apply,mul_one,ENNReal.one_rpow,lintegral_one,measure_univ] at h2
  calc ‖∫ γ, F γ ∂μ‖ₑ^2 ≤ ((∫⁻ γ, ‖F γ‖ₑ^(2:ℝ) ∂μ)^(1/(2:ℝ)))^2 :=
        pow_le_pow_left' (h1.trans h2) 2
    _ = ∫⁻ γ, ‖F γ‖ₑ^2 ∂μ := by
        rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
        norm_num

theorem three_sq (a b c : ℂ) : ENNReal.ofReal (‖a+b+c‖^2) ≤
    3*(ENNReal.ofReal (‖a‖^2)+ENNReal.ofReal (‖b‖^2)+ENNReal.ofReal (‖c‖^2)) := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    show (3:ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := (norm_add_le (a+b) c).trans (add_le_add_left (norm_add_le a b) _)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖b‖-‖c‖),sq_nonneg (‖a‖-‖c‖)]

end SigmaModel.DelDiskChange
