module

public import SigmaModel.Proofs.Pin.Identity.WeakHistory
public import SigmaModel.Proofs.Tools.History.Forward
public import SigmaModel.Proofs.Cost.Copied.Fields
public import SigmaModel.Proofs.Cost.LiftTwo.Action

/-! Conditional averaging of the microscopic weak identity, L4694–L4697. -/

public section

open MeasureTheory
open scoped Matrix ENNReal

namespace SigmaModel.PinIdentity

open FormCalc

variable {n L J : ℕ} [NeZero L] {X : TorusChain}

private theorem mul_memLp_continuous {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : Continuous f) (hg : MemLp g 2 μ) : MemLp (fun q => f q * g q) 2 μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  apply (hg.const_mul (max C 0)).mono (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  filter_upwards [] with q
  change ‖f q * g q‖ ≤ _
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (le_max_right C 0)]
  exact mul_le_mul_of_nonneg_right ((hC q trivial).trans (le_max_left C 0)) (norm_nonneg _)

private theorem coeff_memLp (R : PinRun n L) (i : ℕ)
    (A : X.LocHistory J n → LiftLabel (X.Grp i) n → ℝ)
    (hP : ∀ a b, Continuous (fun q : X.LocHistory J n => X.pinProduct R.lift 0 i q a b))
    (hA : ∀ a, MemLp (fun q => A q a) 2 (R.law X J)) (a : LiftLabel (X.Grp 0) n) :
    MemLp (fun q => (X.pinProduct R.lift 0 i q *ᵥ A q) a) 2 (R.law X J) := by
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  unfold Matrix.mulVec dotProduct
  exact memLp_finsetSum _ (fun b _ => mul_memLp_continuous (hP a b) (hA b))

/-- A lifted one-vector with square-integrable coefficients has square-integrable
microscopic components. -/
theorem rawOne_memLp (R : PinRun n L) (i : ℕ)
    (A : X.LocHistory J n → LiftLabel (X.Grp i) n → ℝ)
    (hP : ∀ a b, Continuous (fun q : X.LocHistory J n => X.pinProduct R.lift 0 i q a b))
    (hA : ∀ a, MemLp (fun q => A q a) 2 (R.law X J)) (I : Idx (X.Grp 0) n 1) :
    MemLp (fun q => pinOne (X.pinProduct R.lift 0 i q *ᵥ A q) (q 0) I) 2 (R.law X J) := by
  classical
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let F (a : LiftLabel (X.Grp 0) n) (q : X.LocHistory J n) :=
    (X.pinProduct R.lift 0 i q *ᵥ A q) a
  let q0 (q : X.LocHistory J n) : Config (X.Grp 0) n := q 0
  have hc (a : LiftLabel (X.Grp 0) n) :
      Continuous (fun q => CostLiftTwo.rotEval (q0 q) (I 0) a) :=
    (CostLiftTwo.rotEval_continuous a (I 0)).comp (continuous_apply 0)
  have he : (fun q => pinOne (X.pinProduct R.lift 0 i q *ᵥ A q) (q 0) I) =
      fun q => ∑ a, CostLiftTwo.rotEval (q0 q) (I 0) a * F a q := by
    funext q
    exact CostLiftTwo.generator_eval (q0 q) _ _
  rw [he]
  exact memLp_finsetSum _ fun a _ => mul_memLp_continuous (hc a)
    (coeff_memLp R i A hP hA a)

/-- The microscopic wedge has square-integrable components when the coefficients do. -/
theorem rawTwo_memLp (R : PinRun n L) (i : ℕ)
    (C : X.LocHistory J n → Matrix (LiftLabel (X.Grp i) n) (LiftLabel (X.Grp i) n) ℝ)
    (hP : ∀ a b, Continuous (fun q : X.LocHistory J n => X.pinProduct R.lift 0 i q a b))
    (hC : ∀ a b, MemLp (fun q => C q a b) 2 (R.law X J)) (I : Idx (X.Grp 0) n 2) :
    MemLp (fun q => pinTwo (liftTensor (X.pinProduct R.lift 0 i q) (C q)) (q 0) I)
      2 (R.law X J) := by
  classical
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let P (q : X.LocHistory J n) := X.pinProduct R.lift 0 i q
  have h (a b : LiftLabel (X.Grp 0) n) :
      MemLp (fun q => liftTensor (P q) (C q) a b) 2 (R.law X J) := by
    simp only [CostLiftTwo.tensor_entry]
    exact memLp_finsetSum _ fun c _ => memLp_finsetSum _ fun d _ =>
      mul_memLp_continuous ((hP a c).mul (hP b d)) (hC c d)
  simpa only [ENNReal.ofReal_ofNat] using CostLiftTwo.pinTwo_memLp (R.law X J) 2 (G := X.Grp 0)
    (fun q => q 0) (measurable_pi_apply 0) (fun q => liftTensor (P q) (C q))
    (by norm_num at *; exact h) I

section Averaging

variable (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (K : ℕ → ℝ) (hn : 2 ≤ n)
variable (hr : ∀ i < J, (g i).IsRegular K ∧ 0 < b i)

local notation "μ" => X.locHistoryLaw (n := n) g b β J
local notation "ν" => X.locMarginal (n := n) g b β 0

include K hn hr in
/-- Averaging a product with a microscopic test commutes with integration. -/
theorem hat_mul_integral (f : X.LocHistory J n → ℝ) (hf : Integrable f μ)
    (a : Config (X.Grp 0) n → ℝ) (ha : Continuous a) :
    Integrable (fun q => X.liftHat g b f q * a q) ν ∧
      (∫ q, X.liftHat g b f q * a q ∂ν) = ∫ r, f r * a (r 0) ∂μ := by
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn ha.continuousOn
  have hfa : Integrable (fun r => f r * a (r 0)) μ :=
    hf.mul_bdd (ha.measurable.comp (measurable_pi_apply 0)).aestronglyMeasurable
      (.of_forall fun r => hC _ trivial)
  obtain ⟨_, hi, he⟩ := Tools.liftHat_integrable X g b K hn β hr _ hfa
  have h (q : Config (X.Grp 0) n) :
      X.liftHat g b (fun r => f r * a (r 0)) q = X.liftHat g b f q * a q := by
    unfold TorusChain.liftHat
    exact integral_mul_const (a q) _
  refine ⟨hi.congr (Filter.Eventually.of_forall h), ?_⟩
  have he' := he Set.univ MeasurableSet.univ
  change (∫ q in Set.univ, X.liftHat g b (fun r => f r * a (r 0)) q ∂ν) =
    ∫ q in Set.univ, f q * a (q 0) ∂μ at he'
  simp only [Measure.restrict_univ] at he'
  exact (integral_congr_ae (Filter.Eventually.of_forall h)).symm.trans he'

include K hn hr in
/-- The forward average of a finite sum agrees almost everywhere with the sum of
the forward averages, assuming integrability in the history law. -/
theorem hat_sum_ae {I : Type*} (s : Finset I) (F : I → X.LocHistory J n → ℝ)
    (hF : ∀ i ∈ s, Integrable (F i) μ) :
    (fun q => X.liftHat g b (fun r => ∑ i ∈ s, F i r) q) =ᵐ[ν]
      fun q => ∑ i ∈ s, X.liftHat g b (F i) q := by
  have he : ∀ᵐ q ∂ν, ∀ i ∈ s,
      Integrable (fun V => F i (Fin.cases q V)) (X.liftFutureLaw g b q) := by
    have h (i : s) := (Tools.liftHat_integrable X g b K hn β hr (F i) (hF i i.property)).1
    filter_upwards [ae_all_iff.mpr h] with q hq i hi
    exact hq ⟨i, hi⟩
  filter_upwards [he] with q hq
  exact integral_finsetSum _ hq

end Averaging

end SigmaModel.PinIdentity
