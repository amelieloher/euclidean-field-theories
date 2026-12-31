module

public import Phi44.Proofs.P1.DynExist.Extension
public import Phi44.Proofs.P1.DynExist.Source
public import Phi44.Proofs.P1.DynExist.TimeIntegral
public import Phi44.Proofs.P1.DynExist.Series
public import Phi44.Proofs.P1.DynExist.TorusInvariance
import Mathlib.Probability.HasLaw

/-!
# The `L²` estimate for two tori (proof of Lemma 13.1, line 4469)

For two tori `M ≤ M'` driven by the same noise, the pathwise bound `Rpath` of (e.iterate) dominates `sup_{t ≤ T} |φ_M − φ_{M'}|`
at the sites of the smaller box, and its second moment is bounded by the second moments of the initial difference, of the
difference of masses, and of the sites near the boundary of the box.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.DynExist

variable {Ω : Type*} [MeasurableSpace Ω] {L : ℕ → ℕ} [∀ M, NeZero (L M)]

/-- The pathwise bound of (e.iterate) for the tori `M` and `M'` at the horizon `T` and the site `x` (line 4459). -/
noncomputable def Rpath (φT : (M : ℕ) → ℝ → Ω → TorusField (L M)) (lam : ℕ → ℝ) (M M' : ℕ) (x : Site) (T : ℝ)
    (ω : Ω) : ℝ :=
  Real.exp (|lam M| * T) * ∑ y ∈ torusBox (L M), expTail T (siteDistOne x y) *
    (|ext (L M) (φT M) 0 ω y - ext (L M') (φT M') 0 ω y| + ∫ t' in (0 : ℝ)..T,
      comparisonSource (torusBox (L M)) (lam M) (lam M') (ext (L M) (φT M) · ω) (ext (L M') (φT M') · ω) t' y)

theorem comparisonSource_nonneg (S : Finset Site) (lam lam' : ℝ) (φ φ' : ℝ → Field) (t : ℝ) (y : Site) :
    0 ≤ comparisonSource S lam lam' φ φ' t y := by
  rw [comparisonSource_eq]
  refine add_nonneg (by positivity) (Finset.sum_nonneg fun p _ => ?_)
  split_ifs <;> positivity

theorem continuous_comparisonSource (S : Finset Site) (lam lam' : ℝ) {φ φ' : ℝ → Field}
    (hφ : ∀ x, Continuous fun t => φ t x) (hφ' : ∀ x, Continuous fun t => φ' t x) (y : Site) :
    Continuous fun t => comparisonSource S lam lam' φ φ' t y := by
  simp_rw [comparisonSource_eq]
  refine (continuous_const.mul (hφ' y).abs).add (continuous_finsetSum _ fun p _ => ?_)
  by_cases h : nbr y p ∈ S
  · simp only [h, ite_true]; exact continuous_const
  · simp only [h, ite_false]; exact (hφ _).abs.add (hφ' _).abs

theorem expTail_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (n : ℕ) : expTail s n ≤ expTail t n := by
  have ht : 0 ≤ t := hs.trans hst
  unfold expTail
  refine Summable.tsum_le_tsum (fun k => ?_) (summable_expTail_terms hs n) (summable_expTail_terms ht n)
  split_ifs
  · gcongr
  · exact le_rfl

/-- On the box of the smaller torus, `sup_{t ≤ T}` of the difference is bounded by `Rpath T`. -/
theorem sup_le_Rpath (hwalk : WalkBounds.Stmt) {lam : ℕ → ℝ} {g : ℝ} (hg : 0 ≤ g) {P : Measure Ω}
    {ξ : (ℝ × Site → ℝ) → Ω → ℝ} {φT : (M : ℕ) → ℝ → Ω → TorusField (L M)}
    (hsol : ∀ M, IsTorusLangevinSolution (L M) (lam M) g (torusGibbs (L M) (lam M) g) (restrictNoise (L M) ξ)
      (φT M) P) {M M' : ℕ} (hMM : L M ≤ L M') {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ ω ∂P, ∀ x ∈ torusBox (L M), ∀ t ∈ Set.Icc 0 T,
      |ext (L M) (φT M) t ω x - ext (L M') (φT M') t ω x| ≤ Rpath φT lam M M' x T ω := by
  filter_upwards [walk_pair hwalk hMM hg (hsol M) (hsol M'), (hsol M).continuous, (hsol M').continuous]
    with ω hω hc hc' x hx t ht
  refine (hω t ht.1 x hx).trans ?_
  unfold Rpath
  have hq : ∀ y, Continuous fun s => comparisonSource (torusBox (L M)) (lam M) (lam M')
      (ext (L M) (φT M) · ω) (ext (L M') (φT M') · ω) s y := fun y =>
    continuous_comparisonSource _ _ _ (continuous_ext _ hc) (continuous_ext _ hc') y
  have hexp : Real.exp (|lam M| * t) ≤ Real.exp (|lam M| * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _))
  refine mul_le_mul hexp (Finset.sum_le_sum fun y _ => ?_) (Finset.sum_nonneg fun y _ => ?_)
    (Real.exp_pos _).le
  · refine mul_le_mul (expTail_mono ht.1 ht.2 _) (add_le_add le_rfl ?_) ?_ (expTail_nonneg hT _)
    · exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Filter.Eventually.of_forall fun s => comparisonSource_nonneg _ _ _ _ _ _ _)
        ((hq y).intervalIntegrable _ _)
    · exact add_nonneg (abs_nonneg _) (intervalIntegral.integral_nonneg ht.1 fun s _ =>
        comparisonSource_nonneg _ _ _ _ _ _ _)
  · exact mul_nonneg (show 0 ≤ expTail t _ from expTail_nonneg ht.1 _) (add_nonneg (abs_nonneg _)
      (intervalIntegral.integral_nonneg ht.1 fun s _ => comparisonSource_nonneg _ _ _ _ _ _ _))

end Phi44.Proofs.DynExist
