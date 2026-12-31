module

public import Phi44.Proofs.S9.Extremal.Boundary
public import Phi44.Statements.S9.GibbsMoments
import Phi44.Proofs.Foundations.GPPS.Limit.Plus
import Phi44.Proofs.Foundations.GPPS.Limit.Kernel
public import Phi44.Proofs.Foundations.GPPS.Limit.Tempered
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The construction and stochastic order of the plus state, phi44.tex lines 2772–2781. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.Extremal

open GPPS GPPSLimit

private theorem expected_test_bound {μ : Measure Field} [IsProbabilityMeasure μ]
    {f : Field → ℝ} {C : ℝ} (hC : ∀ φ, |f φ| ≤ C) :
    |∫ φ, f φ ∂μ| ≤ C := by
  have hn : ∀ᵐ φ ∂μ, ‖f φ‖ ≤ C :=
    ae_of_all _ fun φ => by rw [Real.norm_eq_abs]; exact hC φ
  simpa only [Real.norm_eq_abs, integral_const, probReal_univ, one_smul, mul_one] using
    norm_integral_le_of_norm_le_const hn

public theorem upper_sandwich
    (hd : DataGibbsIsProbability.Stmt) (hfkg : FKGContinuous.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {μ : Measure Field} (hμ : IsGibbs g lam 0 μ)
    (V : Finset Site) (F : (V → ℝ) → ℝ) (hF : Continuous F) (hm : Monotone F)
    {C : ℝ} (hb : ∀ z, |F z| ≤ C) :
    ∀ r : ℕ, V ⊆ box r →
      (∫ φ, F (restrictTo V φ) ∂μ) ≤
        (∫ φ, F (restrictTo V φ) ∂specification g lam 0 (box r) (plusBoundary r)) +
          (2 * C) * μ.real (badBoundary r) := by
  intro r hVr
  let : IsProbabilityMeasure μ := hμ.1
  let f (φ : Field) := F (restrictTo V φ)
  have hf : Measurable f := hF.measurable.comp
    (Measurable.of_eval fun x => measurable_pi_apply x.val)
  have hfint : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable C <|
      ae_of_all _ fun φ => by rw [Real.norm_eq_abs]; exact hb (restrictTo V φ)
  let K := gibbsKernel g lam 0 (box r)
  have hp (η : Field) : IsProbabilityMeasure (specification g lam 0 (box r) η) :=
    by
      rw [← dataSpecification_uniform]
      exact ((hd g hg).1 (SiteData.uniform lam 0) _ _).1
  let : IsMarkovKernel K := ⟨hp⟩
  let L (η : Field) := ∫ φ, f φ ∂K η
  let a := L (plusBoundary r)
  let S := badBoundary r
  have hS : MeasurableSet S := measurable_badBoundary r
  have hL : Measurable L := hf.stronglyMeasurable.integral_kernel.measurable
  have hLbound (η : Field) : |L η| ≤ C := by
    let : IsProbabilityMeasure (K η) := hp η
    exact expected_test_bound (fun φ => hb (restrictTo V φ))
  have hLint : Integrable L μ :=
    Integrable.of_bound hL.aestronglyMeasurable C (ae_of_all _ fun η => by rw [Real.norm_eq_abs]; exact hLbound η)
  have hpt (η : Field) : L η ≤ a + (2 * C) * S.indicator (fun _ => (1 : ℝ)) η := by
    by_cases hη : η ∈ S
    · rw [Set.indicator_of_mem hη, mul_one]
      have h1 := (abs_le.mp (hLbound η)).2
      have h2 := (abs_le.mp (hLbound (plusBoundary r))).1
      change -C ≤ a at h2
      linarith only [h1, h2]
    · rw [Set.indicator_of_notMem hη, mul_zero, add_zero]
      refine boundary_order hfkg hg lam hVr η (plusBoundary r) ?_ F hF hm ⟨C, hb⟩
      intro x hx
      have hx' : x ∈ box (r + 1) := exterior_mem_box hx
      have hn : ¬ (r : ℝ) ^ (1 / 4 : ℝ) < |η x| := by
        intro hbad
        apply hη
        exact Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx', hbad⟩⟩
      exact (le_abs_self _).trans (not_lt.mp hn)
  have hi := ((integrable_const (μ := μ) (1 : ℝ)).indicator hS).const_mul (2 * C)
  change (∫ φ, f φ ∂μ) ≤ a + (2 * C) * μ.real S
  rw [dlr_integral hμ (box r) hp hfint]
  change (∫ η, L η ∂μ) ≤ a + (2 * C) * μ.real S
  calc
    _ ≤ ∫ η, a + (2 * C) * S.indicator (fun _ => (1 : ℝ)) η ∂μ :=
      integral_mono hLint ((integrable_const a).add hi) hpt
    _ = _ := by
      have hI : (∫ η, S.indicator (fun _ => (1 : ℝ)) η ∂μ) = μ.real S :=
        integral_indicator_one hS
      rw [integral_add (integrable_const a) hi, integral_const_mul, hI]
      simp only [integral_const, probReal_univ, one_smul]

private theorem subsequence_limit_is_largest
    (hd : DataGibbsIsProbability.Stmt) (hmom : GibbsMoments.Stmt) (hfkg : FKGContinuous.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) (s : ℕ → ℕ) (hs : StrictMono s)
    {ν : Measure Field} (hν : IsTemperedGibbs g lam 0 ν)
    (hc : ConvergesLocallyWithMoments
      (fun r => specification g lam 0 (box (s r)) (plusBoundary (s r))) ν) :
    IsLargestTemperedGibbs g lam ν := by
  refine ⟨hν, fun μ hμ V F hF hmono hb => ?_⟩
  obtain ⟨C, hC⟩ := hb
  have hp : PolyBounded F := ⟨C, 0, fun z => by simpa only [pow_zero, mul_one] using hC z⟩
  have hlim := (hc V F hF hp).2.2.add <|
    ((tempered_badBoundary_tendsto hmom hg hμ).comp hs.tendsto_atTop).const_mul (2 * C)
  simp only [mul_zero, add_zero] at hlim
  exact ge_of_tendsto hlim <| hs.tendsto_atTop.eventually
    (by
      filter_upwards [(Filter.eventually_all_finset V).mpr (fun x _ => eventually_mem_box x)] with r hr
      exact upper_sandwich hd hfkg hg lam hμ.1 V F hF hmono hC r hr)

/-- The limit of a subsequence of the constant-exterior boxes is the unique largest state. -/
public theorem exists_largest (hd : DataGibbsIsProbability.Stmt) (hm : GibbsMoments.Stmt)
    (hfkg : FKGContinuous.Stmt) {g : ℝ} (hg : 0 < g) (m : ℝ) :
    ∃! μ : Measure Field, IsLargestTemperedGibbs g m μ := by
  obtain ⟨s, μ, hs, hμ, hc⟩ := plus_subsequence_compact hm hg m id strictMono_id
  have hl := subsequence_limit_is_largest hd hm hfkg hg m s hs hμ hc
  refine ⟨μ, hl, fun ν hν => ?_⟩
  let : IsProbabilityMeasure μ := hl.1.1.1
  let : IsProbabilityMeasure ν := hν.1.1.1
  exact stochastic_order_antisymm (hl.2 ν hν.1) (hν.2 μ hl.1)

/-- Symmetric clipping of a real observable. -/
@[expose] public noncomputable def clip (R x : ℝ) : ℝ := max (-R) (min R x)

/-- Symmetric clipping preserves monotonicity. -/
public theorem clip_monotone (R : ℝ) : Monotone (clip R) :=
  fun _ _ h => max_le_max_left _ (min_le_min_left _ h)

/-- Symmetric clipping is continuous. -/
public theorem clip_continuous (R : ℝ) : Continuous (clip R) :=
  continuous_const.max (continuous_const.min continuous_id)

/-- The absolute value of a clipped observable is bounded by the clipping radius. -/
public theorem abs_clip_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clip R x| ≤ R := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith only [hR]) (min_le_left _ _)⟩

private theorem abs_clip_le_abs {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clip R x| ≤ |x| := by
  rw [abs_le]
  exact ⟨le_max_of_le_right (le_min (by linarith only [hR, abs_nonneg x])
    (neg_abs_le _)), max_le (by linarith only [hR, abs_nonneg x])
    ((min_le_right _ _).trans (le_abs_self _))⟩

/-- Bounded increasing tests also compare integrable increasing cylinder functions. -/
public theorem cylinder_order_integral {μ ν : Measure Field} (h : StochasticLE μ ν)
    (S : Finset Site) {F : (S → ℝ) → ℝ} (hF : Continuous F) (hm : Monotone F)
    (hμ : Integrable (fun φ => F (restrictTo S φ)) μ)
    (hν : Integrable (fun φ => F (restrictTo S φ)) ν) :
    (∫ φ, F (restrictTo S φ) ∂μ) ≤ ∫ φ, F (restrictTo S φ) ∂ν := by
  let f (φ : Field) := F (restrictTo S φ)
  have hc : Continuous f := hF.comp (continuous_pi fun x => continuous_apply x.val)
  have hlim (ρ : Measure Field) (hi : Integrable f ρ) :
      Tendsto (fun n : ℕ => ∫ φ, clip n (f φ) ∂ρ) atTop (𝓝 (∫ φ, f φ ∂ρ)) := by
    refine tendsto_integral_of_dominated_convergence (fun φ => |f φ|)
      (fun n => ((clip_continuous n).comp hc).aestronglyMeasurable) hi.abs
      (fun n => ae_of_all _ fun φ => ?_) (ae_of_all _ fun φ => ?_)
    · rw [Real.norm_eq_abs]
      exact abs_clip_le_abs (Nat.cast_nonneg _) _
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨k, hk⟩ := exists_nat_ge |f φ|
      filter_upwards [eventually_ge_atTop k] with n hn
      have hh := abs_le.mp (hk.trans (Nat.cast_le.mpr hn))
      simp only [clip, min_eq_right hh.2, max_eq_right hh.1]
  refine le_of_tendsto_of_tendsto (hlim μ hμ) (hlim ν hν) (Eventually.of_forall fun n => ?_)
  exact h S (fun z => clip n (F z)) ((clip_continuous n).comp hF) ((clip_monotone n).comp hm)
    ⟨n, fun z => abs_clip_le (Nat.cast_nonneg _) (F z)⟩

/-- Order compares one-site means when both first moments exist. -/
public theorem coordinate_order {μ ν : Measure Field} (h : StochasticLE μ ν)
    (x : Site) (hμ : Integrable (fun φ => φ x) μ) (hν : Integrable (fun φ => φ x) ν) :
    (∫ φ, φ x ∂μ) ≤ ∫ φ, φ x ∂ν := by
  let S : Finset Site := {x}
  let y : S := ⟨x, Finset.mem_singleton_self x⟩
  exact cylinder_order_integral h S (continuous_apply y) (fun _ _ h => h y) hμ hν

/-- Local convergence with moments gives convergence of each one-site mean. -/
public theorem coordinate_convergence {μ : ℕ → Measure Field} {ν : Measure Field}
    (h : ConvergesLocallyWithMoments μ ν) (x : Site) :
    Integrable (fun φ => φ x) ν ∧
      Tendsto (fun n => ∫ φ, φ x ∂μ n) atTop (𝓝 (∫ φ, φ x ∂ν)) := by
  let S : Finset Site := {x}
  let y : S := ⟨x, Finset.mem_singleton_self x⟩
  have hb : PolyBounded (fun z : S → ℝ => z y) := by
    refine ⟨1, 1, fun z => ?_⟩
    simp only [one_mul, pow_one]
    have h := Finset.single_le_sum (f := fun i : S => |z i|)
      (fun i _ => abs_nonneg (z i)) (Finset.mem_univ y)
    linarith only [h]
  have hc := h S _ (continuous_apply y) hb
  exact ⟨hc.1, hc.2.2⟩

end Phi44.Proofs.Extremal
