module

public import Phi44.Defs.S8a.Symbols
public import Phi44.Defs.S7b.HelfferSjostrand
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.MeasureTheory.Measure.OpenPos
import Phi44.Proofs.S9.Flow.WeightedField
import Phi44.Proofs.S9.Flow.ScoreLimit
import Phi44.Proofs.S9.Flow.FourierParts
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Score convergence for periodized finite-volume laws

The finite-coordinate Fourier identity on each torus gives the test
limits needed in the compactness argument, provided the periodized
laws converge weakly to a full-support weighted field law.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Phi44.Proofs

private def reduceSite (N : ℕ) (x : Site) : TorusSite N := fun i => (x i : ZMod N)

private theorem reduce_lift {N : ℕ} [NeZero N] (x : TorusSite N) :
    reduceSite N (torusLift x) = x :=
  funext fun _ => ZMod.coe_valMinAbs _

private theorem weighted_periodic_summable {N : ℕ} [NeZero N]
    {w : Site → ℝ} (hw : Summable (fun i => |w i|)) (z : TorusField N) :
    Summable (fun i => |w i * z (reduceSite N i)|) := by
  refine (hw.mul_right ‖z‖).of_nonneg_of_le (fun _ => abs_nonneg _) fun i => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).ge.trans
    (norm_le_pi_norm (f := z) (reduceSite N i))) (abs_nonneg _)

/-- Store a torus field as a weighted periodic field on the lattice. -/
@[expose] public def criticalFlow_periodicField {N : ℕ} [NeZero N]
    (w : Site → ℝ) (hw : Summable (fun i => |w i|)) (z : TorusField N) : (lp (fun _ : Site => ℝ) 1) :=
  ⟨fun i => w i * z (fun k => (i k : ZMod N)),
    (memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).2 (by
      have hh := weighted_periodic_summable hw z
      unfold reduceSite at hh
      simpa only [Real.norm_eq_abs, ENNReal.toReal_one, Real.rpow_one] using hh)⟩

private theorem periodicField_apply {N : ℕ} [NeZero N]
    {w : Site → ℝ} (hw : Summable (fun i => |w i|)) (z : TorusField N) (i : Site) :
    criticalFlow_periodicField w hw z i = w i * z (reduceSite N i) := rfl

/-- Weighted periodization is continuous from the finite torus. -/
public theorem criticalFlow_periodicField_continuous {N : ℕ} [NeZero N]
    {w : Site → ℝ} (hw : Summable (fun i => |w i|)) :
    Continuous (criticalFlow_periodicField (N := N) w hw) := by
  let L : TorusField N →ₗ[ℝ] (lp (fun _ : Site => ℝ) 1) :=
    { toFun := criticalFlow_periodicField w hw
      map_add' := fun x y => by
        ext i
        change w i * (x (reduceSite N i) + y (reduceSite N i)) =
          w i * x (reduceSite N i) + w i * y (reduceSite N i)
        exact mul_add _ _ _
      map_smul' := fun r x => by
        ext i
        change w i * (r * x (reduceSite N i)) = r * (w i * x (reduceSite N i))
        ring }
  exact L.continuous_of_finiteDimensional

private theorem periodicField_score {N : ℕ} [NeZero N]
    {w : Site → ℝ} (hw : Summable (fun i => |w i|)) (hw0 : ∀ i, w i ≠ 0)
    (H : TorusField N → ℝ) (z : TorusField N) :
    sitePartial 0 H (fun j => criticalFlow_periodicField w hw z (torusLift j) / w (torusLift j))
      = sitePartial 0 H z := by
  congr 1
  funext j
  rw [periodicField_apply, reduce_lift, mul_div_cancel_left₀ _ (hw0 _)]

private theorem eventually_reduce_zero {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (s : Finset Site) :
    ∀ᶠ n in atTop, ∀ x ∈ s, reduceSite (N n) x = 0 ↔ x = 0 := by
  rw [eventually_all_finset]
  intro x _
  by_cases hx : x = 0
  · subst x
    exact .of_forall fun _ => iff_of_true (funext fun _ => Int.cast_zero) rfl
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
    filter_upwards [hN.eventually_gt_atTop (x k).natAbs] with n hn
    simp only [hx, iff_false]
    intro h
    have hh : (x k : ZMod (N n)) = 0 := congrFun h k
    exact hk (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh) (by rwa [Int.natAbs_natCast]))

private noncomputable def test (s : Finset Site) (a : Site → ℝ) : (lp (fun _ : Site => ℝ) 1) →ᵇ ℂ := by
  let L (x : (lp (fun _ : Site => ℝ) 1)) := ∑ i ∈ s, a i * x i
  have hc : Continuous L := continuous_finsetSum _ fun i _ =>
    continuous_const.mul (lp.evalCLM ℝ (fun _ : Site => ℝ) 1 i).continuous
  refine ⟨⟨fun x => Complex.exp ((L x : ℂ) * Complex.I),
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hc).mul continuous_const)⟩, ⟨2, ?_⟩⟩
  intro x y
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (by rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num)

/-- A weak limit of periodized Gibbs laws with full support determines
the compact-uniform score limit. The uniform moment and Lipschitz
bounds are those used at paper lines 2938–2946. -/
public theorem criticalFlow_periodicScore_limit {N : ℕ → ℕ} [∀ n, NeZero (N n)]
    (hN : Tendsto N atTop atTop) {w : Site → ℝ}
    (hw : Summable (fun i => |w i|)) (hw0 : ∀ i, w i ≠ 0)
    (H : ∀ n, TorusField (N n) → ℝ) (hH : ∀ n, Differentiable ℝ (H n))
    (hD : ∀ n, HasGibbsDensity (H n))
    [MeasurableSpace (lp (fun _ : Site => ℝ) 1)] [BorelSpace (lp (fun _ : Site => ℝ) 1)]
    {μ : ℕ → ProbabilityMeasure (lp (fun _ : Site => ℝ) 1)} {ν : ProbabilityMeasure (lp (fun _ : Site => ℝ) 1)}
    [(ν : Measure (lp (fun _ : Site => ℝ) 1)).IsOpenPosMeasure]
    (hμ : Tendsto μ atTop (𝓝 ν))
    (hmap : ∀ n, (μ n : Measure (lp (fun _ : Site => ℝ) 1)) = (gibbsLaw (H n)).map (criticalFlow_periodicField w hw))
    (hi : ∀ n, Integrable (fun x : (lp (fun _ : Site => ℝ) 1) => ‖x‖ ^ 2) (μ n))
    (hνi : Integrable (fun x : (lp (fun _ : Site => ℝ) 1) => ‖x‖ ^ 2) ν)
    {B : ℝ} (hB : ∀ n, (∫ x : (lp (fun _ : Site => ℝ) 1), ‖x‖ ^ 2 ∂(μ n : Measure (lp (fun _ : Site => ℝ) 1))) ≤ B)
    (hνB : (∫ x : (lp (fun _ : Site => ℝ) 1), ‖x‖ ^ 2 ∂(ν : Measure (lp (fun _ : Site => ℝ) 1))) ≤ B)
    {K : ℝ≥0}
    (hF : ∀ n, LipschitzWith K (fun x : (lp (fun _ : Site => ℝ) 1) => sitePartial 0 (H n)
      (fun j => x (torusLift j) / w (torusLift j))))
    (h0 : ∀ n, sitePartial 0 (H n) 0 = 0) :
    ∃ f : (lp (fun _ : Site => ℝ) 1) → ℝ, LipschitzWith K f ∧ f 0 = 0 ∧
      ∀ s : Set (lp (fun _ : Site => ℝ) 1), IsCompact s → TendstoUniformlyOn
        (fun n (x : (lp (fun _ : Site => ℝ) 1)) => sitePartial 0 (H n) (fun j => x (torusLift j) / w (torusLift j)))
        f atTop s := by
  classical
  let : SeparableSpace (lp (fun _ : Site => ℝ) 1) := criticalFlow_separableField
  let : SecondCountableTopology (lp (fun _ : Site => ℝ) 1) := UniformSpace.secondCountable_of_separable _
  let F (n : ℕ) (x : (lp (fun _ : Site => ℝ) 1)) := sitePartial 0 (H n) (fun j => x (torusLift j) / w (torusLift j))
  have hF0 (n : ℕ) : F n 0 = 0 := by
    simpa only [F, lp.coeFn_zero, Pi.zero_apply, zero_div, Pi.zero_def] using h0 n
  refine criticalFlow_score_limit hμ hF hF0 hi hνi hB hνB fun s a => ?_
  have hFi (n : ℕ) : Integrable (F n) (μ n) := by
    have hId : MemLp (id : (lp (fun _ : Site => ℝ) 1) → (lp (fun _ : Site => ℝ) 1)) 2 (μ n) :=
      (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).2 (hi n)
    exact ((hF n).comp_memLp (hF0 n) hId).integrable (by norm_num)
  let P := test s a
  let A (n : ℕ) (j : TorusSite (N n)) := ∑ i ∈ s, if reduceSite (N n) i = j then a i * w i else 0
  have he (n : ℕ) (z : TorusField (N n)) :
      P (criticalFlow_periodicField w hw z) =
        Complex.exp ((↑(∑ j, A n j * z j) : ℂ) * Complex.I) := by
    change Complex.exp ((↑(∑ i ∈ s, a i * criticalFlow_periodicField w hw z i) : ℂ) * Complex.I) = _
    have hh : (∑ i ∈ s, a i * criticalFlow_periodicField w hw z i) = ∑ j, A n j * z j := by
      simp only [A, Finset.sum_mul, ite_mul, zero_mul, periodicField_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring
    rw [hh]
  have hpair (n : ℕ) :
      (∫ x, (F n x : ℂ) * P x ∂(μ n : Measure (lp (fun _ : Site => ℝ) 1))) =
        ((A n 0 : ℂ) * Complex.I) * ∫ x, P x ∂(μ n : Measure (lp (fun _ : Site => ℝ) 1)) := by
    have hc := criticalFlow_periodicField_continuous (N := N n) hw
    have hscore : Integrable (sitePartial 0 (H n)) (gibbsLaw (H n)) := by
      have hh := hFi n
      change Integrable (F n) (μ n : Measure (lp (fun _ : Site => ℝ) 1)) at hh
      rw [hmap n] at hh
      refine (hh.comp_measurable hc.measurable).congr (ae_of_all _ fun z => ?_)
      exact periodicField_score hw hw0 (H n) z
    rw [hmap n, integral_map hc.measurable.aemeasurable, integral_map hc.measurable.aemeasurable]
    · simp_rw [he n]
      have hFz (z : TorusField (N n)) : F n (criticalFlow_periodicField w hw z) = sitePartial 0 (H n) z :=
        periodicField_score hw hw0 (H n) z
      simp only [hFz]
      exact criticalFlow_gibbsFourierParts (hH n) (hD n) 0 hscore (A n)
    · exact P.continuous.aestronglyMeasurable
    · exact ((Complex.continuous_ofReal.comp (hF n).continuous).mul P.continuous).aestronglyMeasurable
  let A₀ := if 0 ∈ s then a 0 * w 0 else 0
  have hA : ∀ᶠ n in atTop, A n 0 = A₀ := by
    filter_upwards [eventually_reduce_zero hN s] with n hn
    dsimp only [A, A₀]
    rw [Finset.sum_congr rfl (fun i hi => if_congr (hn i hi) rfl rfl), Finset.sum_ite_eq']
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ |>.mp hμ P
  refine ⟨((A₀ : ℂ) * Complex.I) * ∫ x, P x ∂(ν : Measure (lp (fun _ : Site => ℝ) 1)), ?_⟩
  refine (ht.const_mul ((A₀ : ℂ) * Complex.I)).congr' ?_
  filter_upwards [hA] with n hn
  change (↑A₀ : ℂ) * Complex.I * (∫ x, P x ∂(μ n : Measure (lp (fun _ : Site => ℝ) 1))) =
    ∫ x, (F n x : ℂ) * P x ∂(μ n : Measure (lp (fun _ : Site => ℝ) 1))
  rw [hpair n, hn]

end Phi44.Proofs
