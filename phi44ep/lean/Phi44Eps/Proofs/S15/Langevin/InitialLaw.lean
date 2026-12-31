module

public import Phi44Eps.Proofs.S15.Langevin.Correlations
public import Phi44Eps.Proofs.S15.Langevin.TorusLaw
import Phi44Eps.Proofs.S15.Langevin.Moments
import Phi44Eps.Proofs.S15.Langevin.PathSpace

/-!
# The initial laws on the tori

* `tendsto_cylinder`: if the laws on the tori converge locally, then the means of a bounded continuous function of finitely many spins converge under the laws of the periodic fields. The laws
  `torusFieldLaw` of the hypothesis are those of the field continued by zero; both continuations agree on the cube (`paper/phi44eps.tex`, lines 1026, 5674).
* `fourthMoments_torus`, `fourthMoments_limit`: the bound of the fourth moments for the dynamics on the tori (stationarity; line 5702) and for the limit of the initial laws.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Phi44Eps.Proofs.TorusLimit

variable {ε : ℝ} {g : ℝ≥0∞}

private theorem inTorusCube_of_lt {n : ℕ} [NeZero n] {x : Site} (h : ∀ k, 2 * |x k| < n) : InTorusCube n x := by
  funext k
  have h1 : (-(x k : ZMod n)).valMinAbs = -x k := by
    refine (ZMod.valMinAbs_spec _ _).2 ⟨by push_cast; rfl, ?_⟩
    have h2 := h k
    have h3 := neg_abs_le (x k)
    have h4 := le_abs_self (x k)
    constructor <;> omega
  simp only [torusRep, torusProj, h1, neg_neg]

/-- A finite set of sites is in the cube of every large torus. -/
theorem eventually_inTorusCube {ns : ℕ → ℕ+} (hns : Tendsto ns atTop atTop) (S : Finset Site) : ∀ᶠ j in atTop, ∀ x ∈ S, InTorusCube (ns j) x := by
  refine (S.eventually_all).2 fun x _ => ?_
  filter_upwards [hns.eventually_ge_atTop (⟨2 * ∑ k, (x k).natAbs + 1, Nat.succ_pos _⟩ : ℕ+)] with j hj
  refine inTorusCube_of_lt fun k => ?_
  have h1 : 2 * ∑ k, (x k).natAbs + 1 ≤ (ns j : ℕ) := PNat.coe_le_coe _ _ |>.2 hj
  have h2 : (x k).natAbs ≤ ∑ k, (x k).natAbs := Finset.single_le_sum (f := fun k => (x k).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  rw [Int.abs_eq_natAbs]
  omega

private theorem torusFieldLaw_eq (n : ℕ) [NeZero n] (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) : torusFieldLaw n ε g lam ⊤ 0 = (torusLaw n ε g lam 0 0).map (torusToField n) := by
  have h1 : torusCutKernelTop n ε ⊤ = 0 := by simp [torusCutKernelTop]
  have h2 : restrictToTorus n 0 = 0 := rfl
  rw [torusFieldLaw, torusCutLawTop, h1, h2]

/-- The means of a bounded continuous function of finitely many spins converge. -/
theorem tendsto_cylinder {lams : ℕ → ℝ} {ns : ℕ → ℕ+} {μ : Measure Field} (hns : Tendsto ns atTop atTop)
    (h : ConvergesLocally (fun j => torusFieldLaw (ns j) ε g (lams j) ⊤ 0) atTop μ) (S : Finset Site) {H : Field → ℝ} (hH : Continuous H) {B : ℝ} (hB : ∀ ψ, |H ψ| ≤ B)
    (hS : ∀ ψ ψ' : Field, (∀ x ∈ S, ψ x = ψ' x) → H ψ = H ψ') :
    Tendsto (fun j => ∫ ψ, H ψ ∂(torusLaw (ns j) ε g (lams j) 0 0).map (periodicField (ns j))) atTop (𝓝 (∫ ψ, H ψ ∂μ)) := by
  classical
  let F : (S → ℝ) → ℝ := fun z => H (extendZero S z)
  have hext : Continuous (extendZero S) := by
    refine continuous_pi fun x => ?_
    unfold extendZero
    by_cases hx : x ∈ S
    · simp only [hx, dite_true]; exact continuous_apply _
    · simp only [hx, dite_false]; exact continuous_const
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hFe : ExpBounded F := ⟨B, fun z => (hB _).trans (le_mul_of_one_le_right hB0 (Real.one_le_exp (by positivity)))⟩
  have hFH : ∀ ψ, F (restrictTo S ψ) = H ψ := fun ψ => hS _ _ fun x hx => by simp [extendZero, restrictTo, hx]
  have h1 := (h S F (hH.comp hext) hFe).2.2
  simp only [hFH] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_inTorusCube hns S] with j hj
  rw [torusFieldLaw_eq, integral_map (measurable_torusToField _).aemeasurable hH.measurable.aestronglyMeasurable,
    integral_map (continuous_periodicField _).measurable.aemeasurable hH.measurable.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun φ => hS _ _ fun x hx => ?_)
  simp only [torusToField, hj x hx, ite_true, periodicField]

/-! ### Moments -/

/-- A stationary law of paths has the fourth moments of its initial law. -/
theorem fourthMoments_of_initial {Q : Measure C(ℝ≥0, Field)} (hQ : IsStationaryProcess (fun t (u : C(ℝ≥0, Field)) => u t) Q) {ν : Measure Field} {M : ℝ}
    (h0 : Q.map (fun u => u 0) = ν) (h : ∀ x, Integrable (fun ψ : Field => ψ x ^ 4) ν ∧ ∫ ψ, ψ x ^ 4 ∂ν ≤ M) : FourthMomentsLe Q M := by
  intro t x
  have h1 : Q.map (fun u => u t) = ν := (stationary_map_eq hQ t).trans h0
  have hm : Measurable fun u : C(ℝ≥0, Field) => u t := ContinuousMap.measurable_eval t
  have hs : AEStronglyMeasurable (fun ψ : Field => ψ x ^ 4) (Q.map fun u => u t) := ((measurable_pi_apply x).pow_const 4).aestronglyMeasurable
  have h2 := h x
  rw [← h1, integrable_map_measure hs hm.aemeasurable, integral_map hm.aemeasurable hs] at h2
  exact h2

/-- What the proof uses of the dynamics on a torus: it is stationary and reversible, its fourth moments are bounded, and its initial law is that of the periodic field. -/
theorem torusDynamics_facts (hg : 0 < g) (hg' : g < ⊤) {n : ℕ} [NeZero n] {lam : ℝ} {Q : Measure C(ℝ≥0, Field)} (hQ : IsTorusDynamicsLaw ε g lam n Q) :
    IsStationaryProcess (fun t (u : C(ℝ≥0, Field)) => u t) Q ∧ IsReversibleProcess (fun t (u : C(ℝ≥0, Field)) => u t) Q ∧
      Q.map (fun u => u 0) = (torusLaw n ε g lam 0 0).map (periodicField n) := by
  obtain ⟨Ω, mΩ, P, W, φ, hP, hφ, hQφ⟩ := hQ
  obtain ⟨h1, h2⟩ := torusDynamics_reversible hg hg' lam n hφ
  have hπ := (continuous_periodicField n).measurable
  refine ⟨(pathLaw_stationary hQφ).1 (stationary_comp hπ h1), (pathLaw_reversible hQφ).1 (reversible_comp hπ h2), ?_⟩
  obtain ⟨Z, hZ, hZφ⟩ := hQφ
  rw [← hZ.map_eq, AEMeasurable.map_map_of_aemeasurable (ContinuousMap.measurable_eval 0).aemeasurable hZ.aemeasurable, ← hφ.data.initial_law.map_eq,
    AEMeasurable.map_map_of_aemeasurable hπ.aemeasurable hφ.data.initial_law.aemeasurable]
  refine Measure.map_congr ?_
  filter_upwards [hZφ] with ω hω using hω 0

private theorem fourth_periodic {n : ℕ} [NeZero n] {lam M : ℝ}
    (h : ∀ x : TorusSite n, Integrable (fun φ : TorusField n => φ x ^ 4) (torusLaw n ε g lam 0 0) ∧ ∫ φ, φ x ^ 4 ∂torusLaw n ε g lam 0 0 ≤ M) (x : Site) :
    Integrable (fun ψ : Field => ψ x ^ 4) ((torusLaw n ε g lam 0 0).map (periodicField n)) ∧ ∫ ψ, ψ x ^ 4 ∂(torusLaw n ε g lam 0 0).map (periodicField n) ≤ M := by
  have hπ := (continuous_periodicField n).measurable
  have hs : AEStronglyMeasurable (fun ψ : Field => ψ x ^ 4) ((torusLaw n ε g lam 0 0).map (periodicField n)) := ((measurable_pi_apply x).pow_const 4).aestronglyMeasurable
  rw [integrable_map_measure hs hπ.aemeasurable, integral_map hπ.aemeasurable hs]
  exact h (torusProj n x)

/-- The fourth moments are bounded uniformly in time, in the site and in the torus. -/
theorem fourthMoments_torus (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) (hg' : g < ⊤) (L : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (n : ℕ) [NeZero n] (lam : ℝ), |lam| ≤ L →
    IsProbabilityMeasure (torusLaw n ε g lam 0 0) ∧ (∀ x : Site, ∫ φ, torusToField n φ x ^ 4 ∂torusLaw n ε g lam 0 0 ≤ M) ∧
      ∀ Q, IsTorusDynamicsLaw ε g lam n Q → FourthMomentsLe Q M := by
  obtain ⟨M, hM0, hM⟩ := exists_fourth_moment_bound hε.1 (hε.2.trans_lt (by norm_num)) hg hg' L
  refine ⟨M, hM0, fun n _ lam hlam => ⟨(hM n lam hlam).1, fun x => ?_, fun Q hQ => ?_⟩⟩
  · by_cases hx : InTorusCube n x
    · simp only [torusToField, hx, ite_true]
      exact ((hM n lam hlam).2 _).2
    · simp only [torusToField, hx, ite_false]
      simpa using hM0
  · obtain ⟨h1, -, h3⟩ := torusDynamics_facts hg hg' hQ
    exact fourthMoments_of_initial h1 h3 (fourth_periodic (hM n lam hlam).2)

/-- The bound passes to the limit of the initial laws. -/
theorem fourthMoments_limit {lams : ℕ → ℝ} {ns : ℕ → ℕ+} {μ : Measure Field} {M : ℝ} (h : ConvergesLocally (fun j => torusFieldLaw (ns j) ε g (lams j) ⊤ 0) atTop μ)
    (hM : ∀ j (x : Site), ∫ φ, torusToField (ns j) φ x ^ 4 ∂torusLaw (ns j) ε g (lams j) 0 0 ≤ M) (x : Site) :
    Integrable (fun ψ : Field => ψ x ^ 4) μ ∧ ∫ ψ, ψ x ^ 4 ∂μ ≤ M := by
  have hF : ExpBounded fun z : ({x} : Finset Site) → ℝ => z ⟨x, Finset.mem_singleton_self x⟩ ^ 4 := by
    refine ⟨24, fun z => ?_⟩
    have h1 := Real.pow_div_factorial_le_exp _ (abs_nonneg (z ⟨x, Finset.mem_singleton_self x⟩)) 4
    have h2 : |z ⟨x, Finset.mem_singleton_self x⟩| ≤ ∑ i, |z i| := Finset.single_le_sum (f := fun i => |z i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
    have h3 : Real.exp |z ⟨x, Finset.mem_singleton_self x⟩| ≤ Real.exp (24 * ∑ i, |z i|) := Real.exp_le_exp.2 (by linarith only [h2, abs_nonneg (z ⟨x, Finset.mem_singleton_self x⟩)])
    rw [abs_pow]
    have h4 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [h4, div_le_iff₀ (by norm_num)] at h1
    linarith only [h1, h3]
  obtain ⟨h1, -, h2⟩ := h {x} _ (by fun_prop) hF
  refine ⟨h1, le_of_tendsto' h2 fun j => ?_⟩
  change ∫ ψ : Field, ψ x ^ 4 ∂torusFieldLaw (ns j) ε g (lams j) ⊤ 0 ≤ M
  rw [torusFieldLaw_eq, integral_map (measurable_torusToField _).aemeasurable ((measurable_pi_apply x).pow_const 4).aestronglyMeasurable]
  exact hM j x

/-- The first moments of a law with bounded fourth moments. -/
theorem lintegral_first_le {ν : Measure Field} [IsProbabilityMeasure ν] {M : ℝ} {x : Site} (h : Integrable (fun ψ : Field => ψ x ^ 4) ν ∧ ∫ ψ, ψ x ^ 4 ∂ν ≤ M) :
    ∫⁻ ψ, ‖ψ x‖ₑ ∂ν ≤ ENNReal.ofReal (1 + M) := by
  have hi := (integrable_const (1 : ℝ)).add h.1
  have hle : ∀ ψ : Field, ‖ψ x‖ ≤ 1 + ψ x ^ 4 := fun ψ => by
    rw [Real.norm_eq_abs, show ψ x ^ 4 = |ψ x| ^ 4 by rw [pow_abs, abs_of_nonneg (by positivity)]]
    nlinarith only [sq_nonneg (|ψ x| - 1), sq_nonneg (|ψ x| ^ 2 - 1), abs_nonneg (ψ x)]
  calc ∫⁻ ψ, ‖ψ x‖ₑ ∂ν ≤ ∫⁻ ψ, ENNReal.ofReal (1 + ψ x ^ 4) ∂ν := lintegral_mono fun ψ => by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hle ψ)
    _ = ENNReal.ofReal (∫ ψ, (1 + ψ x ^ 4) ∂ν) := (ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun ψ => (norm_nonneg _).trans (hle ψ))).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_add (integrable_const _) h.1, integral_const, probReal_univ, one_smul]
        linarith only [h.2]

end Phi44Eps.Proofs.TorusLimit
