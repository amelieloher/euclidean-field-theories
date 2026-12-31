module

public import Phi44.Proofs.P1.OU.ItoWiener
public import Phi44.Proofs.P1.OU.WienerConcatenation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Passing the bracket to the limit between observation times

Continuity of the integrand and the expected bracket density on each
interval suffices for the Gaussian approximation of the sum of remainders.
The test can jump at the observation times in paper lines 4993–4997.
-/

open Filter MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Phi44.Proofs

open TorusRev.Wiener

private theorem ou_piecewise_mean_abs_of_nonneg
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Ω → ℝ} {V : ℕ → Ω → ℝ}
    (hB : Integrable B P) (hV : ∀ q, Integrable (V q) P)
    (hB₀ : ∀ᵐ ω ∂P, 0 ≤ B ω) (hV₀ : ∀ q, ∀ᵐ ω ∂P, 0 ≤ V q ω)
    (hAE : ∀ᵐ ω ∂P, Tendsto (fun q => V q ω) atTop (𝓝 (B ω)))
    (hMean : Tendsto (fun q => ∫ ω, V q ω ∂P) atTop (𝓝 (∫ ω, B ω ∂P))) :
    Tendsto (fun q => ∫ ω, |V q ω - B ω| ∂P) atTop (𝓝 0) := by
  let m := fun q ω => min (B ω) (V q ω)
  have hmb (q : ℕ) : ∀ᵐ ω ∂P, ‖m q ω‖ ≤ B ω := by
    filter_upwards [hB₀, hV₀ q] with ω hb hv
    rw [Real.norm_of_nonneg (le_min hb hv)]
    exact min_le_left _ _
  have hmm (q : ℕ) : AEStronglyMeasurable (m q) P :=
    (hB.aemeasurable.min (hV q).aemeasurable).aestronglyMeasurable
  have hm (q : ℕ) : Integrable (m q) P := hB.mono' (hmm q) (hmb q)
  have hlim : Tendsto (fun q => ∫ ω, m q ω ∂P) atTop (𝓝 (∫ ω, B ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence B hmm hB hmb ?_
    filter_upwards [hAE] with ω hω
    simpa only [m, min_self] using (tendsto_const_nhds (x := B ω)).min hω
  have he (q : ℕ) : (∫ ω, |V q ω - B ω| ∂P) =
      (∫ ω, V q ω ∂P) + (∫ ω, B ω ∂P) - 2 * ∫ ω, m q ω ∂P := by
    have e (ω : Ω) : |V q ω - B ω| = V q ω + B ω - 2 * m q ω := by
      by_cases h : B ω ≤ V q ω
      · rw [abs_of_nonneg (sub_nonneg.mpr h), show m q ω = B ω from min_eq_left h]
        ring
      · have h' := le_of_not_ge h
        rw [abs_of_nonpos (sub_nonpos.mpr h'), show m q ω = V q ω from min_eq_right h']
        ring
    rw [show (fun ω => |V q ω - B ω|) = _ from funext e]
    have hsum : Integrable (fun ω => V q ω + B ω) P := (hV q).add hB
    rw [integral_sub hsum ((hm q).const_mul 2), integral_add (hV q) hB, integral_const_mul]
  simp_rw [he]
  have hz : (∫ ω, B ω ∂P) + (∫ ω, B ω ∂P) - 2 * (∫ ω, B ω ∂P) = 0 := by
    rw [← two_mul, sub_self]
  simpa only [hz] using (hMean.add_const (∫ ω, B ω ∂P)).sub (hlim.const_mul 2)

private theorem ou_bracket_dyadic_atTop : Tendsto ouItoDyadic atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  have h := (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2 : ℕ) by decide)).eventually_ge_atTop (k + 1)
  filter_upwards [h] with q hq
  have he : ouItoDyadic q + 1 = 2 ^ q :=
    Nat.sub_add_cancel (Nat.one_le_pow q 2 (by decide))
  exact Nat.le_of_add_le_add_right (he.symm ▸ hq)

private theorem ou_piece_bracket_mean
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ]
    {r t : ℝ} (hrt : r ≤ t) (a : ℝ → E × WienerPath ι → EuclideanSpace ℝ ι)
    (hc : ∀ᵐ ω ∂(μ.prod (wienerMeasure ι)), ContinuousOn (fun u => a u ω) (Icc r t))
    (hi : ∀ u ∈ Icc r t, Integrable (fun ω => ‖a u ω‖ ^ 2) (μ.prod (wienerMeasure ι)))
    (hip : Integrable (fun (p : ℝ × (E × WienerPath ι)) => ‖a p.1 p.2‖ ^ 2)
      ((volume.restrict (Ioc r t)).prod (μ.prod (wienerMeasure ι))))
    (hmean : ContinuousOn (fun u => ∫ ω, ‖a u ω‖ ^ 2 ∂(μ.prod (wienerMeasure ι))) (Icc r t)) :
    let U := fun q => ouItoTime r t (ouItoDyadic q)
    let B := fun ω => ∫ u in r..t, ‖a u ω‖ ^ 2
    let V := fun q ω => ∑ j ∈ range (ouItoDyadic q + 1), ouItoMesh r t (ouItoDyadic q) * ‖a (U q j) ω‖ ^ 2
    Integrable B (μ.prod (wienerMeasure ι)) ∧
      (∀ q, Integrable (fun ω => V q ω - B ω) (μ.prod (wienerMeasure ι))) ∧
      Tendsto (fun q => ∫ ω, |V q ω - B ω| ∂(μ.prod (wienerMeasure ι))) atTop (𝓝 0) := by
  intro U B V
  let P := μ.prod (wienerMeasure ι)
  have hB : Integrable B P := by simpa only [B, intervalIntegral.integral_of_le hrt] using hip.integral_prod_right
  have hV (q : ℕ) : Integrable (V q) P :=
    integrable_finsetSum _ fun j hj =>
      (hi _ (ou_itoTime_mem hrt _ (mem_range.mp hj).le)).const_mul _
  have hV₀ (q : ℕ) (ω : E × WienerPath ι) : 0 ≤ V q ω :=
    sum_nonneg fun _ _ => mul_nonneg (ou_itoMesh_nonneg hrt _) (sq_nonneg _)
  have hAE : ∀ᵐ ω ∂P, Tendsto (fun q => V q ω) atTop (𝓝 (B ω)) := by
    filter_upwards [hc] with ω hω
    simpa only [V, U, B, Function.comp_def, Pi.pow_apply, mul_comm (ouItoMesh r t _)] using
      (ou_ito_grid_integral hrt (hω.norm.pow 2)).comp ou_bracket_dyadic_atTop
  have hAvg : (∫ ω, B ω ∂P) = ∫ u in r..t, ∫ ω, ‖a u ω‖ ^ 2 ∂P := by
    simp only [B, intervalIntegral.integral_of_le hrt]
    rw [← integral_prod_symm _ hip, integral_prod _ hip]
  have hMesh (q : ℕ) : (∫ ω, V q ω ∂P) =
      ∑ j ∈ range (ouItoDyadic q + 1), (∫ ω, ‖a (U q j) ω‖ ^ 2 ∂P) *
        ouItoMesh r t (ouItoDyadic q) := by
    dsimp only [V]
    rw [integral_finsetSum _ (fun j hj =>
      (hi _ (ou_itoTime_mem hrt _ (mem_range.mp hj).le)).const_mul _)]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, mul_comm]
  have hMean : Tendsto (fun q => ∫ ω, V q ω ∂P) atTop (𝓝 (∫ ω, B ω ∂P)) := by
    simp_rw [hMesh, hAvg]
    exact (ou_ito_grid_integral hrt hmean).comp ou_bracket_dyadic_atTop
  have hB₀ : ∀ᵐ ω ∂P, 0 ≤ B ω :=
    hAE.mono fun ω hω => le_of_tendsto_of_tendsto tendsto_const_nhds hω
      (Eventually.of_forall fun q => hV₀ q ω)
  exact ⟨hB, (fun q => (hV q).sub hB),
    ou_piecewise_mean_abs_of_nonneg hB hV hB₀ (fun q => Eventually.of_forall (hV₀ q)) hAE hMean⟩

/-- For piecewise continuous predictable integrands, convergence of the
stochastic sums on the individual smooth intervals suffices for the
Gaussian characteristic-function estimate for their sum. -/
public theorem ou_wiener_piecewise_characteristic
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (t : ℕ → ℝ≥0) (ht : Monotone t) (K : ℕ)
    (a : ℕ → ℝ≥0 → E × WienerPath ι → EuclideanSpace ℝ ι)
    (ha : ∀ b u, Measurable[ouWienerFiltration (E := E) (ι := ι) u] (a b u))
    (hc : ∀ b ∈ range K, ∀ᵐ ω ∂(μ.prod (wienerMeasure ι)),
      ContinuousOn (fun u : ℝ => a b u.toNNReal ω) (Icc (t b : ℝ) (t (b + 1))))
    (hi : ∀ b ∈ range K, ∀ u ∈ Icc (t b : ℝ) (t (b + 1)),
      Integrable (fun ω => ‖a b u.toNNReal ω‖ ^ 2) (μ.prod (wienerMeasure ι)))
    (hip : ∀ b ∈ range K,
      Integrable (fun (p : ℝ × (E × WienerPath ι)) => ‖a b p.1.toNNReal p.2‖ ^ 2)
        ((volume.restrict (Ioc (t b : ℝ) (t (b + 1)))).prod (μ.prod (wienerMeasure ι))))
    (hmean : ∀ b ∈ range K,
      ContinuousOn (fun u : ℝ => ∫ ω, ‖a b u.toNNReal ω‖ ^ 2 ∂(μ.prod (wienerMeasure ι)))
        (Icc (t b : ℝ) (t (b + 1))))
    (M : ℕ → E × WienerPath ι → ℝ) {v : ℝ} (hv : 0 ≤ v) :
    let U := ouWienerPieceTime t
    let B := fun ω => ∑ b ∈ range K, ∫ u in (t b : ℝ)..(t (b + 1) : ℝ), ‖a b u.toNNReal ω‖ ^ 2
    (∀ b ∈ range K, ∀ᵐ ω ∂(μ.prod (wienerMeasure ι)), Tendsto (fun q => ∑ j ∈ range (ouItoDyadic q + 1),
      ⟪a b (U q b j) ω, ω.2 (U q b (j + 1)) - ω.2 (U q b j)⟫_ℝ) atTop (𝓝 (M b ω))) →
    ‖(∫ ω, Complex.exp (((∑ b ∈ range K, M b ω : ℝ) : ℂ) * Complex.I)
          ∂(μ.prod (wienerMeasure ι))) - (Real.exp (-v / 2) : ℂ)‖ ≤
      (2 + Real.exp ((v + 1) / 2) / 2 * (2 * v + 1)) * ∫ ω, |B ω - v| ∂(μ.prod (wienerMeasure ι)) := by
  intro U B hM
  let P := μ.prod (wienerMeasure ι)
  let B₀ := fun b ω => ∫ u in (t b : ℝ)..(t (b + 1) : ℝ), ‖a b u.toNNReal ω‖ ^ 2
  let V₀ := fun q b ω => ∑ j ∈ range (ouItoDyadic q + 1),
    ((U q b (j + 1) : ℝ) - U q b j) * ‖a b (U q b j) ω‖ ^ 2
  have htime (b : ℕ) : (t b : ℝ) ≤ t (b + 1) := NNReal.coe_le_coe.mpr (ht (Nat.le_succ b))
  have hStep (q b j : ℕ) : ((U q b (j + 1) : ℝ) - U q b j) =
      ouItoMesh (t b : ℝ) (t (b + 1)) (ouItoDyadic q) := by
    have hc' (i : ℕ) : (U q b i : ℝ) = ouItoTime (t b : ℝ) (t (b + 1)) (ouItoDyadic q) i := by
      exact Real.coe_toNNReal _ (add_nonneg (NNReal.coe_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (ou_itoMesh_nonneg (htime b) _)))
    rw [hc', hc', ou_itoTime_succ, add_sub_cancel_left]
  have hLoc (b : ℕ) (hb : b ∈ range K) :
      Integrable (B₀ b) P ∧ (∀ q, Integrable (fun ω => V₀ q b ω - B₀ b ω) P) ∧
        Tendsto (fun q => ∫ ω, |V₀ q b ω - B₀ b ω| ∂P) atTop (𝓝 0) := by
    have h := ou_piece_bracket_mean μ (htime b) (fun u => a b u.toNNReal)
      (hc b hb) (hi b hb) (hip b hb) (hmean b hb)
    simp only [V₀, hStep]
    exact h
  have hSum (q : ℕ) : Integrable (fun ω => ∑ b ∈ range K, |V₀ q b ω - B₀ b ω|) P :=
    integrable_finsetSum _ fun b hb => ((hLoc b hb).2.1 q).abs
  have hDom (q : ℕ) (ω : E × WienerPath ι) :
      |(∑ b ∈ range K, V₀ q b ω) - B ω| ≤ ∑ b ∈ range K, |V₀ q b ω - B₀ b ω| := by
    change |(∑ b ∈ range K, V₀ q b ω) - (∑ b ∈ range K, B₀ b ω)| ≤ _
    rw [← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  have hVB (q : ℕ) : Integrable (fun ω => |(∑ b ∈ range K, V₀ q b ω) - B ω|) P := by
    have he : (fun ω => (∑ b ∈ range K, V₀ q b ω) - B ω) =
        fun ω => ∑ b ∈ range K, (V₀ q b ω - B₀ b ω) := by
      funext ω
      exact (sum_sub_distrib (fun b => V₀ q b ω) (fun b => B₀ b ω)).symm
    rw [show (fun ω => |(∑ b ∈ range K, V₀ q b ω) - B ω|) =
        (fun ω => |∑ b ∈ range K, (V₀ q b ω - B₀ b ω)|) from funext fun ω => congrArg (|·|) (congrFun he ω)]
    exact (integrable_finsetSum _ fun b hb => ((hLoc b hb).2.1 q)).abs
  have hLim : Tendsto (fun q => ∫ ω, |(∑ b ∈ range K, V₀ q b ω) - B ω| ∂P) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (range K) fun b hb => (hLoc b hb).2.2
    simp only [sum_const_zero] at h
    refine squeeze_zero (fun q => integral_nonneg fun _ => abs_nonneg _) (fun q => ?_) h
    rw [← integral_finsetSum _ (fun b hb => ((hLoc b hb).2.1 q).abs)]
    exact integral_mono (hVB q) (hSum q) (hDom q)
  have hBS : Integrable B P := integrable_finsetSum _ fun b hb => (hLoc b hb).1
  have hAll : ∀ᵐ ω ∂P, ∀ b ∈ range K, Tendsto (fun q => ∑ j ∈ range (ouItoDyadic q + 1),
      ⟪a b (U q b j) ω, ω.2 (U q b (j + 1)) - ω.2 (U q b j)⟫_ℝ) atTop (𝓝 (M b ω)) :=
    (eventually_all_finset _).mpr hM
  apply ou_wiener_concatenated_characteristic μ t ht K a ha (fun ω => ∑ b ∈ range K, M b ω) B hv
    _ hVB ((hBS.sub (integrable_const v)).abs) hLim
  filter_upwards [hAll] with ω hω
  exact tendsto_finsetSum _ hω

end Phi44.Proofs
