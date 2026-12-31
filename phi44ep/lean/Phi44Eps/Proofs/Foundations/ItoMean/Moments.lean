module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Families of random variables with bounded moments

Tools for `ItoMean.Stmt`: families `X_i`, `i ∈ J`, whose moments of every order are bounded uniformly in `i`, a convergence theorem for means of such families, and the
moments of a time integral.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Phi44Eps.Proofs.MeanIto

variable {ι κ Ω E F : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- All moments of `X_i` are finite and bounded uniformly in `i ∈ J`. -/
@[expose] public def BddMoments (P : Measure Ω) (J : Set ι) (X : ι → Ω → E) : Prop :=
  ∀ p : ℕ, ∃ K : ℝ, ∀ i ∈ J, Integrable (fun ω => ‖X i ω‖ ^ p) P ∧ ∫ ω, ‖X i ω‖ ^ p ∂P ≤ K

namespace BddMoments

variable {J : Set ι} {X : ι → Ω → E} {Y : ι → Ω → F}

public theorem mono (hX : BddMoments P J X) (hY : ∀ i ∈ J, AEStronglyMeasurable (Y i) P)
    (h : ∀ i ∈ J, ∀ᵐ ω ∂P, ‖Y i ω‖ ≤ ‖X i ω‖) : BddMoments P J Y := by
  intro p
  obtain ⟨K, hK⟩ := hX p
  refine ⟨K, fun i hi => ?_⟩
  have hle : ∀ᵐ ω ∂P, ‖Y i ω‖ ^ p ≤ ‖X i ω‖ ^ p := (h i hi).mono fun ω hω => pow_le_pow_left₀ (norm_nonneg _) hω p
  have hint : Integrable (fun ω => ‖Y i ω‖ ^ p) P := (hK i hi).1.mono' ((hY i hi).norm.pow p) (hle.mono fun ω hω => by
    rwa [Real.norm_of_nonneg (by positivity)])
  exact ⟨hint, (integral_mono_ae hint (hK i hi).1 hle).trans (hK i hi).2⟩

public theorem comp (hX : BddMoments P J X) {J' : Set κ} {f : κ → ι} (hf : ∀ k ∈ J', f k ∈ J) :
    BddMoments P J' (fun k => X (f k)) := fun p =>
  (hX p).imp fun _ hK k hk => hK _ (hf k hk)

public theorem const [IsProbabilityMeasure P] (c : E) : BddMoments P J (fun _ _ => c) := fun p =>
  ⟨‖c‖ ^ p, fun _ _ => ⟨integrable_const _, by simp⟩⟩

public theorem npow (hX : BddMoments P J X) (k : ℕ) : BddMoments P J (fun i ω => ‖X i ω‖ ^ k) := by
  intro p
  obtain ⟨K, hK⟩ := hX (k * p)
  refine ⟨K, fun i hi => ?_⟩
  simp only [norm_pow, norm_norm, ← pow_mul]
  exact hK i hi

public theorem add (hX : BddMoments P J X) {Y : ι → Ω → E} (hY : BddMoments P J Y)
    (mX : ∀ i ∈ J, AEStronglyMeasurable (X i) P) (mY : ∀ i ∈ J, AEStronglyMeasurable (Y i) P) :
    BddMoments P J (fun i ω => X i ω + Y i ω) := by
  intro p
  obtain ⟨K, hK⟩ := hX p
  obtain ⟨L, hL⟩ := hY p
  refine ⟨2 ^ (p - 1) * (K + L), fun i hi => ?_⟩
  have hi' := ((hK i hi).1.add (hL i hi).1).const_mul (2 ^ (p - 1))
  have hle (ω : Ω) : ‖X i ω + Y i ω‖ ^ p ≤ 2 ^ (p - 1) * (‖X i ω‖ ^ p + ‖Y i ω‖ ^ p) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) p).trans (add_pow_le (norm_nonneg _) (norm_nonneg _) p)
  have hint : Integrable (fun ω => ‖X i ω + Y i ω‖ ^ p) P := hi'.mono' (((mX i hi).add (mY i hi)).norm.pow p)
    (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (by positivity)]; exact hle ω)
  refine ⟨hint, (integral_mono hint hi' hle).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add (hK i hi).1 (hL i hi).1]
  exact mul_le_mul_of_nonneg_left (add_le_add (hK i hi).2 (hL i hi).2) (by positivity)

public theorem sum [IsProbabilityMeasure P] {A : Type*} (s : Finset A) {X : A → ι → Ω → ℝ} (hX : ∀ a ∈ s, BddMoments P J (X a))
    (mX : ∀ a ∈ s, ∀ i ∈ J, AEStronglyMeasurable (X a i) P) : BddMoments P J (fun i ω => ∑ a ∈ s, X a i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (P := P) (J := J) (0 : ℝ)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    refine (hX a (Finset.mem_insert_self a s)).add (ih (fun b hb => hX b (Finset.mem_insert_of_mem hb)) fun b hb => mX b (Finset.mem_insert_of_mem hb))
      (mX a (Finset.mem_insert_self a s)) fun i hi => ?_
    exact Finset.aestronglyMeasurable_fun_sum s fun b hb => mX b (Finset.mem_insert_of_mem hb) i hi

public theorem const_mul {X : ι → Ω → ℝ} (hX : BddMoments P J X) (c : ℝ) : BddMoments P J (fun i ω => c * X i ω) := by
  intro p
  obtain ⟨K, hK⟩ := hX p
  refine ⟨‖c‖ ^ p * K, fun i hi => ?_⟩
  simp only [norm_mul, mul_pow]
  refine ⟨(hK i hi).1.const_mul _, ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hK i hi).2 (by positivity)

/-- Polynomial weights keep bounded moments. -/
public theorem poly [IsProbabilityMeasure P] (hX : BddMoments P J X) (mX : ∀ i ∈ J, AEStronglyMeasurable (X i) P) (C : ℝ) (k : ℕ) :
    BddMoments P J (fun i ω => C * (1 + ‖X i ω‖) ^ k) := by
  have h1 := (const (P := P) (J := J) (1 : ℝ)).add (hX.npow 1) (fun _ _ => aestronglyMeasurable_const) fun i hi => (mX i hi).norm.pow 1
  refine ((h1.npow k).const_mul C).mono (fun i hi => (((mX i hi).norm.const_add 1).pow k).const_mul C) fun i _ => ae_of_all _ fun ω => ?_
  simp only [pow_one]
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖X i ω‖)]

public theorem integrable {i : ι} (hX : BddMoments P J X) (hi : i ∈ J) (mX : AEStronglyMeasurable (X i) P) : Integrable (X i) P := by
  obtain ⟨K, hK⟩ := hX 1
  exact (integrable_norm_iff mX).1 (by simpa only [pow_one] using (hK i hi).1)

public theorem norm_mul_norm (hX : BddMoments P J X) (hY : BddMoments P J Y) (mX : ∀ i ∈ J, AEStronglyMeasurable (X i) P)
    (mY : ∀ i ∈ J, AEStronglyMeasurable (Y i) P) : BddMoments P J (fun i ω => ‖X i ω‖ * ‖Y i ω‖) := by
  refine ((hX.npow 2).add (hY.npow 2) (fun i hi => (mX i hi).norm.pow 2) fun i hi => (mY i hi).norm.pow 2).mono
    (fun i hi => (mX i hi).norm.mul (mY i hi).norm) fun i _ => ae_of_all _ fun ω => ?_
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  nlinarith only [sq_nonneg (‖X i ω‖ - ‖Y i ω‖), sq_nonneg (‖X i ω‖), sq_nonneg (‖Y i ω‖)]

end BddMoments

/-- A family with bounded moments that converges to zero almost surely converges to zero in `L²`. -/
private theorem tendsto_sq [IsProbabilityMeasure P] {l : Filter ι} [l.IsCountablyGenerated] {J : Set ι} (hJ : ∀ᶠ i in l, i ∈ J)
    {ρ : ι → Ω → ℝ} (mρ : ∀ i ∈ J, AEStronglyMeasurable (ρ i) P) (hρ : BddMoments P J ρ)
    (h : ∀ᵐ ω ∂P, Tendsto (fun i => ρ i ω) l (𝓝 0)) : Tendsto (fun i => ∫ ω, ρ i ω ^ 2 ∂P) l (𝓝 0) := by
  obtain ⟨K, hK⟩ := hρ 4
  obtain ⟨K₂, hK₂⟩ := hρ 2
  rw [Metric.tendsto_nhds]
  intro ε hε
  let N := 2 * (|K| + 1) / ε
  have hN : 0 < N := by positivity
  have ht : Tendsto (fun i => ∫ ω, min (ρ i ω ^ 2) N ∂P) l (𝓝 (∫ _, (0 : ℝ) ∂P)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => N) (hJ.mono fun i hi => ((mρ i hi).pow 2).inf aestronglyMeasurable_const)
      (.of_forall fun i => ae_of_all _ fun ω => ?_) (integrable_const _) (h.mono fun ω hω => ?_)
    · rw [Real.norm_of_nonneg (le_min (sq_nonneg _) hN.le)]
      exact min_le_right _ _
    · have := (hω.pow 2).min (tendsto_const_nhds (x := N))
      simpa [min_eq_left hN.le] using this
  rw [integral_zero] at ht
  filter_upwards [hJ, Metric.tendsto_nhds.1 ht (ε / 2) (by positivity)] with i hi hlt
  have h4 : Integrable (fun ω => ρ i ω ^ 4) P := by
    simpa only [Real.norm_eq_abs, Even.pow_abs (show Even 4 by decide)] using (hK i hi).1
  have h4' : ∫ ω, ρ i ω ^ 4 ∂P ≤ K := by
    simpa only [Real.norm_eq_abs, Even.pow_abs (show Even 4 by decide)] using (hK i hi).2
  have h2 : Integrable (fun ω => ρ i ω ^ 2) P := by simpa only [Real.norm_eq_abs, sq_abs] using (hK₂ i hi).1
  have hm : Integrable (fun ω => min (ρ i ω ^ 2) N) P := h2.inf (integrable_const N)
  have hle : ∫ ω, ρ i ω ^ 2 ∂P ≤ (∫ ω, min (ρ i ω ^ 2) N ∂P) + K / N := by
    calc
      _ ≤ ∫ ω, (min (ρ i ω ^ 2) N + ρ i ω ^ 4 / N) ∂P := by
        refine integral_mono h2 (hm.add (h4.div_const N)) fun ω => ?_
        change ρ i ω ^ 2 ≤ min (ρ i ω ^ 2) N + ρ i ω ^ 4 / N
        rcases le_total (ρ i ω ^ 2) N with hc | hc
        · rw [min_eq_left hc]
          exact le_add_of_nonneg_right (by positivity)
        · rw [min_eq_right hc]
          refine le_add_of_nonneg_of_le hN.le ?_
          rw [le_div_iff₀ hN]
          nlinarith only [hc, sq_nonneg (ρ i ω)]
      _ = (∫ ω, min (ρ i ω ^ 2) N ∂P) + (∫ ω, ρ i ω ^ 4 ∂P) / N := by
        rw [integral_add hm (h4.div_const N), integral_div]
      _ ≤ _ := by gcongr
  have hKN : K / N ≤ ε / 2 := by
    rw [div_le_iff₀ hN]
    have : ε / 2 * N = |K| + 1 := by simp only [N]; field_simp
    linarith [le_abs_self K]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω => le_min (sq_nonneg _) hN.le)] at hlt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω => sq_nonneg _)]
  linarith

/-- If `ρ_i → 0` almost surely and all moments of `ρ_i` and `W_i` are bounded, then `E|ρ_i W_i| → 0`. -/
public theorem tendsto_integral_mul [IsProbabilityMeasure P] {l : Filter ι} [l.IsCountablyGenerated] {J : Set ι} (hJ : ∀ᶠ i in l, i ∈ J)
    {ρ W : ι → Ω → ℝ} (mρ : ∀ i ∈ J, AEStronglyMeasurable (ρ i) P) (mW : ∀ i ∈ J, AEStronglyMeasurable (W i) P)
    (hρ : BddMoments P J ρ) (hW : BddMoments P J W)
    (h : ∀ᵐ ω ∂P, Tendsto (fun i => ρ i ω) l (𝓝 0)) : Tendsto (fun i => ∫ ω, |ρ i ω| * |W i ω| ∂P) l (𝓝 0) := by
  obtain ⟨K, hK⟩ := hW 2
  obtain ⟨K₂, hK₂⟩ := hρ 2
  have ht := tendsto_sq hJ mρ hρ h
  rw [Metric.tendsto_nhds] at ht ⊢
  intro ε hε
  let η := ε / (|K| + 1)
  have hη : 0 < η := by positivity
  filter_upwards [hJ, ht (ε * η) (by positivity)] with i hi hlt
  have h2 : Integrable (fun ω => ρ i ω ^ 2) P := by simpa only [Real.norm_eq_abs, sq_abs] using (hK₂ i hi).1
  have hw : Integrable (fun ω => W i ω ^ 2) P := by simpa only [Real.norm_eq_abs, sq_abs] using (hK i hi).1
  have hw' : ∫ ω, W i ω ^ 2 ∂P ≤ K := by simpa only [Real.norm_eq_abs, sq_abs] using (hK i hi).2
  have hle (ω : Ω) : |ρ i ω| * |W i ω| ≤ ρ i ω ^ 2 / η / 2 + η * W i ω ^ 2 / 2 := by
    rw [← sq_abs (ρ i ω), ← sq_abs (W i ω)]
    have h0 : 0 ≤ (|ρ i ω| - η * |W i ω|) ^ 2 / η := by positivity
    have h1 : (|ρ i ω| - η * |W i ω|) ^ 2 / η = |ρ i ω| ^ 2 / η - 2 * (|ρ i ω| * |W i ω|) + η * |W i ω| ^ 2 := by field_simp; ring
    linarith
  have hi2 : Integrable (fun ω => ρ i ω ^ 2 / η / 2) P := (h2.div_const η).div_const 2
  have hi3 : Integrable (fun ω => η * W i ω ^ 2 / 2) P := (hw.const_mul η).div_const 2
  have hint : Integrable (fun ω => |ρ i ω| * |W i ω|) P := (hi2.add hi3).mono' ((mρ i hi).norm.mul (mW i hi).norm)
    (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (by positivity)]; exact hle ω)
  have hI := integral_mono hint (hi2.add hi3) hle
  simp only [Pi.add_apply] at hI
  rw [integral_add hi2 hi3, integral_div, integral_div, integral_div, integral_const_mul] at hI
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω => sq_nonneg _)] at hlt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω => by positivity)]
  have h1 : (∫ ω, ρ i ω ^ 2 ∂P) / η < ε := by rwa [div_lt_iff₀ hη]
  have h3 : η * ∫ ω, W i ω ^ 2 ∂P ≤ ε := by
    calc
      _ ≤ η * (|K| + 1) := by gcongr; linarith [le_abs_self K]
      _ = ε := by simp only [η]; field_simp
  linarith

variable [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The normalised time integrals of a process with bounded moments have bounded moments. -/
public theorem bddMoments_integral [IsProbabilityMeasure P] {β : ℝ → Ω → E} {T : ℝ} (mβ : Measurable (Function.uncurry β))
    (hβ : BddMoments P (Icc 0 T) β) (hi : ∀ᵐ ω ∂P, IntervalIntegrable (fun s => β s ω) volume 0 T) :
    BddMoments P {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ T} (fun q ω => (q.2 - q.1)⁻¹ • ∫ u in q.1..q.2, β u ω) := by
  intro p
  obtain ⟨K, hK⟩ := hβ p
  refine ⟨K, ?_⟩
  rintro ⟨s, t⟩ ⟨hs, hst, ht⟩
  simp only at hs hst ht ⊢
  have hst' : 0 < t - s := sub_pos.2 hst
  have hsub (u : ℝ) (hu : u ∈ Ioc s t) : u ∈ Icc 0 T := ⟨hs.trans hu.1.le, hu.2.trans ht⟩
  have hmeas : Measurable (Function.uncurry fun (u : ℝ) ω => ‖β u ω‖ ^ p) := mβ.norm.pow_const p
  have hprod : Integrable (Function.uncurry fun (u : ℝ) ω => ‖β u ω‖ ^ p) ((volume.restrict (Ioc s t)).prod P) := by
    rw [integrable_prod_iff hmeas.aestronglyMeasurable]
    refine ⟨(ae_restrict_mem measurableSet_Ioc).mono fun u hu => (hK u (hsub u hu)).1, ?_⟩
    refine (integrable_const K).mono' hmeas.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => ?_)
    have hn (ω : Ω) : ‖Function.uncurry (fun (u : ℝ) ω => ‖β u ω‖ ^ p) (u, ω)‖ = ‖β u ω‖ ^ p := by simp [Function.uncurry]
    simp only [hn]
    rw [Real.norm_of_nonneg (integral_nonneg fun ω => by positivity)]
    exact (hK u (hsub u hu)).2
  have hjensen : ∀ᵐ ω ∂P, ‖(t - s)⁻¹ • ∫ u in s..t, β u ω‖ ^ p ≤ (t - s)⁻¹ * ∫ u in Ioc s t, ‖β u ω‖ ^ p := by
    filter_upwards [hi, hprod.prod_left_ae] with ω hω hω'
    have h1 : IntegrableOn (fun u => ‖β u ω‖) (Ioc s t) := by
      have hT : (0 : ℝ) ≤ T := hs.trans (hst.le.trans ht)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at hω
      exact (hω.mono_set (Ioc_subset_Ioc hs ht)).norm
    have hv : volume.real (Ioc s t) = t - s := by simp [measureReal_def, hst.le]
    have hj := (convexOn_pow p).map_set_average_le (continuous_pow p).continuousOn isClosed_Ici (by simp [hst]) (by simp)
      (ae_of_all _ fun u => norm_nonneg (β u ω)) h1 hω'
    rw [setAverage_eq, setAverage_eq, hv] at hj
    simp only [smul_eq_mul] at hj
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ p) hj
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hst'.le), intervalIntegral.integral_of_le hst.le]
    gcongr
    exact norm_integral_le_integral_norm _
  have hint : Integrable (fun ω => (t - s)⁻¹ * ∫ u in Ioc s t, ‖β u ω‖ ^ p) P := hprod.integral_prod_right.const_mul _
  have hm : AEStronglyMeasurable (fun ω => ‖(t - s)⁻¹ • ∫ u in s..t, β u ω‖ ^ p) P := by
    simp only [intervalIntegral.integral_of_le hst.le]
    exact ((mβ.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc s t))).const_smul (t - s)⁻¹).norm.aestronglyMeasurable.pow p
  have hint' := hint.mono' hm (hjensen.mono fun ω hω => by rwa [Real.norm_of_nonneg (by positivity)])
  refine ⟨hint', (integral_mono_ae hint' hint hjensen).trans ?_⟩
  rw [integral_const_mul, inv_mul_le_iff₀ hst', ← integral_integral_swap hprod]
  calc
    _ ≤ ∫ _ in Ioc s t, K := setIntegral_mono_on hprod.integral_prod_left (integrable_const K) measurableSet_Ioc
      fun u hu => (hK u (hsub u hu)).2
    _ = (t - s) * K := by simp [hst.le]

end Phi44Eps.Proofs.MeanIto
