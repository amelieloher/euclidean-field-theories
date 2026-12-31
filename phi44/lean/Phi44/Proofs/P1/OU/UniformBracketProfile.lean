module

public import Phi44.Proofs.P1.OU.BackwardHeatBracketModulus
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniform convergence of the bracket error on a time slab

The real bracket modulus and continuity of the deterministic variance
density upgrade the pointwise volume-then-scale limit to a uniform
one on every closed piece of the heat profile.
-/

open Filter MeasureTheory Set Topology

namespace Phi44.Proofs

private theorem ou_bracket_error_osc_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U V : Ω → ℝ} (hU : Integrable U μ) (hV : Integrable V μ) (d e : ℝ) :
    dist (∫ x, |U x - d| ∂μ) (∫ x, |V x - e| ∂μ) ≤
      (∫ x, |U x - V x| ∂μ) + dist d e := by
  let f := fun x => |U x - d|
  let g := fun x => |V x - e|
  have hf : Integrable f μ := (hU.sub (integrable_const d)).abs
  have hg : Integrable g μ := (hV.sub (integrable_const e)).abs
  have hUV : Integrable (fun x => |U x - V x|) μ := (hU.sub hV).abs
  have h := norm_integral_le_integral_norm (fun x => f x - g x) (μ := μ)
  rw [Real.dist_eq]
  change |(∫ x, f x ∂μ) - (∫ x, g x ∂μ)| ≤ _
  rw [← integral_sub hf hg]
  refine h.trans ((integral_mono (hf.sub hg).norm ((hUV.add (integrable_const |d - e|))) fun x => ?_).trans_eq ?_)
  · change ‖|U x - d| - |V x - e|‖ ≤ |U x - V x| + |d - e|
    rw [Real.norm_eq_abs]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans (by
      rw [show (U x - d) - (V x - e) = (U x - V x) + (e - d) by ring, abs_sub_comm d e]
      exact abs_add_le _ _)
  · have he := integral_add hUV (integrable_const (μ := μ) |d - e|)
    have hm : μ.real univ = 1 := by simp [measureReal_def]
    change (∫ x, |U x - V x| + |d - e| ∂μ) = _
    simpa only [integral_const, hm, smul_eq_mul, one_mul, Real.dist_eq] using he

/-- Uniform bracket convergence follows from a pointwise convergence
and a uniform Lipschitz constant for the random bracket paths in L¹. -/
public theorem ou_uniform_real_bracket_profile
    {ι κ : Type*} {l : Filter ι} {m : Filter κ} {a b : ℝ}
    {Ω : κ → Type*} [∀ j, MeasurableSpace (Ω j)] (μ : ∀ j, Measure (Ω j))
    [∀ j, IsProbabilityMeasure (μ j)] (B : ι → (j : κ) → ℝ → Ω j → ℝ)
    (D : ℝ → ℝ) (hD : ContinuousOn D (Icc a b))
    (hB : ∀ᶠ i in l, ∀ᶠ j in m, ∀ s ∈ Icc a b, Integrable (B i j s) (μ j))
    {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ᶠ i in l, ∀ᶠ j in m, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      (∫ x, |B i j s x - B i j t x| ∂μ j) ≤ C * |s - t|)
    (hLim : ∀ s ∈ Icc a b, ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ᶠ j in m,
      (∫ x, |B i j s x - D s| ∂μ j) < ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ᶠ j in m, ∀ s ∈ Icc a b,
      (∫ x, |B i j s x - D s| ∂μ j) < ε := by
  let S := Icc a b
  let F := fun i j s => ∫ x, |B i j s x - D s| ∂μ j
  have hF (i : ι) (j : κ) (s : ℝ) : 0 ≤ F i j s :=
    integral_nonneg fun _ => abs_nonneg _
  have hPoint (s : ℝ) (hs : s ∈ S) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in l, ∀ᶠ j in m, dist (F i j s) 0 < ε := by
    refine (hLim s hs ε hε).mono fun i hi => hi.mono fun j hj => ?_
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (hF i j s)] using hj
  have hOsc (ε : ℝ) (hε : 0 < ε) :
      ∃ δ > 0, ∀ᶠ i in l, ∀ᶠ j in m, ∀ s ∈ S, ∀ t ∈ S,
        dist s t < δ → dist (F i j s) (F i j t) < ε := by
    obtain ⟨r, hr, hR⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hD) (ε / 2) (half_pos hε)
    let δ := min r (ε / (2 * (C + 1)))
    refine ⟨δ, lt_min hr (div_pos hε (by positivity)), ?_⟩
    filter_upwards [hB, hLip] with i hi hli
    filter_upwards [hi, hli] with j hj hlj s hs t ht hst
    have h₁ := ou_bracket_error_osc_le (hj s hs) (hj t ht) (D s) (D t)
    have h₂ := (hlj s hs t ht).trans (show C * |s - t| ≤ ε / 2 from by
      have hh := (hst.trans_le (min_le_right _ _)).le
      rw [Real.dist_eq, le_div_iff₀ (by positivity : 0 < 2 * (C + 1))] at hh
      nlinarith only [hh, abs_nonneg (s - t)])
    exact (h₁.trans_lt (add_lt_add_of_le_of_lt h₂
      (hR s hs t ht (hst.trans_le (min_le_left _ _))))).trans_eq (add_halves ε)
  have he := ou_two_limits_uniform_on_compact isCompact_Icc F (fun _ => 0)
    continuousOn_const hPoint hOsc
  intro ε hε
  refine (he ε hε).mono fun i hi => hi.mono fun j hj s hs => ?_
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (hF i j s)] using hj s hs

end Phi44.Proofs
