module

public import Phi44.Proofs.S9.Extremal.Order
public import Phi44.Proofs.S9.Extremal.Pressure
import Mathlib.Analysis.Convex.Deriv

/-! A torus subsequence bounds the right derivative from above by the plus mean,
as in phi44.tex line 2791. -/

open Filter MeasureTheory Set
open scoped Topology

namespace Phi44.Proofs.Extremal

/-- Positive secants converge to the right derivative along the reciprocal sequence. -/
public theorem reciprocal_secant_limit {f : ℝ → ℝ} {a : ℝ}
    (h : HasDerivWithinAt f a (Ioi 0) 0) :
    Tendsto (fun n : ℕ => (f ((n + 1 : ℝ)⁻¹) - f 0) / ((n + 1 : ℝ)⁻¹))
      atTop (𝓝 a) := by
  have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ht' : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[Ioi 0] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun _ => inv_pos.mpr (by positivity)⟩
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))).mp h
  have hh := hs.comp ht'
  refine hh.congr fun n => ?_
  change slope f 0 ((n + 1 : ℝ)⁻¹) = _
  rw [slope_def_field, sub_zero]

private theorem mean_torus_law {N : ℕ} [NeZero N] (g m h : ℝ) :
    (∫ φ, φ 0 ∂torusLaw N (torusGibbsField N m g h)) =
      ∫ φ, φ 0 ∂torusGibbsField N m g h := by
  have he : Measurable (periodize N) :=
    Measurable.of_eval fun x => measurable_pi_apply (fun k => ((x k : ℤ) : ZMod N))
  rw [torusLaw, integral_map he.aemeasurable (measurable_pi_apply (0 : Site)).aestronglyMeasurable]
  have hzero : (fun k : Fin 4 => (((0 : Site) k : ℤ) : ZMod N)) = 0 := by
    funext k
    simp
  simp only [periodize, hzero]

/-- At small positive fields, torus means dominate secants from zero. A
diagonal sequence and Lemma 9.1 give the lower bound on the plus mean. -/
public theorem lower_slope_bound (hm : GibbsMoments.Stmt) (hp : PressureLimit.Stmt)
    (hd : DataGibbsIsProbability.Stmt) {g : ℝ} (hg : 0 < g) {m : ℝ}
    {μ : Measure Field} (hμ : IsLargestTemperedGibbs g m μ)
    (hi : Integrable (fun φ => φ 0) μ) {a : ℝ}
    (ha : HasDerivWithinAt (pressure g m) a (Ioi 0) 0) :
    a ≤ ∫ φ, φ 0 ∂μ := by
  let h (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hh (n : ℕ) : 0 < h n := inv_pos.mpr (by change 0 < (n : ℝ) + 1; positivity)
  have hhlim : Tendsto h atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let d (n : ℕ) := (pressure g m (h n) - pressure g m 0) / h n
  have hdlim : Tendsto d atTop (𝓝 a) := reciprocal_secant_limit ha
  have hchoose (n : ℕ) : ∃ N : ℕ, n ≤ N ∧
      d n - h n ≤ (torusPressure (N + 1) m g (h n) - torusPressure (N + 1) m g 0) / h n := by
    have H : Tendsto
        (fun N : ℕ => (torusPressure (N + 1) m g (h n) - torusPressure (N + 1) m g 0) / h n)
        atTop (𝓝 (d n)) :=
      (((hp g hg m (h n)).2.2.1).sub (hp g hg m 0).2.2.1).div_const _
    have hl : d n - h n < d n := sub_lt_self _ (hh n)
    exact ((eventually_ge_atTop n).and (H.eventually (Ioi_mem_nhds hl))).exists.imp
      (fun N hN => ⟨hN.1, hN.2.le⟩)
  choose N hN happrox using hchoose
  have hNlim : Tendsto N atTop atTop :=
    tendsto_atTop_mono hN tendsto_id
  obtain ⟨_, _, _, _, htor⟩ := hm g hg ∅ isCompact_empty
  obtain ⟨s, ν, hs, hν, hc⟩ :=
    htor m 0 (fun _ => m) h N hNlim tendsto_const_nhds hhlim
  have hc' := coordinate_convergence hc 0
  have hineq (k : ℕ) : d (s k) - h (s k) ≤
      ∫ φ, φ 0 ∂torusLaw (N (s k) + 1) (torusGibbsField (N (s k) + 1) m g (h (s k))) := by
    rw [mean_torus_law]
    refine (happrox (s k)).trans ?_
    apply (div_le_iff₀ (hh _)).mpr
    have H := torus_pressure_support hd hg m (h (s k)) 0 (N := N (s k) + 1)
    rw [zero_sub, neg_mul] at H
    linarith only [H]
  have hlim := ((hdlim.sub hhlim).comp hs.tendsto_atTop)
  rw [sub_zero] at hlim
  exact (le_of_tendsto_of_tendsto hlim hc'.2 (Eventually.of_forall hineq)).trans
    (coordinate_order (hμ.2 ν hν) 0 hc'.1 hi)

end Phi44.Proofs.Extremal
