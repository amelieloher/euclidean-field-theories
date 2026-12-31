module

public import SigmaModel.Proofs.Spin.Source.Leading
public import SigmaModel.Proofs.Bg.Sphere.HarmonicsZonal.ChartTrace
public import SigmaModel.Proofs.Spin.ActionExpansion.Chart

/-!
# The harmonic tangent trace at alignment
L3496–L3498. The ambient normalized harmonic agrees with the polynomial
harmonic on the graph chart, and the radial acceleration of the chart
does not contribute to its second derivative.
-/

public section

namespace SigmaModel.SpinSource

open Bg Filter Set
open scoped Topology

/-- The graph chart trace for the normalized harmonic used by Spin. -/
theorem normalized_chart_trace {n l : ℕ} (hn : 2 ≤ n) (e : Sph n)
    {I : Type*} [Fintype I] (B : OrthonormalBasis I ℝ (SpinTangent e)) :
    (∑ i, iteratedFDeriv ℝ 2 (harmonic l ∘ spinGraphChart e) 0 ![B i, B i]) =
      (-(l : ℝ) * ((l : ℝ) + n - 2)) • harmonic l (e : Amb n) := by
  obtain ⟨P, c, hP⟩ := Harmonics.proof n l hn
  have heq : (harmonic l ∘ spinGraphChart e) =ᶠ[𝓝 0]
      (spinHarmonic P c ∘ spinGraphChart e) := by
    filter_upwards [Metric.ball_mem_nhds (0 : SpinTangent e) (by norm_num : (0 : ℝ) < 1)]
      with z hz
    have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    let q : Sph n := ⟨spinGraphChart e z, SpinActionExpansion.graphChart_mem_sphere e z hz'.le⟩
    change harmonic l (q : Amb n) = spinHarmonic P c (q : Amb n)
    exact ((HarmonicDefs.proof n l P c hP).2 q).symm
  rw [(heq.iteratedFDeriv ℝ 2).eq_of_nhds]
  rw [← (HarmonicDefs.proof n l P c hP).2 e]
  exact HarmonicChartTrace.proof n l hn P c hP e B

/-- For a tangent orthonormal frame, the normalized ambient Hessian has
the same trace, since each chart acceleration is a radial vector. -/
theorem normalized_ambient_tangent_trace {n l : ℕ} (hn : 2 ≤ n) (hl : 1 ≤ l)
    (e : Sph n) {I : Type*} [Fintype I] (B : OrthonormalBasis I ℝ (SpinTangent e)) :
    (∑ i, iteratedFDeriv ℝ 2 (harmonic l) (e : Amb n)
      (fun _ => (B i : Amb n))) =
      (-(l : ℝ) * ((l : ℝ) + n - 2)) • harmonic l (e : Amb n) := by
  have H := normalized_chart_trace (l := l) hn e B
  convert H using 1
  apply Finset.sum_congr rfl
  intro i _
  let u := B i
  let q := fun t : ℝ => spinGraphChart e (t • u)
  let q' := fun t : ℝ => (-t / Real.sqrt (1 - t ^ 2)) • (e : Amb n) + (u : Amb n)
  obtain ⟨h₁, h₂⟩ := HarmonicsZonal.chartRay_derivatives e u (B.orthonormal.norm_eq_one i)
  have hq0 : q 0 = e := by simp [q, spinGraphChart]
  have hq1 : deriv q 0 = (u : Amb n) := by
    have hd : HasDerivAt q (q' 0) 0 := h₁.self_of_nhds
    simpa [q'] using hd.deriv
  have hq2 : iteratedDeriv 2 q 0 = (-1 : ℝ) • (e : Amb n) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd : deriv q =ᶠ[𝓝 0] q' := h₁.mono fun _ h => h.deriv
    rw [hd.deriv_eq]
    simpa only [q', neg_one_smul] using h₂.deriv
  have hq : ContDiffAt ℝ 2 q 0 := by
    have hline : ContDiffAt ℝ 2 (fun t : ℝ => t • u) 0 := by fun_prop
    have hchart : ContDiffAt ℝ 2 (spinGraphChart e) ((0 : ℝ) • u) := by
      simpa only [zero_smul] using HarmonicsZonal.chart_contDiffAt e
    have hcomp : ContDiffAt ℝ 2 (spinGraphChart e ∘ fun t : ℝ => t • u) 0 :=
      hchart.comp 0 hline
    exact hcomp
  have h := (harmonic_radial_acceleration (l := l) hn hl e q hq hq0 u hq1 (-1) hq2).2
  rw [← h]
  have hh : ContDiffAt ℝ 2 (harmonic l ∘ spinGraphChart e) (0 : SpinTangent e) := by
    obtain ⟨P, c, hP⟩ := Harmonics.proof n l hn
    have hs : ContDiffAt ℝ 2 (spinHarmonic P c ∘ spinGraphChart e) (0 : SpinTangent e) :=
      ((Harmonics.harmonic_smooth P c).contDiffAt.of_le (by simp)).comp 0
        (HarmonicsZonal.chart_contDiffAt e)
    refine hs.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : SpinTangent e) (by norm_num : (0 : ℝ) < 1)]
      with z hz
    have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    let q : Sph n := ⟨spinGraphChart e z, SpinActionExpansion.graphChart_mem_sphere e z hz'.le⟩
    exact ((HarmonicDefs.proof n l P c hP).2 q).symm
  let L := fun t : ℝ => t • u
  have hL : ContDiffAt ℝ 2 L 0 := by unfold L; fun_prop
  have hL0 : L 0 = 0 := by simp [L]
  have hL1 : deriv L 0 = u := by
    simpa [L] using ((hasDerivAt_id (0 : ℝ)).smul_const u).deriv
  have hL2 : iteratedDeriv 2 L 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have he : deriv L = fun _ => u := funext fun t => by
      simpa [L] using ((hasDerivAt_id t).smul_const u).deriv
    rw [he, deriv_const]
  have hh' : ContDiffAt ℝ 2 (harmonic l ∘ spinGraphChart e) (L 0) := by rwa [hL0]
  change iteratedDeriv 2 ((harmonic l ∘ spinGraphChart e) ∘ L) 0 = _
  rw [iteratedDeriv_vcomp_two hh' hL, hL0, hL1, hL2, map_zero, add_zero]
  congr 1
  funext j
  fin_cases j <;> rfl

end SigmaModel.SpinSource
