module

public import SigmaModel.Proofs.Spin.Source.Leading
public import SigmaModel.Proofs.Spin.ActionExpansion.Chart
public import SigmaModel.Statements.Spin.Expansion

/-!
# Leading coefficients of the linear harmonic row
L3479–L3482. The row of graph-chart spins has a radial component and
a linear tangent component. The radial acceleration contributes zero
to the derivatives of the normalized harmonic.
-/

public section

namespace SigmaModel.SpinSource

open Bg Filter Set
open scoped Topology

private theorem radial_curve_jets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ → ℝ) (ha : ContDiffAt ℝ 2 a 0) (ha0 : a 0 = 1) (ha1 : HasDerivAt a 0 0)
    (e v : E) :
    let q := fun t : ℝ => a t • e + t • v
    ContDiffAt ℝ 2 q 0 ∧ q 0 = e ∧ deriv q 0 = v ∧
      iteratedDeriv 2 q 0 = iteratedDeriv 2 a 0 • e := by
  intro q
  have hline : ContDiffAt ℝ 2 (fun t : ℝ => t • v) 0 := by fun_prop
  have hleft : ContDiffAt ℝ 2 (fun t : ℝ => a t • e) 0 := ha.smul contDiffAt_const
  refine ⟨hleft.add hline, by simp [q, ha0], ?_, ?_⟩
  · have hd := (ha1.smul_const e).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
    change deriv ((fun t => a t • e) + fun t => t • v) 0 = v
    simpa using hd.deriv
  · rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
    have hder : deriv q =ᶠ[𝓝 0] fun t => deriv a t • e + v := by
      have he : ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ 2 a t := ha.eventually (by norm_num)
      filter_upwards [he] with t ht
      have hd := ((ht.differentiableAt (by norm_num)).hasDerivAt.smul_const e).add
        ((hasDerivAt_id t).smul_const v)
      change deriv ((fun t => a t • e) + fun t => t • v) t = _
      simpa using hd.deriv
    rw [hder.deriv_eq]
    have hda : ContDiffAt ℝ 1 (deriv a) 0 := ha.derivWithin (by norm_num)
    exact (((hda.differentiableAt (by norm_num)).hasDerivAt.smul_const e).add_const v).deriv

/-- The first two chart coefficients depend only on the weighted tangent row. -/
theorem harmonic_jet_first_two {X : Type} [Fintype X] {n l : ℕ}
    (hn : 2 ≤ n) (hl : 1 ≤ l) (e : Sph n) (σ : ℝ) (p : X → ℝ)
    (hp : ∑ x, p x = 1) (z : X × Fin n → ℝ) :
    let v := ∑ x, p x • ((spinChartClip σ (spinChartProject e z x) : SpinTangent e) : Amb n)
    spinHarmonicJet (l := l) e σ p 1 z = fderiv ℝ (harmonic l) (e : Amb n) v ∧
      spinHarmonicJet (l := l) e σ p 2 z =
        (1 / 2 : ℝ) • iteratedFDeriv ℝ 2 (harmonic l) (e : Amb n) (fun _ => v) := by
  classical
  intro v
  let w := fun x => spinChartClip σ (spinChartProject e z x)
  let a := fun t : ℝ => ∑ x, p x * Real.sqrt (1 - t ^ 2 * ‖w x‖ ^ 2)
  let q := fun t : ℝ => a t • (e : Amb n) + t • v
  have ha0 : a 0 = 1 := by simp [a, hp]
  have hroot (x : X) : ContDiffAt ℝ 2 (fun t : ℝ => 1 - t ^ 2 * ‖w x‖ ^ 2) 0 := by
    fun_prop
  have ha : ContDiffAt ℝ 2 a 0 := by
    refine ContDiffAt.sum fun x _ => ?_
    exact contDiffAt_const.mul ((hroot x).sqrt (by norm_num))
  have ha1 : HasDerivAt a 0 0 := by
    have H (x : X) : HasDerivAt (fun t : ℝ => 1 - t ^ 2 * ‖w x‖ ^ 2) 0 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖w x‖ ^ 2)).const_sub 1
    have H' (x : X) : HasDerivAt
        (fun t : ℝ => p x * Real.sqrt (1 - t ^ 2 * ‖w x‖ ^ 2)) 0 0 := by
      simpa using ((H x).sqrt (by norm_num)).const_mul (p x)
    simpa only [a, Finset.sum_const_zero] using
      (HasDerivAt.fun_sum (u := Finset.univ) fun x _ => H' x)
  obtain ⟨hq, hq0, hq1, hq2⟩ := radial_curve_jets a ha ha0 ha1 (e : Amb n) v
  change ContDiffAt ℝ 2 q 0 at hq
  change q 0 = (e : Amb n) at hq0
  change deriv q 0 = v at hq1
  change iteratedDeriv 2 q 0 = iteratedDeriv 2 a 0 • (e : Amb n) at hq2
  have hevent : ∀ᶠ t : ℝ in 𝓝 0, ∀ x, ‖t • w x‖ < 1 :=
    eventually_all.mpr fun x =>
      (show Continuous fun t : ℝ => ‖t • w x‖ by fun_prop).continuousAt.eventually_lt
        continuousAt_const (by simp)
  have hmean : (fun t : ℝ => ∑ x, p x • (spinChartReadAmbient e t σ z x : Amb n)) =ᶠ[𝓝 0]
      q := by
    filter_upwards [hevent] with t ht
    have hread (x : X) : (spinChartReadAmbient e t σ z x : Amb n) =
        Real.sqrt (1 - t ^ 2 * ‖w x‖ ^ 2) • (e : Amb n) + t • (w x : Amb n) := by
      unfold spinChartReadAmbient spinChartPoint
      dsimp only
      change (↑(if h : spinGraphChart e (t • w x) ∈ Metric.sphere 0 1 then
          (⟨_, h⟩ : Sph n) else e) : Amb n) = _
      rw [dite_eq_left (SpinActionExpansion.graphChart_mem_sphere e (t • w x) (ht x).le)]
      simp [spinGraphChart, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp_rw [hread, smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul]
    change _ = a t • (e : Amb n) + t • v
    congr 1
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp [w, smul_smul, mul_comm]
  have hsel : ∀ᶠ t : ℝ in 𝓝 0, 3 / 4 ≤ ‖q t‖ := by
    have hh : (3 / 4 : ℝ) < ‖q 0‖ := by rw [hq0]; norm_num
    exact ((continuousAt_const.eventually_lt hq.continuousAt.norm hh)).mono fun _ h => h.le
  have htest : (fun t : ℝ => spinLinear (n := n) l p
      (fun x => spinChartReadAmbient e t σ z x)) =ᶠ[𝓝 0] harmonic l ∘ q := by
    filter_upwards [hmean, hsel] with t hm hs
    unfold spinLinear
    rw [hm]
    change selector ‖q t‖ • harmonic l (q t) = harmonic l (q t)
    rw [SelectorFlatDeriv.proof.2.2.2.1 _ hs, one_smul]
  have H := harmonic_radial_acceleration (l := l) hn hl e q hq hq0 v hq1
    (iteratedDeriv 2 a 0) hq2
  constructor
  · unfold spinHarmonicJet
    rw [htest.iteratedDeriv_eq, iteratedDeriv_one, H.1]
    simp
  · unfold spinHarmonicJet
    rw [htest.iteratedDeriv_eq, H.2]
    norm_num

end SigmaModel.SpinSource
