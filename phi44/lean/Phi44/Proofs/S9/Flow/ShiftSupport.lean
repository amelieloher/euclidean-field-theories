module

public import Phi44.Defs.Fnd.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Analysis.Normed.Lp.lpSpace
import Phi44.Proofs.S9.Flow.GaussianShift
import Phi44.Proofs.S9.Flow.WeightedField
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Support of a weak limit with independent last-level noise

A shift in a single periodic noise coordinate has a dimension-free
probability cost. Passing this comparison to the limit makes the
support invariant under each finitely supported shift. These shifts
are dense in the weighted field space.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace Phi44.Proofs

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- At the limit, the support is invariant under any limit of physical
shifts obtained by translating one standard Gaussian coordinate. -/
public theorem criticalFlow_noiseSupport_shift {Y X : ℕ → Type*}
    [∀ n, Fintype (Y n)] [∀ n, DecidableEq (Y n)] [∀ n, MeasurableSpace (X n)]
    {η : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (η n)]
    {F : ∀ n, X n × (Y n → ℝ) → E} (hF : ∀ n, Measurable (F n))
    {μ : ℕ → ProbabilityMeasure E} {ξ : ProbabilityMeasure E}
    (hμ : Tendsto μ atTop (𝓝 ξ))
    (hmap : ∀ n, (μ n : Measure E) = ((η n).prod (stdGaussianField (Y n))).map (F n))
    {v : ℕ → E} {u : E} (hv : Tendsto v atTop (𝓝 u)) (j : ∀ n, Y n) (d : ℝ)
    (hshift : ∀ n x z, F n (x, z + Pi.single (j n) d) = F n (x, z) + v n)
    {x : E} (hx : x ∈ (ξ : Measure E).support) : x + u ∈ (ξ : Measure E).support := by
  refine Metric.nhds_basis_ball.mem_measureSupport.mpr fun ε hε => ?_
  let U := Metric.ball x (ε / 4)
  let V := Metric.closedBall (x + u) (ε / 2)
  have hU₀ := Metric.nhds_basis_ball.mem_measureSupport.mp hx (ε / 4) (by positivity)
  have hOp : IsOpen U := Metric.isOpen_ball
  have hCl : IsClosed V := Metric.isClosed_closedBall
  let L := (ξ : Measure E) U
  have hL : 0 < L := hU₀
  have hLtop : L ≠ ∞ := (measure_lt_top _ _).ne
  let δ := ENNReal.ofReal (L.toReal / 4)
  have hδr : 0 < L.toReal / 4 := div_pos (ENNReal.toReal_pos hL.ne' hLtop) (by norm_num)
  have hδ : 0 < δ := ENNReal.ofReal_pos.mpr hδr
  have hδL : δ + δ < L := by
    change ENNReal.ofReal (L.toReal / 4) + ENNReal.ofReal (L.toReal / 4) < L
    rw [← ENNReal.ofReal_add hδr.le hδr.le]
    exact ((ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hL.ne' hLtop)).mpr
      (by linarith)).trans_le (ENNReal.ofReal_toReal hLtop).le
  obtain ⟨R, hR⟩ := criticalFlow_noiseTail hδ
  let c := ENNReal.ofReal (Real.exp (-(|d| * R + d ^ 2 / 2)))
  have hc : 0 < c := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hUn : ∀ᶠ n in atTop, δ + δ < (μ n : Measure E) U :=
    eventually_lt_of_lt_liminf (hδL.trans_le
      (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hOp))
  have hVn : ∀ᶠ n in atTop, c * δ ≤ (μ n : Measure E) V := by
    filter_upwards [hUn, Metric.tendsto_nhds.mp hv (ε / 4) (by positivity)] with n hUn hn
    let P := (η n).prod (stdGaussianField (Y n))
    let S := (F n) ⁻¹' U
    let G := {p : X n × (Y n → ℝ) | |p.2 (j n)| ≤ R}
    have hj : Measurable (fun z : Y n → ℝ => |z (j n)|) :=
      (continuous_abs.comp (continuous_apply (j n))).measurable
    have hG : MeasurableSet G := (hj.comp measurable_snd) measurableSet_Iic
    have hP (z : Set E) (hz : MeasurableSet z) : (μ n : Measure E) z = P ((F n) ⁻¹' z) := by
      rw [hmap n, Measure.map_apply (hF n) hz]
    have hS : δ + δ < P S := (hP U hOp.measurableSet) ▸ hUn
    have hbad : P Gᶜ < δ := by
      have he : Gᶜ = (univ : Set (X n)) ×ˢ {z | R < |z (j n)|} := by
        ext p
        simp only [G, mem_compl_iff, mem_ofPred_eq, not_le, mem_prod, mem_univ, true_and]
      rw [he, Measure.prod_prod, measure_univ, one_mul]
      exact hR (j n)
    have hGood : δ ≤ P (S ∩ G) := by
      by_contra! h
      have he := measure_inter_add_sdiff (μ := P) S hG
      have hh := add_le_add h.le ((measure_mono (sdiff_subset_compl S G)).trans hbad.le)
      exact hS.not_ge (he ▸ hh)
    have hUV (y : X n) (z : Y n → ℝ) (hz : F n (y, z) ∈ U) :
        F n (y, z + Pi.single (j n) d) ∈ V := by
      rw [hshift n y z]
      apply Metric.mem_closedBall.mpr
      refine (dist_triangle _ (x + v n) _).trans ?_
      have he₁ : dist (F n (y, z) + v n) (x + v n) = dist (F n (y, z)) x := by
        simp only [dist_eq_norm, add_sub_add_right_eq_sub]
      have he₂ : dist (x + v n) (x + u) = dist (v n) u := by
        simp only [dist_eq_norm, add_sub_add_left_eq_sub]
      rw [he₁, he₂]
      exact le_of_lt (by linarith only [Metric.mem_ball.mp hz, hn])
    rw [hP V hCl.measurableSet]
    exact (mul_le_mul' le_rfl hGood).trans
      (criticalFlow_noiseTranslate (hF n) (j n) d R hOp.measurableSet hCl.measurableSet hUV)
  have hV : c * δ ≤ (ξ : Measure E) V :=
    (le_limsup_of_le
      (h := fun _ hz => by obtain ⟨n, hn⟩ := (hz.and hVn).exists; exact hn.2.trans hn.1)).trans
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ hCl)
  have hsub : V ⊆ Metric.ball (x + u) ε :=
    Metric.closedBall_subset_ball (by linarith)
  exact (ENNReal.mul_pos hc.ne' hδ.ne').trans_le (hV.trans (measure_mono hsub))

/-- A probability law on real ℓ¹ has full support if its support is
closed under addition of every single-coordinate field. -/
public theorem criticalFlow_support_of_singleShifts {ι : Type*} [Countable ι] [DecidableEq ι]
    [MeasurableSpace (lp (fun _ : ι => ℝ) 1)] [BorelSpace (lp (fun _ : ι => ℝ) 1)]
    (μ : ProbabilityMeasure (lp (fun _ : ι => ℝ) 1))
    (h : ∀ (x : lp (fun _ : ι => ℝ) 1), x ∈ (μ : Measure (lp (fun _ : ι => ℝ) 1)).support →
      ∀ (i : ι) (d : ℝ), x + lp.single 1 i d ∈ (μ : Measure (lp (fun _ : ι => ℝ) 1)).support) :
    (μ : Measure (lp (fun _ : ι => ℝ) 1)).IsOpenPosMeasure := by
  classical
  let : SeparableSpace (lp (fun _ : ι => ℝ) 1) := criticalFlow_separableField
  let : SecondCountableTopology (lp (fun _ : ι => ℝ) 1) := UniformSpace.secondCountable_of_separable _
  obtain ⟨x, hx⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero (μ := (μ : Measure (lp (fun _ : ι => ℝ) 1))))
  have hy (y : lp (fun _ : ι => ℝ) 1) : y ∈ (μ : Measure (lp (fun _ : ι => ℝ) 1)).support := by
    have hn (s : Finset ι) : x + ∑ i ∈ s, lp.single 1 i ((y - x) i) ∈ (μ : Measure (lp (fun _ : ι => ℝ) 1)).support := by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty, add_zero] using hx
      | insert i s hi hh =>
        rw [Finset.sum_insert hi, add_comm (lp.single _ _ _) _, ← add_assoc]
        exact h _ hh i _
    have ht := lp.hasSum_single (show (1 : ℝ≥0∞) ≠ ⊤ from ENNReal.one_ne_top) (y - x)
    have ht' : Tendsto (fun s : Finset ι => x + ∑ i ∈ s, lp.single 1 i ((y - x) i)) atTop (𝓝 y) := by
      have he : x + (y - x) = y := by abel
      have hh := (tendsto_const_nhds (x := x)).add ht
      rwa [he] at hh
    exact Measure.isClosed_support.mem_of_tendsto ht' (.of_forall hn)
  exact ⟨fun U hU hne => by
    obtain ⟨y, hyU⟩ := hne
    exact ((Measure.mem_support_iff_forall y).mp (hy y) U (hU.mem_nhds hyU)).ne'⟩

end Phi44.Proofs
