module

public import KPZ.Proofs.SHF.StrongLimits.Convex
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Random convex fields: convergence at each point gives local uniform convergence

Source: the proof of Lemma 7.3(i), `paper-shf/sections/07-polymer.tex:144`: "So the logarithms
converge in probability at each point. ... finite convex functions that converge on a dense set
converge uniformly on compact sets [Rockafellar, Theorem 10.8]. So the convergence in probability
holds in `C(ℝ⁴)`."

`tendsto_measure_sup_ge`: let `H j`, `H` be random fields on `ℝ² × ℝ²` and `q` a deterministic
function with `H j (·) ω + q` and `H (·) ω + q` convex for every `ω`, and `H w` measurable. If
`H j w → H w` in probability at every point `w`, then
`P[∃ w, |w| ≤ M + 1, |H j w - H w| ≥ ε] → 0` for every `M` and `ε > 0`. The proof is the
quantitative form of Rockafellar's theorem (`StrongLimits/Convex.lean`): a finite net, and the
Lipschitz constants controlled at finitely many points.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace KPZ.SHF.StrongLimitsProof

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

/-- A measurable real random variable exceeds large levels with small probability. -/
public theorem exists_measure_ge_le {f : Ω → ℝ} (hf : Measurable f) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ P {ω | K ≤ f ω} ≤ δ := by
  have hlim : Tendsto (fun n : ℕ => P {ω | (n : ℝ) + 1 ≤ f ω}) atTop
      (𝓝 (P (⋂ n : ℕ, {ω | (n : ℝ) + 1 ≤ f ω}))) :=
    tendsto_measure_iInter_atTop (fun n => (measurableSet_le measurable_const hf).nullMeasurableSet)
      (fun m n hmn ω (hω : (n : ℝ) + 1 ≤ f ω) => by
        change (m : ℝ) + 1 ≤ f ω
        have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
        linarith)
      ⟨0, measure_ne_top _ _⟩
  have hempty : (⋂ n : ℕ, {ω | (n : ℝ) + 1 ≤ f ω}) = ∅ := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_le]
    obtain ⟨n, hn⟩ := exists_nat_gt (f ω)
    exact ⟨n, by linarith⟩
  rw [hempty, measure_empty] at hlim
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.1 hlim δ hδ).exists
  exact ⟨(n : ℝ) + 1, by positivity, hn⟩

variable {H : ℕ → Plane × Plane → Ω → ℝ} {H₀ : Plane × Plane → Ω → ℝ} {q : Plane × Plane → ℝ}

/-- **Local uniform convergence in probability of random convex fields.** -/
public theorem tendsto_measure_sup_ge
    (hconv : ∀ j ω, ConvexOn ℝ univ fun w => H j w ω + q w)
    (hconv₀ : ∀ ω, ConvexOn ℝ univ fun w => H₀ w ω + q w)
    (hmeas : ∀ w, Measurable (H₀ w))
    (hpt : ∀ w, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun j => P {ω | ε ≤ |H j w ω - H₀ w ω|}) atTop (𝓝 0))
    (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun j => P {ω | ∃ w : Plane × Plane, ‖w‖ ≤ (M : ℝ) + 1 ∧
      ε ≤ |H j w ω - H₀ w ω|}) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
  -- the Lipschitz constant of the limit
  set V := cubeVertices (M + 3)
  let Λ : Ω → ℝ := fun ω => convexLip M fun w => H₀ w ω + q w
  have hΛm : Measurable Λ := by
    simp only [Λ, convexLip]
    refine Measurable.const_mul (Measurable.add (Measurable.const_mul ?_ _) ?_) _
    · exact continuous_abs.measurable.comp ((hmeas 0).add_const _)
    · exact Finset.measurable_sum _ fun m _ => continuous_abs.measurable.comp ((hmeas _).add_const _)
  obtain ⟨K, hK, hKδ⟩ := exists_measure_ge_le (P := P) hΛm (ENNReal.half_pos hδ.ne')
  -- the tolerances
  set c : ℝ := 2 * (2 + V.card)
  have hc : 0 < c := by positivity
  set ε' : ℝ := min (ε / 2) (1 / c)
  have hε' : 0 < ε' := lt_min (half_pos hε) (by positivity)
  set r : ℝ := ε / (2 * (2 * K + 1))
  have hr : 0 < r := by positivity
  obtain ⟨N, hNb, hNnet⟩ := exists_net M hr
  -- the finite set of points
  let S : Finset (Plane × Plane) := insert 0 (N ∪ V.image gridPoint)
  have hsum : Tendsto (fun j => ∑ n ∈ S, P {ω | ε' ≤ |H j n ω - H₀ n ω|}) atTop (𝓝 0) := by
    rw [show (0 : ℝ≥0∞) = ∑ _n ∈ S, 0 by simp]
    exact tendsto_finsetSum _ fun n _ => hpt n ε' hε'
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hsum) _ (ENNReal.half_pos hδ.ne')] with j hj
  -- the inclusion of the bad event
  have hsub : {ω | ∃ w : Plane × Plane, ‖w‖ ≤ (M : ℝ) + 1 ∧ ε ≤ |H j w ω - H₀ w ω|} ⊆
      {ω | K ≤ Λ ω} ∪ ⋃ n ∈ S, {ω | ε' ≤ |H j n ω - H₀ n ω|} := by
    rintro ω ⟨w, hw, hbad⟩
    by_contra hω
    simp only [mem_union, mem_ofPred_eq, mem_iUnion, not_or, not_exists, not_le] at hω
    obtain ⟨hΛ, hS⟩ := hω
    have hS' : ∀ n ∈ S, |H j n ω - H₀ n ω| < ε' := fun n hn => hS n hn
    obtain ⟨n, hnN, hwn⟩ := hNnet w hw
    let Fj : Plane × Plane → ℝ := fun w => H j w ω + q w
    let F₀ : Plane × Plane → ℝ := fun w => H₀ w ω + q w
    have hdiff : ∀ w, Fj w - F₀ w = H j w ω - H₀ w ω := fun w => by simp only [Fj, F₀]; ring
    have hnet : |H j w ω - H₀ w ω| ≤ |H j n ω - H₀ n ω| +
        (convexLip M Fj + convexLip M F₀) * dist w n := by
      have := abs_sub_le_net (hconv j ω) (hconv₀ ω) M hw (hNb n hnN)
      rwa [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub] at this
    have hlip := convexLip_le (F := Fj) (G := F₀) M
    simp only [hdiff] at hlip
    have h0 : |H j 0 ω - H₀ 0 ω| < ε' := hS' 0 (Finset.mem_insert_self _ _)
    have hV : ∑ m ∈ V, |H j (gridPoint m) ω - H₀ (gridPoint m) ω| ≤ V.card * ε' := by
      have : ∀ m ∈ V, |H j (gridPoint m) ω - H₀ (gridPoint m) ω| ≤ ε' := fun m hm =>
        (hS' _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ hm)))).le
      simpa using Finset.sum_le_sum this
    have hn : |H j n ω - H₀ n ω| < ε' :=
      hS' n (Finset.mem_insert_of_mem (Finset.mem_union_left _ hnN))
    have hcε : c * ε' ≤ 1 := by
      have := min_le_right (ε / 2) (1 / c)
      calc c * ε' ≤ c * (1 / c) := mul_le_mul_of_nonneg_left this hc.le
        _ = 1 := by field_simp
    have hLj : convexLip M Fj ≤ Λ ω + 1 := by
      change convexLip M Fj ≤ convexLip M F₀ + 1
      have : 2 * (2 * |H j 0 ω - H₀ 0 ω| +
          ∑ m ∈ cubeVertices (M + 3), |H j (gridPoint m) ω - H₀ (gridPoint m) ω|) ≤ c * ε' := by
        simp only [c]
        nlinarith
      linarith
    have hL : convexLip M Fj + convexLip M F₀ ≤ 2 * K + 1 := by
      change convexLip M Fj + Λ ω ≤ 2 * K + 1
      linarith
    have hdist : (convexLip M Fj + convexLip M F₀) * dist w n ≤ (2 * K + 1) * r :=
      mul_le_mul hL hwn.le dist_nonneg (by positivity)
    have hr2 : (2 * K + 1) * r = ε / 2 := by
      simp only [r]
      field_simp
    have hε2 : ε' ≤ ε / 2 := min_le_left _ _
    linarith
  calc P {ω | ∃ w : Plane × Plane, ‖w‖ ≤ (M : ℝ) + 1 ∧ ε ≤ |H j w ω - H₀ w ω|}
      ≤ P ({ω | K ≤ Λ ω} ∪ ⋃ n ∈ S, {ω | ε' ≤ |H j n ω - H₀ n ω|}) := measure_mono hsub
    _ ≤ P {ω | K ≤ Λ ω} + ∑ n ∈ S, P {ω | ε' ≤ |H j n ω - H₀ n ω|} :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _))
    _ ≤ δ / 2 + δ / 2 := add_le_add hKδ hj
    _ = δ := ENNReal.add_halves δ

end KPZ.SHF.StrongLimitsProof
