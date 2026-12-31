module

public import SigmaModel.Proofs.Spin.SameAncestor.Sharp
public import SigmaModel.Proofs.Spin.Linear.Selected
public import SigmaModel.Proofs.Spin.Linear.Row
public import SigmaModel.Defs.Spin.Prediction
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! L3729–L3736. Lipschitz moments of mass-restored harmonic companions. -/

public section

namespace SigmaModel.SpinSameAncestor

open MeasureTheory ObsTrace SpinLinearBounds
open scoped ENNReal NNReal

/-- Weighted Minkowski for a finite family of strongly measurable tests. -/
theorem spinLpLe_sum {Ω E I : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure Ω) {p : ℝ≥0} (hp : 1 ≤ p) (s : Finset I)
    (a : I → ℝ) (f : I → Ω → E) (C : I → ℝ)
    (hC : ∀ i ∈ s, 0 ≤ C i) (hf : ∀ i ∈ s, SpinLpLe μ p (f i) (C i)) :
    SpinLpLe μ p (fun z => ∑ i ∈ s, a i • f i z) (∑ i ∈ s, |a i| * C i) := by
  have he : (fun z => ∑ i ∈ s, a i • f i z) = ∑ i ∈ s, a i • f i := by
    funext z
    simp only [Finset.sum_apply, Pi.smul_apply]
  rw [he]
  refine ⟨Finset.stronglyMeasurable_sum _ fun i hi => (hf i hi).1.const_smul _, ?_⟩
  refine (eLpNorm_sum_le (by exact_mod_cast hp)).trans ?_
  calc
    _ ≤ ∑ i ∈ s, ENNReal.ofReal (|a i| * C i) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs,
        ENNReal.ofReal_mul (abs_nonneg _)]
      exact mul_le_mul_right (hf i hi).2 _
    _ = _ := (ENNReal.ofReal_sum_of_nonneg (fun i hi =>
      mul_nonneg (abs_nonneg _) (hC i hi))).symm

/-- A first absolute moment is bounded by the cubic exponential row sum. -/
theorem sharp_difference_moment {S : Finset Lattice} (o : S) (r : ℝ) {c B : ℝ}
    (hc : 0 ≤ c) {p q : Lattice → ℝ} (hp : HasSum p 1) (hq : HasSum q 1)
    (h : StarLe c o.1 (fun z => p z - q z) B) :
    (∑ y : S, |spinSharp o r p y - spinSharp o r q y| * euclNorm (y.1 - o.1)) ≤
      2*B := by
  refine (Finset.sum_le_sum (fun y _ => ?_)).trans (sharp_sub_weight o r hc hp hq h)
  have hd : 0 ≤ euclNorm (y.1-o.1) := Real.sqrt_nonneg _
  have hw : euclNorm (y.1-o.1) ≤ weight c (euclNorm (y.1-o.1)) := by
    unfold weight
    have h₁ : euclNorm (y.1-o.1) ≤ (1 + euclNorm (y.1-o.1))^3 := by
      nlinarith [mul_nonneg hd (sq_nonneg (euclNorm (y.1-o.1))),
        sq_nonneg (euclNorm (y.1-o.1))]
    exact h₁.trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (mul_nonneg hc hd)))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hw (abs_nonneg _)

private theorem row_chord_sum {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    {S : Finset Lattice} (o : S) (μ : Measure Ω) (q : Ω → Config S n)
    {p : ℝ≥0} (hp : 1 ≤ p) (a : S → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hch : ∀ y : S, SpinLpLe μ p (fun z => (q z y : Amb n) - q z o)
      (M * euclNorm (y.1-o.1))) :
    SpinLpLe μ p (fun z => ∑ y : S, a y • ((q z y : Amb n) - q z o))
      (M * ∑ y : S, |a y| * euclNorm (y.1-o.1)) := by
  have h := spinLpLe_sum μ hp Finset.univ a (fun y z => (q z y : Amb n) - q z o)
    (fun y => M * euclNorm (y.1-o.1)) (fun y _ => mul_nonneg hM (Real.sqrt_nonneg _))
    (fun y _ => hch y)
  convert h using 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun y _ => by ring)

private theorem selected_difference {n l : ℕ} (hn : 2 ≤ n)
    {S : Finset Lattice} (o : S) {r c B K : ℝ} (hc : 0 < c) (_hB : 0 ≤ B)
    {p q : Lattice → ℝ} (hp : HasSum p 1) (hq : HasSum q 1)
    (hpB : StarLe c o.1 p B) (hqB : StarLe c o.1 q B)
    (hK : ∀ z : Amb n, ‖z‖ ≤ 1+2*B → ‖fderiv ℝ (selectedHarmonic l) z‖ ≤ K)
    (v : Config S n) :
    ‖spinLinear l (spinSharp o r p) (Bg.ambientConfig v) -
      spinLinear l (spinSharp o r q) (Bg.ambientConfig v)‖ ≤
      K * ‖∑ y : S, (spinSharp o r p y-spinSharp o r q y) •
        ((v y : Amb n) - v o)‖ := by
  let P := ∑ y : S, spinSharp o r p y • (v y : Amb n)
  let Q := ∑ y : S, spinSharp o r q y • (v y : Amb n)
  have hP : P ∈ Metric.closedBall (0 : Amb n) (1+2*B) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (norm_sum_le _ _).trans ?_
    simpa [norm_smul, Real.norm_eq_abs] using sharp_abs (r := r) o hc hpB hp
  have hQ : Q ∈ Metric.closedBall (0 : Amb n) (1+2*B) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (norm_sum_le _ _).trans ?_
    simpa [norm_smul, Real.norm_eq_abs] using sharp_abs (r := r) o hc hqB hq
  have he : P-Q = ∑ y : S, (spinSharp o r p y-spinSharp o r q y) •
      ((v y : Amb n) - v o) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      sharp_mass _ _ hp, sharp_mass _ _ hq, sub_self, zero_smul, sub_zero, P, Q]
    simp only [sub_smul, Finset.sum_sub_distrib]
  have H := (convex_closedBall (0 : Amb n) (1+2*B)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (selected_smooth (n := n) l hn).differentiable (by norm_num) z)
    (fun z hz => hK z (by simpa [Metric.mem_closedBall] using hz)) hQ hP
  rw [he] at H
  exact H

/-- The difference of two companions with a common centre gains the weighted
row difference in each finite moment, with the same single chord scale. -/
theorem companion_difference (n l : ℕ) (hn : 2 ≤ n) (B : ℝ) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {S : Finset Lattice}
      (o : S) (r c D : ℝ) (_hc : 0 < c) (_hD : 0 ≤ D)
      (μ : Measure Ω) (q : Ω → Config S n) (_hqsm : StronglyMeasurable q)
      (p : ℝ≥0) (_hp : 1 ≤ p) (M : ℝ) (_hM : 0 ≤ M)
      (_hch : ∀ y : S, SpinLpLe μ p (fun z => (q z y : Amb n) - q z o)
        (M * euclNorm (y.1-o.1))),
      ∀ (a b : Lattice → ℝ), HasSum a 1 → HasSum b 1 →
      StarLe c o.1 a B → StarLe c o.1 b B →
      StarLe c o.1 (fun z => a z-b z) D →
      SpinLpLe μ p (fun z =>
        spinLinear l (spinSharp o r a) (Bg.ambientConfig (q z)) -
        spinLinear l (spinSharp o r b) (Bg.ambientConfig (q z))) (K*M*D) := by
  obtain ⟨K, hK, hderiv⟩ := selected_deriv_bound (n := n) l hn (1+2*B)
  refine ⟨2*K, by positivity, ?_⟩
  intro Ω _ S o r c D hc hD μ q hqsm p hp M hM hch a b ha hb haB hbB habD
  let A := fun y : S => spinSharp o r a y-spinSharp o r b y
  let F := fun z => spinLinear l (spinSharp o r a) (Bg.ambientConfig (q z)) -
    spinLinear l (spinSharp o r b) (Bg.ambientConfig (q z))
  let V := fun z => ∑ y : S, A y • ((q z y : Amb n) - q z o)
  have hv := row_chord_sum o μ q hp A M hM hch
  have hmoment := sharp_difference_moment o r hc.le ha hb habD
  have hV : eLpNorm V (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (M*(2*D)) :=
    hv.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hmoment hM))
  have hcont (r₀ : S → ℝ) :
      Continuous (fun v : Config S n => spinLinear l r₀ (Bg.ambientConfig v)) := by
    change Continuous (fun v : Config S n =>
      selectedHarmonic l (∑ y, r₀ y • (v y : Amb n)))
    apply (selected_smooth l hn).continuous.comp
    fun_prop
  have hf : StronglyMeasurable F := ((hcont _).comp_stronglyMeasurable hqsm).sub
    ((hcont _).comp_stronglyMeasurable hqsm)
  refine ⟨hf, ?_⟩
  have hmono := eLpNorm_mono_real (μ := μ) (p := (p : ℝ≥0∞)) hf.aestronglyMeasurable
    (g := K • fun z => ‖V z‖)
    (fun z => selected_difference hn o hc hB ha hb haB hbB hderiv (q z))
  refine hmono.trans ?_
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg hK.le,
    eLpNorm_norm _ hv.1.aestronglyMeasurable]
  refine (mul_le_mul_right hV _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hK.le]
  congr 1
  ring

end SigmaModel.SpinSameAncestor

