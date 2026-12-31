module

public import SigmaModel.Proofs.Entropy.Moments.WeakMatching
public import SigmaModel.Proofs.Entropy.Moments.Residual
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Weak convergence with uniform higher moments gives small transport costs,
P2:L5424. -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace SigmaModel.EntropyMoments

private theorem cost_majorant {X : Type*} [SeminormedAddCommGroup X] {p : ℝ}
    (hp : 1 ≤ p) (k : ℕ) (hk : p ≤ k) (x y : X) :
    dist x y ^ p ≤ (2 : ℝ) ^ k * (1 + ‖x‖ ^ k) + (2 : ℝ) ^ k * (1 + ‖y‖ ^ k) := by
  have hA : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hbound (z : X) (hz : dist x y ≤ 2 * ‖z‖) :
      dist x y ^ p ≤ (2 : ℝ) ^ k * (1 + ‖z‖ ^ k) := by
    by_cases hh : dist x y ≤ 1
    · exact (Real.rpow_le_one dist_nonneg hh (by linarith)).trans
        (by nlinarith [pow_nonneg (norm_nonneg z) k])
    · calc
        _ ≤ dist x y ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hh) hk
        _ = dist x y ^ k := Real.rpow_natCast _ _
        _ ≤ (2 * ‖z‖) ^ k := pow_le_pow_left₀ dist_nonneg hz _
        _ ≤ (2 : ℝ) ^ k * (1 + ‖z‖ ^ k) := by
          rw [mul_pow]
          gcongr
          linarith
  rcases le_total ‖x‖ ‖y‖ with h | h
  · exact (hbound y ((dist_le_norm_add_norm x y).trans (by linarith))).trans
      (le_add_of_nonneg_left (by positivity))
  · exact (hbound x ((dist_le_norm_add_norm x y).trans (by linarith))).trans
      (le_add_of_nonneg_right (by positivity))

private theorem majorant_square {X : Type*} [SeminormedAddCommGroup X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (ρ : Measure X) [IsProbabilityMeasure ρ]
    (k : ℕ) {C : ℝ} (hi : Integrable (fun x => ‖x‖ ^ (2 * k)) ρ)
    (hb : (∫ x, ‖x‖ ^ (2 * k) ∂ρ) ≤ C) :
    Integrable (fun x => ((2 : ℝ) ^ k * (1 + ‖x‖ ^ k)) ^ 2) ρ ∧
      (∫ x, ((2 : ℝ) ^ k * (1 + ‖x‖ ^ k)) ^ 2 ∂ρ) ≤
        2 * ((2 : ℝ) ^ k) ^ 2 * (1 + C) := by
  let A := (2 : ℝ) ^ k
  have hpoint (x : X) : (A * (1 + ‖x‖ ^ k)) ^ 2 ≤
      (2 * A ^ 2) * (1 + ‖x‖ ^ (2 * k)) := by
    rw [mul_pow, mul_comm 2 k, pow_mul]
    have hh : (1 + ‖x‖ ^ k) ^ 2 ≤ 2 * (1 + (‖x‖ ^ k) ^ 2) := by
      nlinarith [sq_nonneg (‖x‖ ^ k - 1)]
    calc
      _ ≤ A ^ 2 * (2 * (1 + (‖x‖ ^ k) ^ 2)) :=
        mul_le_mul_of_nonneg_left hh (sq_nonneg _)
      _ = _ := by ring
  have hg := ((integrable_const (1 : ℝ)).add hi).const_mul (2 * A ^ 2)
  have hf := hg.mono' (show AEStronglyMeasurable
    (fun x : X => (A * (1 + ‖x‖ ^ k)) ^ 2) ρ by fun_prop)
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpoint x)
  refine ⟨hf, (integral_mono hf hg hpoint).trans ?_⟩
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const 1) hi, integral_const]
  simp only [probReal_univ, one_smul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) (by positivity)

/-- Weak limits agree and a uniform higher-moment bound holds, so couplings
with arbitrarily small positive transport cost exist eventually. -/
theorem weak_transport {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    [CompleteSpace X] [SecondCountableTopology X]
    {μ ν : ℕ → ProbabilityMeasure X} {ξ : ProbabilityMeasure X}
    (hμ : Tendsto μ atTop (𝓝 ξ)) (hν : Tendsto ν atTop (𝓝 ξ))
    {p : ℝ} (hp : 1 ≤ p) {k : ℕ} (hk : p ≤ k) {C : ℝ}
    (hM : ∀ j, Integrable (fun x => ‖x‖ ^ (2 * k)) (μ j).toMeasure ∧
      Integrable (fun x => ‖x‖ ^ (2 * k)) (ν j).toMeasure ∧
      (∫ x, ‖x‖ ^ (2 * k) ∂(μ j).toMeasure) ≤ C ∧
      (∫ x, ‖x‖ ^ (2 * k) ∂(ν j).toMeasure) ≤ C)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ π : Measure (X × X),
      Bg.IsCoupling (μ j).toMeasure (ν j).toMeasure π ∧
      (∫⁻ z, edist z.1 z.2 ^ p ∂π) ≤ ε := by
  by_cases htop : ε = ∞
  · exact Eventually.of_forall fun j =>
      ⟨(μ j).toMeasure.prod (ν j).toMeasure,
        ⟨by simp [Measure.map_fst_prod], by simp [Measure.map_snd_prod]⟩,
        by simp [htop]⟩
  let e := ε.toReal / 3
  have he : 0 < e := div_pos (ENNReal.toReal_pos hε.ne' htop) (by norm_num)
  let r := min 1 e / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hr₁ : 2 * r ≤ 1 := by dsimp [r]; linarith [min_le_left 1 e]
  have hr₂ : 2 * r ≤ e := by dsimp [r]; linarith [min_le_right 1 e]
  let f (x : X) := (2 : ℝ) ^ k * (1 + ‖x‖ ^ k)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hn (x : X) : 0 ≤ f x := by dsimp [f]; positivity
  obtain ⟨δ, hδ, hsmall⟩ := small_submeasure_integral hf hn
    (2 * ((2 : ℝ) ^ k) ^ 2 * (1 + C)) he
  filter_upwards [weak_matching hμ hν hr hδ] with j hj
  obtain ⟨π, μr, νr, hπ, hμr, hνr, hμδ, hνδ, hcost⟩ := hj
  obtain ⟨hμi, hνi, hμC, hνC⟩ := hM j
  have hbμ := majorant_square _ k hμi hμC
  have hbν := majorant_square _ k hνi hνC
  have hsμ := hsmall _ _ hμr hμδ hbμ.1 hbμ.2
  have hsν := hsmall _ _ hνr hνδ hbν.1 hbν.2
  refine ⟨π, hπ, ?_⟩
  have hbound := hcost (ENNReal.ofReal e) (fun z => edist z.1 z.2 ^ p)
    (fun x => ENNReal.ofReal (f x)) (fun x => ENNReal.ofReal (f x))
    hf.ennreal_ofReal hf.ennreal_ofReal
    (fun x y hxy => by
      rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by linarith)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (2 * r) ^ p := Real.rpow_le_rpow dist_nonneg hxy (by linarith)
        _ ≤ (2 * r) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by positivity) hr₁ hp
        _ ≤ e := by rw [Real.rpow_one]; exact hr₂)
    (fun x y => by
      rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by linarith),
        ← ENNReal.ofReal_add (hn x) (hn y)]
      exact ENNReal.ofReal_le_ofReal (cost_majorant hp k hk x y))
  calc
    _ ≤ ENNReal.ofReal e + (∫⁻ x, ENNReal.ofReal (f x) ∂μr) +
        (∫⁻ x, ENNReal.ofReal (f x) ∂νr) := hbound
    _ ≤ ENNReal.ofReal e + ENNReal.ofReal e + ENNReal.ofReal e :=
      add_le_add (add_le_add le_rfl hsμ) hsν
    _ = ε := by
      rw [← ENNReal.ofReal_add he.le he.le,
        ← ENNReal.ofReal_add (add_nonneg he.le he.le) he.le,
        show e + e + e = ε.toReal by dsimp [e]; ring, ENNReal.ofReal_toReal htop]

end SigmaModel.EntropyMoments
