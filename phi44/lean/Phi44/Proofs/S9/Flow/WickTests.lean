module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Phi44.Proofs.S9.Flow.MomentLimit
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith

/-!
# Limits of score and Wick integrals

The first and cubic Wick products are polynomials in a finite collection
of precision rows. Their products with the score have an eighth-moment
envelope, which allows the weak limit in line 2952.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace Phi44.Proofs

variable {E : Type*} [NormedAddCommGroup E]

private theorem uniform_mul {u v : ℕ → E → ℝ} {a b : E → ℝ} {s : Set E} (hs : IsCompact s)
    (ha : Continuous a) (hb : Continuous b)
    (hu : TendstoUniformlyOn u a atTop s) (hv : TendstoUniformlyOn v b atTop s) :
    TendstoUniformlyOn (fun n x => u n x * v n x) (fun x => a x * b x) atTop s := by
  let G (x : E) := (a x, b x)
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn (ha.prodMk hb).continuousOn
  have hh : TendstoUniformlyOn (fun n x => (u n x, v n x)) G atTop s :=
    fun t ht => tendsto_diag.eventually ((hu.prodMk hv) t ht)
  let D := Metric.closedBall (0 : ℝ × ℝ) (B + 1)
  have hD₁ : ∀ x ∈ s, G x ∈ D := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hB x hx).trans (by linarith)
  have hD₂ : ∀ᶠ n in atTop, ∀ x ∈ s, (u n x, v n x) ∈ D := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hh 1 zero_lt_one] with n hn x hx
    rw [Metric.mem_closedBall]
    have hdist : dist (u n x, v n x) (G x) < 1 := by
      simpa only [dist_comm] using hn x hx
    exact (dist_triangle _ (G x) _).trans (by rw [dist_zero_right]; linarith [hB x hx])
  have hg : UniformContinuousOn (fun p : ℝ × ℝ => p.1 * p.2) D :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous
      (continuous_fst.mul continuous_snd).continuousOn
  exact hg.comp_tendstoUniformlyOn_eventually hD₂ hD₁ hh

private theorem uniform_linear [NormedSpace ℝ E] {A : ℕ → E →L[ℝ] ℝ} {a : E →L[ℝ] ℝ}
    (hA : Tendsto A atTop (𝓝 a)) {s : Set E} (hs : IsCompact s) :
    TendstoUniformlyOn (fun n x => A n x) a atTop s := by
  obtain ⟨B, hB₀, hB⟩ := hs.isBounded.exists_pos_norm_le
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hA (ε / B) (div_pos hε hB₀)] with n hn x hx
  rw [dist_comm, dist_eq_norm, ← sub_apply]
  have hnorm : ‖A n - a‖ < ε / B := by rwa [dist_eq_norm] at hn
  exact ((A n - a).le_opNorm x).trans_lt
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hB x hx) (norm_nonneg _))
      ((lt_div_iff₀ hB₀).mp hnorm))

omit [NormedAddCommGroup E] in
private theorem uniform_scalar {A : ℕ → ℝ} {a : ℝ} (hA : Tendsto A atTop (𝓝 a)) (s : Set E) :
    TendstoUniformlyOn (fun n (_ : E) => A n) (fun _ => a) atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hA ε hε] with n hn _ _
  simpa only [dist_comm] using hn

private theorem threeFactors_bound {a b c K r : ℝ} (hK : 1 ≤ K) (hr : 0 ≤ r)
    (ha : |a| ≤ K * r) (hb : |b| ≤ K * r) (hc : |c| ≤ K * r) :
    |a * b * c| ≤ K ^ 3 * r ^ 3 := by
  rw [abs_mul, abs_mul]
  calc
    _ ≤ (K * r) * (K * r) * (K * r) :=
      mul_le_mul (mul_le_mul ha hb (abs_nonneg _) (by positivity)) hc (abs_nonneg _) (by positivity)
    _ = _ := by ring

private theorem scoreWick_bound {s a b c u v w K r : ℝ} (hK : 1 ≤ K) (hr : 0 ≤ r)
    (hs : |s| ≤ K * r) (ha : |a| ≤ K * r) (hb : |b| ≤ K * r) (hc : |c| ≤ K * r)
    (hu : |u| ≤ K) (hv : |v| ≤ K) (hw : |w| ≤ K) :
    (s * (a * b * c - u * c - v * b - w * a)) ^ 2 ≤ 32 * K ^ 8 * (1 + r ^ 8) := by
  have H (d e : ℝ) (hd : |d| ≤ K) (he : |e| ≤ K * r) : |d * e| ≤ K ^ 2 * r := by
    rw [abs_mul]
    exact (mul_le_mul hd he (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h1 := (abs_sub _ _).trans (add_le_add (threeFactors_bound hK hr ha hb hc) (H u c hu hc))
  have h2 := (abs_sub _ _).trans (add_le_add h1 (H v b hv hb))
  have h3 := (abs_sub _ _).trans (add_le_add h2 (H w a hw ha))
  have h4 : |s * (a * b * c - u * c - v * b - w * a)| ≤ 4 * K ^ 4 * (1 + r ^ 4) := by
    rw [abs_mul]
    refine (mul_le_mul hs h3 (abs_nonneg _) (by positivity)).trans ?_
    have hr' : r ^ 2 ≤ 1 + r ^ 4 := by nlinarith [sq_nonneg (r ^ 2 - 1)]
    have hK' : K ^ 3 ≤ K ^ 4 := by
      rw [show K ^ 4 = K ^ 3 * K by ring]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hK (show 0 ≤ K ^ 3 by positivity)
    have hsmall := mul_le_mul hK' hr' (sq_nonneg r) (by positivity)
    nlinarith only [hsmall, show 0 ≤ K ^ 4 by positivity]
  have hp := pow_le_pow_left₀ (abs_nonneg _) h4 2
  rw [sq_abs] at hp
  refine hp.trans ?_
  have hquad : (1 + r ^ 4) ^ 2 ≤ 2 * (1 + r ^ 8) := by nlinarith [sq_nonneg (1 - r ^ 4)]
  calc
    _ = 16 * K ^ 8 * (1 + r ^ 4) ^ 2 := by ring
    _ ≤ 16 * K ^ 8 * (2 * (1 + r ^ 8)) :=
      mul_le_mul_of_nonneg_left hquad (by positivity)
    _ = _ := by ring

variable [NormedSpace ℝ E] [complete : CompleteSpace E] [second : SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

include complete second in
/-- Joint limits of the order-one and order-three Wick expectations,
with a common eighth moment for the laws. -/
public theorem criticalFlow_wickAverages_limit {μ : ℕ → ProbabilityMeasure E}
    {ν : ProbabilityMeasure E} (hμ : Tendsto μ atTop (𝓝 ν))
    {S : ℕ → E → ℝ} {s₀ : E → ℝ} (hS : ∀ n, Continuous (S n)) (hs₀ : Continuous s₀)
    (hSlim : ∀ K : Set E, IsCompact K → TendstoUniformlyOn S s₀ atTop K)
    {A B C : ℕ → E →L[ℝ] ℝ} {a b c : E →L[ℝ] ℝ}
    (hA : Tendsto A atTop (𝓝 a)) (hB : Tendsto B atTop (𝓝 b)) (hC : Tendsto C atTop (𝓝 c))
    {U V W : ℕ → ℝ} {u v w : ℝ} (hU : Tendsto U atTop (𝓝 u)) (hV : Tendsto V atTop (𝓝 v))
    (hW : Tendsto W atTop (𝓝 w)) {K M : ℝ} (hK : 1 ≤ K)
    (hsize : ∀ n, ‖A n‖ ≤ K ∧ ‖B n‖ ≤ K ∧ ‖C n‖ ≤ K ∧ |U n| ≤ K ∧ |V n| ≤ K ∧ |W n| ≤ K)
    (hSsize : ∀ n x, |S n x| ≤ K * ‖x‖)
    (hi : ∀ n, Integrable (fun x : E => ‖x‖ ^ 8) (μ n))
    (hM : ∀ n, (∫ x : E, ‖x‖ ^ 8 ∂(μ n : Measure E)) ≤ M) :
    Tendsto (fun n => ∫ x, S n x * A n x ∂(μ n : Measure E)) atTop
      (𝓝 (∫ x, s₀ x * a x ∂(ν : Measure E))) ∧
    Tendsto (fun n => ∫ x, S n x * (A n x * B n x * C n x -
      U n * C n x - V n * B n x - W n * A n x) ∂(μ n : Measure E)) atTop
      (𝓝 (∫ x, s₀ x * (a x * b x * c x - u * c x - v * b x - w * a x) ∂(ν : Measure E))) := by
  let G (x : E) := 32 * K ^ 8 * (1 + ‖x‖ ^ 8)
  have hG : Continuous G := continuous_const.mul (continuous_const.add (continuous_norm.pow 8))
  have hG₀ (x : E) : 0 ≤ G x := by unfold G; positivity
  have hGi (n : ℕ) : Integrable G (μ n) := ((integrable_const 1).add (hi n)).const_mul _
  have hGM (n : ℕ) : (∫ x, G x ∂(μ n : Measure E)) ≤ 32 * K ^ 8 * (1 + M) := by
    dsimp only [G]
    rw [integral_const_mul, integral_add (integrable_const 1) (hi n)]
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
      mul_le_mul_of_nonneg_left (add_le_add_right (hM n) 1) (by positivity : 0 ≤ 32 * K ^ 8)
  have hOp (L : E →L[ℝ] ℝ) (hL : ‖L‖ ≤ K) (x : E) : |L x| ≤ K * ‖x‖ :=
    (Real.norm_eq_abs _).ge.trans ((L.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg x)))
  constructor
  · apply criticalFlow_envelopedAverages hμ (fun n => (hS n).mul (A n).continuous)
      (hs₀.mul a.continuous) _ hG hG₀ _ hGi hGM
    · exact fun t ht => uniform_mul ht hs₀ a.continuous (hSlim t ht) (uniform_linear hA ht)
    · intro n x
      have hh := scoreWick_bound hK (norm_nonneg x) (hSsize n x)
        (hOp (A n) (hsize n).1 x) (show |(0 : ℝ)| ≤ K * ‖x‖ by simp; positivity)
        (show |(0 : ℝ)| ≤ K * ‖x‖ by simp; positivity)
        (show |(0 : ℝ)| ≤ K by simp; linarith)
        (show |(0 : ℝ)| ≤ K by simp; linarith)
        (show |(-1 : ℝ)| ≤ K by simpa using hK)
      change (S n x * A n x) ^ 2 ≤ 32 * K ^ 8 * (1 + ‖x‖ ^ 8)
      simpa only [mul_zero, zero_mul, sub_zero, neg_one_mul, zero_sub, neg_neg] using hh
  · have hc (n : ℕ) : Continuous (fun x => A n x * B n x * C n x -
        U n * C n x - V n * B n x - W n * A n x) := by
      fun_prop
    have hc₀ : Continuous (fun x => a x * b x * c x - u * c x - v * b x - w * a x) := by fun_prop
    apply criticalFlow_envelopedAverages hμ (fun n => (hS n).mul (hc n)) (hs₀.mul hc₀)
      _ hG hG₀ _ hGi hGM
    · intro t ht
      refine uniform_mul ht hs₀ hc₀ (hSlim t ht) ?_
      have h₁ := uniform_mul ht a.continuous b.continuous (uniform_linear hA ht) (uniform_linear hB ht)
      have h₂ := uniform_mul ht (a.continuous.mul b.continuous) c.continuous h₁ (uniform_linear hC ht)
      exact ((h₂.sub (uniform_mul ht continuous_const c.continuous (uniform_scalar hU t)
        (uniform_linear hC ht))).sub (uniform_mul ht continuous_const b.continuous
        (uniform_scalar hV t) (uniform_linear hB ht))).sub
        (uniform_mul ht continuous_const a.continuous (uniform_scalar hW t) (uniform_linear hA ht))
    · intro n x
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hsize n
      exact scoreWick_bound hK (norm_nonneg x) (hSsize n x)
        (hOp (A n) h₁ x) (hOp (B n) h₂ x) (hOp (C n) h₃ x) h₄ h₅ h₆

end Phi44.Proofs
