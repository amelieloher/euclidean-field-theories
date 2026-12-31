module

public import Phi44Eps.Proofs.S9.Size.Family
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Extraction of the smoothing factor

Paper `paper/phi44eps.tex`, line 3050: `D_{r,R} = K_{r/2} D'` and `ζ_r = K_{r/2} ζ'`. With `κ` and `a = r²` as in `Family.lean`, `K_{r/2}` has the kernel `p_{a/4}` and `D'` the kernel `mix κ p (a/4)`. The first identity is proved for
every function `g` for which the sums `D_{r,R} g` converge absolutely (`hasSum_conv_assoc`), the second almost surely (`ae_hasSum_noise`): the mean square of `ζ_r(x) - ∑_{z ∈ F} K(x-z) ζ'(z)` is at most
`D(0) - ∑_{z ∈ F} K(x-z) D'(z-x)`, which tends to zero as the finite set `F` increases.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ObsSize

variable {X : Type} [AddCommGroup X] [Countable X]

/-- Sums `∑_y q(x-y) f(y)` with a summable kernel and with bounded first moments converge absolutely, almost surely for all `x`. -/
theorem ae_summable_conv {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {q : X → ℝ} (hq : ∀ x, 0 ≤ q x) (hqs : Summable q) {f : Ω → X → ℝ} (hf : Measurable f)
    {A : ℝ≥0∞} (hA : A ≠ ⊤) (hfA : ∀ y, ∫⁻ ω, ENNReal.ofReal |f ω y| ∂Q ≤ A) : ∀ᵐ ω ∂Q, ∀ x, Summable fun y => q (x - y) * f ω y := by
  refine ae_all_iff.2 fun x => ?_
  have hm (y : X) : Measurable fun ω => ENNReal.ofReal |f ω y| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp ((measurable_pi_apply y).comp hf))
  have hqx : Summable fun y => q (x - y) := (Equiv.subLeft x).summable_iff.2 hqs
  have h1 : ∫⁻ ω, ∑' y, ENNReal.ofReal (q (x - y)) * ENNReal.ofReal |f ω y| ∂Q ≠ ⊤ := by
    rw [lintegral_tsum fun y => ((hm y).const_mul _).aemeasurable]
    refine ((ENNReal.tsum_le_tsum fun y => (lintegral_const_mul _ (hm y)).trans_le (mul_le_mul_right (hfA y) _)).trans_lt ?_).ne
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top hqx.tsum_ofReal_lt_top hA.lt_top
  filter_upwards [ae_lt_top (Measurable.tsum fun y => (hm y).const_mul _) h1] with ω hω
  refine Summable.of_abs ((ENNReal.summable_toReal hω.ne).congr fun y => ?_)
  rw [← ENNReal.ofReal_mul (hq _), ENNReal.toReal_ofReal (mul_nonneg (hq _) (abs_nonneg _)), abs_mul, abs_of_nonneg (hq _)]

variable {p : ℝ → X → ℝ} {κ : Measure ℝ} [IsFiniteMeasure κ] {a : ℝ}

/-- `D g = K (D' g)`, if the sums `D g` converge absolutely. -/
theorem hasSum_conv_assoc (hp : HeatFamily p) (hκ : ∀ᵐ t ∂κ, a ≤ t) {b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) {g : X → ℝ} (x : X)
    (hg : Summable fun y => mix κ p 0 (x - y) * g y) :
    HasSum (fun z => p b (x - z) * ∑' y, mix κ p b (z - y) * g y) (∑' y, mix κ p 0 (x - y) * g y) := by
  have h1 (y : X) : HasSum (fun z => p b (x - z) * mix κ p b (z - y)) (mix κ p 0 (x - y)) := by
    simpa only [sub_self] using hasSum_conv_mix' hp hκ hba hb x y
  have hpos (y z : X) : 0 ≤ p b (x - z) * mix κ p b (z - y) := mul_nonneg (hp.nonneg b hb _) (mix_nonneg hp hκ hba _)
  have h2 : Summable fun q : X × X => p b (x - q.2) * mix κ p b (q.2 - q.1) * g q.1 := by
    refine Summable.of_abs ?_
    refine (summable_prod_of_nonneg fun q => abs_nonneg _).2 ⟨fun y => ?_, ?_⟩
    · exact ((h1 y).summable.mul_right (g y)).abs
    · have e (y : X) : ∑' z, |p b (x - z) * mix κ p b (z - y) * g y| = |mix κ p 0 (x - y) * g y| := by
        rw [abs_mul, abs_of_nonneg ((h1 y).nonneg fun z => hpos y z), ← (h1 y).tsum_eq, ← tsum_mul_right]
        exact tsum_congr fun z => by rw [abs_mul (_ * _), abs_of_nonneg (hpos y z)]
      simp only [e]
      exact hg.abs
  have h3 : HasSum (fun q : X × X => p b (x - q.2) * mix κ p b (q.2 - q.1) * g q.1) (∑' y, mix κ p 0 (x - y) * g y) := by
    have h4 := h2.hasSum
    have e (y : X) : ∑' z, p b (x - z) * mix κ p b (z - y) * g y = mix κ p 0 (x - y) * g y := by rw [tsum_mul_right, (h1 y).tsum_eq]
    rwa [h2.tsum_prod, tsum_congr e] at h4
  have h5 : HasSum (fun q : X × X => p b (x - q.1) * mix κ p b (q.1 - q.2) * g q.2) (∑' y, mix κ p 0 (x - y) * g y) :=
    (Equiv.prodComm X X).hasSum_iff.2 h3
  have h6 := h5.prod_fiberwise fun z => (h5.summable.prod_factor z).hasSum
  refine h6.congr_fun fun z => ?_
  simp only [mul_assoc]
  exact tsum_mul_left.symm

private theorem integrable_mul' {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 Q) (hg : MemLp g 2 Q) : Integrable (fun ω => f ω * g ω) Q :=
  hf.integrable_mul hg

/-- `ζ = K ζ'` almost surely, for two random fields with the covariances `D`, `D'`, `C'`. -/
theorem ae_hasSum_noise (hp : HeatFamily p) (hκ : ∀ᵐ t ∂κ, a ≤ t) (ha : 0 ≤ a) {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {ζ ζ' : Ω → X → ℝ} (hζ : Measurable ζ) (hζ' : Measurable ζ') (l : ∀ x, MemLp (fun ω => ζ ω x) 2 Q) (l' : ∀ x, MemLp (fun ω => ζ' ω x) 2 Q)
    (c : ∀ x, ∫ ω, ζ ω x * ζ ω x ∂Q = mix κ p 0 0) (c' : ∀ x y, ∫ ω, ζ ω x * ζ' ω y ∂Q = mix κ p (a / 4) (x - y))
    (c'' : ∀ x y, ∫ ω, ζ' ω x * ζ' ω y ∂Q = mix κ p (a / 2) (x - y)) :
    ∀ᵐ ω ∂Q, ∀ x, HasSum (fun z => p (a / 4) (x - z) * ζ' ω z) (ζ ω x) := by
  have ha4 : 0 ≤ a / 4 := by linarith
  have hp4 (x : X) := hp.nonneg _ ha4 x
  have hA (y : X) : ∫⁻ ω, ENNReal.ofReal |ζ' ω y| ∂Q ≤ ENNReal.ofReal (1 + mix κ p (a / 2) 0) := by
    have hi : Integrable (fun ω => 1 + ζ' ω y * ζ' ω y) Q := (integrable_const 1).add (integrable_mul' (l' y) (l' y))
    have h1 : ∫ ω, (1 + ζ' ω y * ζ' ω y) ∂Q = 1 + mix κ p (a / 2) 0 := by
      rw [integral_add (integrable_const 1) (integrable_mul' (l' y) (l' y)), c'', sub_self]
      simp
    rw [← h1, ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun ω => add_nonneg zero_le_one (mul_self_nonneg _))]
    refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
    nlinarith [abs_mul_abs_self (ζ' ω y), sq_nonneg (|ζ' ω y| - 1), abs_nonneg (ζ' ω y)]
  have hs := ae_summable_conv hp4 (hp.hasSum_one _ ha4).summable hζ' ENNReal.ofReal_ne_top hA
  suffices H : ∀ᵐ ω ∂Q, ∀ x, ζ ω x = ∑' z, p (a / 4) (x - z) * ζ' ω z by
    filter_upwards [hs, H] with ω h1 h2 x
    rw [h2 x]
    exact (h1 x).hasSum
  refine ae_all_iff.2 fun x => ?_
  let T : Finset X → Ω → ℝ := fun F ω => ∑ z ∈ F, p (a / 4) (x - z) * ζ' ω z
  have lT (F : Finset X) : MemLp (T F) 2 Q := memLp_finsetSum F fun z _ => (l' z).const_mul _
  have h1 : HasSum (fun z => p (a / 4) (x - z) * mix κ p (a / 4) (z - x)) (mix κ p 0 0) := by
    simpa only [sub_self] using hasSum_conv_mix' hp hκ (by linarith : a / 4 ≤ a) ha4 x x
  have key (F : Finset X) : ∫ ω, (ζ ω x - T F ω) ^ 2 ∂Q ≤ mix κ p 0 0 - ∑ z ∈ F, p (a / 4) (x - z) * mix κ p (a / 4) (z - x) := by
    have e (ω : Ω) : (ζ ω x - T F ω) ^ 2 = ζ ω x * ζ ω x - 2 * (ζ ω x * T F ω) + T F ω * T F ω := by ring
    have i1 : ∫ ω, ζ ω x * T F ω ∂Q = ∑ z ∈ F, p (a / 4) (x - z) * mix κ p (a / 4) (z - x) := by
      simp only [T, Finset.mul_sum]
      rw [integral_finsetSum _ fun z _ => integrable_mul' (l x) ((l' z).const_mul _)]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [mul_left_comm (ζ _ x)]
      rw [integral_const_mul, c', ← mix_even hp, neg_sub]
    have i2 : ∫ ω, T F ω * T F ω ∂Q ≤ ∑ z ∈ F, p (a / 4) (x - z) * mix κ p (a / 4) (z - x) := by
      have i3 (ω : Ω) : T F ω * T F ω = ∑ z ∈ F, ∑ w ∈ F, p (a / 4) (x - z) * p (a / 4) (x - w) * (ζ' ω z * ζ' ω w) := by
        simp only [T, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => by ring
      simp only [i3]
      rw [integral_finsetSum _ fun z _ => integrable_finsetSum _ fun w _ => (integrable_mul' (l' z) (l' w)).const_mul _]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [integral_finsetSum _ fun w _ => (integrable_mul' (l' z) (l' w)).const_mul _]
      simp only [integral_const_mul, c'', mul_assoc]
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hp4 _)
      have h2 := hasSum_conv_mix' hp hκ (by linarith : a / 2 ≤ a) ha4 x z
      rw [show a / 2 - a / 4 = a / 4 by ring, ← mix_even hp, neg_sub] at h2
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun w _ => ?_)) (sum_le_hasSum F (fun w _ => mul_nonneg (hp4 _) (mix_nonneg hp hκ (by linarith) _)) h2)
      rw [← mix_even hp, neg_sub]
    simp only [e]
    have i4 : Integrable (fun ω => ζ ω x * ζ ω x - 2 * (ζ ω x * T F ω)) Q := (integrable_mul' (l x) (l x)).sub ((integrable_mul' (l x) (lT F)).const_mul 2)
    rw [integral_add i4 (integrable_mul' (lT F) (lT F)),
      integral_sub (integrable_mul' (l x) (l x)) ((integrable_mul' (l x) (lT F)).const_mul 2), integral_const_mul, c, i1]
    linarith
  obtain ⟨u, hu⟩ := exists_seq_tendsto (atTop : Filter (Finset X))
  have hmT (F : Finset X) : Measurable (T F) := Finset.measurable_fun_sum F fun z _ => ((measurable_pi_apply z).comp hζ').const_mul _
  have hmx : Measurable fun ω => ζ ω x := (measurable_pi_apply x).comp hζ
  have hlim : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal ((ζ ω x - T (u n) ω) ^ 2) ∂Q) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => ENNReal.ofReal (mix κ p 0 0 - ∑ z ∈ u n, p (a / 4) (x - z) * mix κ p (a / 4) (z - x))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal ((h1.comp hu).const_sub (mix κ p 0 0))
      rwa [sub_self, ENNReal.ofReal_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) fun n => ?_
    have i5 : Integrable (fun ω => (ζ ω x - T (u n) ω) ^ 2) Q := ((l x).sub (lT (u n))).integrable_sq
    simp only
    rw [← ofReal_integral_eq_lintegral_ofReal i5 (.of_forall fun ω => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (key (u n))
  have hm (n : ℕ) : Measurable fun ω => ENNReal.ofReal ((ζ ω x - T (u n) ω) ^ 2) := ((hmx.sub (hmT (u n))).pow_const 2).ennreal_ofReal
  have hF : ∫⁻ ω, liminf (fun n => ENNReal.ofReal ((ζ ω x - T (u n) ω) ^ 2)) atTop ∂Q ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal ((ζ ω x - T (u n) ω) ^ 2) ∂Q) atTop :=
    lintegral_liminf_le hm
  have hm' : Measurable fun ω => liminf (fun n => ENNReal.ofReal ((ζ ω x - T (u n) ω) ^ 2)) atTop := .liminf hm
  rw [hlim.liminf_eq, nonpos_iff_eq_zero, lintegral_eq_zero_iff hm'] at hF
  filter_upwards [hF, hs] with ω h2 h3
  have h4 : Tendsto (fun n => ENNReal.ofReal ((ζ ω x - T (u n) ω) ^ 2)) atTop (𝓝 (ENNReal.ofReal ((ζ ω x - ∑' z, p (a / 4) (x - z) * ζ' ω z) ^ 2))) :=
    ENNReal.tendsto_ofReal ((((h3 x).hasSum.comp hu).const_sub _).pow 2)
  have h5 := h4.liminf_eq.symm.trans h2
  have h6 := ENNReal.ofReal_eq_zero.1 h5
  have h7 := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h6 (sq_nonneg _))
  linarith

end Phi44Eps.Proofs.ObsSize
