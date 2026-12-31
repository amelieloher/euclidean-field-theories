module

public import SigmaModel.Proofs.Euclid.Gibbs.Normalize
public import SigmaModel.Proofs.Euclid.Radius.Moment
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# ConditionalInterpolation: moments and tails of single sites
Iteration of the weighted radius moment of P2:L2542–2549 gives all moments of one site and,
with the order chosen proportional to the strength, its Gaussian tail, P2:L2550.
-/

public section

namespace SigmaModel.ConditionalInterpolation

open MeasureTheory
open scoped ENNReal NNReal

/-- An integer moment bound gives the norm bound at every smaller exponent. -/
theorem lp_of_moment {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) (hf0 : ∀ a, 0 ≤ f a) {n : ℕ} (hn : n ≠ 0)
    (hint : Integrable (fun a => f a ^ n) μ) {G : ℝ} (hG : 0 ≤ G) (h : ∫ a, f a ^ n ∂μ ≤ G ^ n)
    {p : ℝ≥0∞} (hp : p ≤ n) : MemLp f p μ ∧ eLpNorm f p μ ≤ ENNReal.ofReal G := by
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn
  have hnt : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
  have he : (fun a => ‖f a‖ ^ (n : ℝ≥0∞).toReal) = fun a => f a ^ n := by
    funext a
    rw [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_of_nonneg (hf0 a)]
  have hm : MemLp f (n : ℝ≥0∞) μ := by
    rw [← integrable_norm_rpow_iff hf hn0 hnt, he]
    exact hint
  refine ⟨hm.mono_exponent hp, (eLpNorm_le_eLpNorm_of_exponent_le hp).trans ?_⟩
  rw [hm.eLpNorm_eq_integral_rpow_norm hn0 hnt, he, ENNReal.toReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  have h0 : 0 ≤ ∫ a, f a ^ n ∂μ := integral_nonneg fun a => pow_nonneg (hf0 a) n
  refine (Real.rpow_le_rpow h0 h (by positivity)).trans_eq ?_
  exact Real.pow_rpow_inv_natCast hG hn

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- The factor of one step of the radius moment. -/
@[expose] noncomputable def momentBase (d : ℕ) (γ b D S : ℝ) (n : ℕ) : ℝ :=
  4 / γ * (S * D ^ 2 / γ + ((d : ℝ) * S + 2 * n) / b)

theorem momentBase_nonneg {γ b D S : ℝ} (hγ : 0 < γ) (hb : 0 < b) (hS : 0 ≤ S) (n : ℕ) :
    0 ≤ momentBase d γ b D S n := by
  unfold momentBase
  positivity

/-- The distance of one site from its reference value. -/
@[expose] noncomputable def siteDev (z0 : EuclidCoords ι d) (y : ι) (z : EuclidCoords ι d) : ℝ :=
  ‖euclidSite (z - z0) y‖

omit [Fintype ι] [DecidableEq ι] in
theorem siteDev_continuous (z0 : EuclidCoords ι d) (y : ι) : Continuous (siteDev z0 y) := by
  unfold siteDev euclidSite
  exact ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun a => (continuous_apply (y, a)).sub continuous_const)).norm

variable [PseudoMetricSpace ι]

section

variable {γ a M b : ℝ} {W : EuclidCoords ι d → ℝ} {H : ι → ι → ℝ} (hb : 0 < b)
  (hW : EuclidPotential W γ) (hR : EuclidRange W H a M) (y : ι) (z0 : EuclidCoords ι d)
  {D S : ℝ} (hD : 0 ≤ D) (hgrad : ∀ x, ‖euclidSite (euclidGrad W z0) x‖ ≤ D)
  (hS : ∑ x, Real.exp (-euclidRate γ a M * dist x y) ≤ S)

include hb hW hR hD hgrad hS

/-- All moments of one site up to the order `2n`. -/
theorem site_moments {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    Integrable (fun z => siteDev z0 y z ^ (2 * k)) (euclidLaw b W) ∧
      ∫ z, siteDev z0 y z ^ (2 * k) ∂euclidLaw b W ≤ momentBase d γ b D S n ^ k := by
  have hγ := hW.1
  have hS0 : 0 ≤ S := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans hS
  have : IsProbabilityMeasure (euclidLaw b W) := (EuclidNormalize.proof d γ b W hb hW).2.2.1
  set m : ι → ℝ := fun x => Real.exp (-euclidRate γ a M * dist x y) with hm
  set R : EuclidCoords ι d → ℝ := fun z => euclidRadiusSq m z z0 with hRdef
  have hstep : ∀ j : ℕ, 0 < j → Integrable (fun z => R z ^ j) (euclidLaw b W) ∧
      ∫ z, R z ^ j ∂euclidLaw b W ≤
        momentBase d γ b D S j * ∫ z, R z ^ (j-1) ∂euclidLaw b W :=
    fun j hj => EuclidRadiusMoment.proof d γ a M b W H hb hW hR y z0 D S hD hgrad hS j hj
  have hR0 : ∀ z, 0 ≤ R z := fun z =>
    Finset.sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hmono : ∀ j ≤ n, momentBase d γ b D S j ≤ momentBase d γ b D S n := by
    intro j hj
    unfold momentBase
    gcongr
  have hbound : ∀ j ≤ n, ∫ z, R z ^ j ∂euclidLaw b W ≤ momentBase d γ b D S n ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      refine (hstep (j+1) (Nat.succ_pos _)).2.trans ?_
      rw [pow_succ', Nat.add_sub_cancel]
      exact mul_le_mul (hmono _ hj) (ih (by omega))
        (integral_nonneg fun z => pow_nonneg (hR0 z) _) (momentBase_nonneg hγ hb hS0 n)
  have hle : ∀ z, siteDev z0 y z ^ (2*k) ≤ R z ^ k := by
    intro z
    rw [pow_mul]
    refine pow_le_pow_left₀ (sq_nonneg _) ?_ k
    have h1 : m y * ‖euclidSite (z - z0) y‖ ^ 2 = siteDev z0 y z ^ 2 := by
      simp [hm, siteDev]
    rw [← h1]
    exact Finset.single_le_sum (f := fun x => m x * ‖euclidSite (z - z0) x‖ ^ 2)
      (fun x _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (Finset.mem_univ y)
  have hint : Integrable (fun z => siteDev z0 y z ^ (2*k)) (euclidLaw b W) := by
    refine (hstep k hk).1.mono'
      ((siteDev_continuous z0 y).pow _).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have h0 : 0 ≤ siteDev z0 y z := norm_nonneg _
    rw [Real.norm_of_nonneg (pow_nonneg h0 _)]
    exact hle z
  exact ⟨hint, (integral_mono hint (hstep k hk).1 hle).trans (hbound k hkn)⟩

/-- The norm of one site. -/
theorem site_lp {n : ℕ} (hn : 0 < n) {p : ℝ≥0∞} (hp : p ≤ 2 * n) :
    MemLp (siteDev z0 y) p (euclidLaw b W) ∧
      eLpNorm (siteDev z0 y) p (euclidLaw b W) ≤
        ENNReal.ofReal (Real.sqrt (momentBase d γ b D S n)) := by
  have hS0 : 0 ≤ S := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans hS
  have hF := momentBase_nonneg (d := d) (D := D) hW.1 hb hS0 n
  have : IsProbabilityMeasure (euclidLaw b W) := (EuclidNormalize.proof d γ b W hb hW).2.2.1
  obtain ⟨h1, h2⟩ := site_moments hb hW hR y z0 hD hgrad hS hn le_rfl
  refine lp_of_moment (siteDev_continuous z0 y).aestronglyMeasurable
    (fun _ => norm_nonneg _) (n := 2*n) (by omega) h1 (Real.sqrt_nonneg _) ?_
    (by exact_mod_cast hp)
  rw [pow_mul (Real.sqrt _), Real.sq_sqrt hF]
  exact h2

/-- The norm of the square of one site. -/
theorem site_sq_lp {n : ℕ} (hn : 0 < n) {p : ℝ≥0∞} (hp : p ≤ n) :
    MemLp (fun z => siteDev z0 y z ^ 2) p (euclidLaw b W) ∧
      eLpNorm (fun z => siteDev z0 y z ^ 2) p (euclidLaw b W) ≤
        ENNReal.ofReal (momentBase d γ b D S n) := by
  have hS0 : 0 ≤ S := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans hS
  have hF := momentBase_nonneg (d := d) (D := D) hW.1 hb hS0 n
  have : IsProbabilityMeasure (euclidLaw b W) := (EuclidNormalize.proof d γ b W hb hW).2.2.1
  obtain ⟨h1, h2⟩ := site_moments hb hW hR y z0 hD hgrad hS hn le_rfl
  have e : (fun z => (siteDev z0 y z ^ 2) ^ n) = fun z => siteDev z0 y z ^ (2*n) := by
    funext z
    rw [pow_mul]
  have hc : Continuous fun z => siteDev z0 y z ^ 2 := by
    have := siteDev_continuous z0 y
    fun_prop
  refine lp_of_moment (f := fun z => siteDev z0 y z ^ 2) hc.aestronglyMeasurable
    (fun _ => sq_nonneg _) (n := n) (by omega) (by rw [e]; exact h1) hF ?_ hp
  rw [e]
  exact h2

/-- Markov's inequality at the order `2k`. -/
theorem site_tail {k : ℕ} (hk : 0 < k) {u : ℝ} (hu : 0 < u) :
    euclidLaw b W {z | u < siteDev z0 y z} ≤
      ENNReal.ofReal ((momentBase d γ b D S k / u ^ 2) ^ k) := by
  have : IsProbabilityMeasure (euclidLaw b W) := (EuclidNormalize.proof d γ b W hb hW).2.2.1
  obtain ⟨h1, h2⟩ := site_moments hb hW hR y z0 hD hgrad hS hk le_rfl
  have hsub : {z | u < siteDev z0 y z} ⊆ {z | u ^ (2*k) ≤ siteDev z0 y z ^ (2*k)} :=
    fun z hz => pow_le_pow_left₀ hu.le (le_of_lt hz) _
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := euclidLaw b W)
    (ae_of_all _ fun z => pow_nonneg (norm_nonneg _) (2*k)) h1 (u ^ (2*k))
  have hpos : 0 < u ^ (2*k) := pow_pos hu _
  have hreal : (euclidLaw b W).real {z | u ^ (2*k) ≤ siteDev z0 y z ^ (2*k)} ≤
      (momentBase d γ b D S k / u ^ 2) ^ k := by
    rw [div_pow, ← pow_mul, le_div_iff₀ hpos, mul_comm]
    exact hm.trans h2
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal hreal

end

end SigmaModel.ConditionalInterpolation
