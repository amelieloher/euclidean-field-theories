module

public import Phi44Eps.Statements.S20.GainStatements
public import Phi44Eps.Proofs.S20.Free.Pathwise
import Phi44Eps.Proofs.S15.Fluctuations.Size
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Weights.Size
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The moments of the time integral of the weight

Paper `paper/phi44eps.tex`, the proof of Lemma 20.9 (line 8984: "Minkowski's inequality"). For a process `f_s ≥ 0` with continuous paths and `E[f_s^m] ≤ M`, and a weight `κ ≥ 0` with `∫₀ᵗ κ ≤ K`, we have
`E[(∫₀ᵗ κ_s f_s ds)^m] ≤ K^m M` (`moment_integral_le`): Jensen's inequality and Fubini's theorem. With e.lower.size this bounds the moments of `Z_t(x)` of `Free/Pathwise.lean`, given `h_0 = k` (`moment_weightInt_le`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.LowerFree

/-! ### An abstract bound -/

/-- Jensen's inequality for the powers and a weight of mass at most `K`. -/
theorem pow_integral_le {κ f : ℝ → ℝ} {t K : ℝ} (ht : 0 ≤ t) (hκ : ContinuousOn κ (Icc 0 t)) (hκ0 : ∀ s, 0 ≤ κ s) (hf : ContinuousOn f (Icc 0 t)) (hf0 : ∀ s, 0 ≤ f s) (hK : 0 < K)
    (hκK : ∫ s in (0 : ℝ)..t, κ s ≤ K) (n : ℕ) :
    (∫ s in (0 : ℝ)..t, κ s * f s) ^ (n + 1) ≤ K ^ n * ∫ s in (0 : ℝ)..t, κ s * f s ^ (n + 1) := by
  have hi {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 t)) : IntervalIntegrable g volume 0 t := ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le ht])
  set Z := ∫ s in (0 : ℝ)..t, κ s * f s with hZ
  have hZ0 : 0 ≤ Z := intervalIntegral.integral_nonneg ht fun s _ => mul_nonneg (hκ0 s) (hf0 s)
  set a := Z / K with ha
  have ha0 : 0 ≤ a := div_nonneg hZ0 hK.le
  have haZ : Z = K * a := by rw [ha]; field_simp
  have htan (x : ℝ) (hx : 0 ≤ x) : (n + 1) * a ^ n * x - n * a ^ (n + 1) ≤ x ^ (n + 1) := by
    rcases ha0.eq_or_lt with h | h
    · rw [← h]
      rcases n with _ | n
      · simp
      · simpa using pow_nonneg hx _
    · have h1 := one_add_mul_le_pow (a := x / a - 1) (by linarith [div_nonneg hx h.le]) (n + 1)
      rw [add_sub_cancel, div_pow, le_div_iff₀ (pow_pos h _)] at h1
      refine le_trans (le_of_eq ?_) h1
      push_cast
      field_simp
      ring
  have h1 : ∫ s in (0 : ℝ)..t, ((n + 1) * a ^ n * (κ s * f s) - n * a ^ (n + 1) * κ s) ≤ ∫ s in (0 : ℝ)..t, κ s * f s ^ (n + 1) := by
    refine intervalIntegral.integral_mono_on ht (((hi (hκ.mul hf)).const_mul _).sub ((hi hκ).const_mul _)) (hi (hκ.mul (hf.pow _))) fun s _ => ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (htan (f s) (hf0 s)) (hκ0 s))
    ring
  have i1 : IntervalIntegrable (fun s => (n + 1) * a ^ n * (κ s * f s)) volume 0 t := (hi (hκ.mul hf)).const_mul _
  have i2 : IntervalIntegrable (fun s => n * a ^ (n + 1) * κ s) volume 0 t := (hi hκ).const_mul _
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← hZ] at h1
  have h2 : (n : ℝ) * a ^ (n + 1) * ∫ s in (0 : ℝ)..t, κ s ≤ n * a ^ (n + 1) * K := mul_le_mul_of_nonneg_left hκK (by positivity)
  calc Z ^ (n + 1) = K ^ n * ((n + 1) * a ^ n * Z - n * a ^ (n + 1) * K) := by rw [haZ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hK.le n)

/-- **The moments of a time integral.** -/
theorem moment_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f : ℝ → Ω → ℝ} {κ : ℝ → ℝ} {t K M : ℝ} (ht : 0 ≤ t) (hκ : Continuous κ)
    (hκ0 : ∀ s, 0 ≤ κ s) (hK : 0 < K) (hκK : ∫ s in (0 : ℝ)..t, κ s ≤ K) (hf : ∀ᵐ ω ∂P, ContinuousOn (fun s => f s ω) (Ici 0)) (hfm : ∀ s, 0 ≤ s → Measurable (f s)) (hf0 : ∀ s ω, 0 ≤ f s ω)
    (n : ℕ) (hM : ∀ s ∈ Icc 0 t, Integrable (fun ω => f s ω ^ (n + 1)) P ∧ ∫ ω, f s ω ^ (n + 1) ∂P ≤ M) :
    Integrable (fun ω => (∫ s in (0 : ℝ)..t, κ s * f s ω) ^ (n + 1)) P ∧ ∫ ω, (∫ s in (0 : ℝ)..t, κ s * f s ω) ^ (n + 1) ∂P ≤ K ^ (n + 1) * M := by
  classical
  obtain ⟨A, hAs, hAm, hAP⟩ := exists_measurable_superset_of_null (ae_iff.1 hf)
  have hA : ∀ᵐ ω ∂P, ω ∉ A := measure_eq_zero_iff_ae_notMem.1 hAP
  let g : ℝ → Ω → ℝ := fun s ω => if ω ∈ A then 0 else f (max s 0) ω
  have hgc (ω : Ω) : Continuous fun s => g s ω := by
    by_cases h : ω ∈ A
    · simp only [g, ite_eq_left h]
      exact continuous_const
    · simp only [g, ite_eq_right h]
      have h1 : ContinuousOn (fun s => f s ω) (Ici 0) := by
        by_contra h2
        exact h (hAs h2)
      exact h1.comp_continuous (by fun_prop) fun s => le_max_right s 0
  have hgm (s : ℝ) : Measurable (g s) := Measurable.ite hAm measurable_const (hfm _ (le_max_right s 0))
  have hg0 (s : ℝ) (ω : Ω) : 0 ≤ g s ω := by
    simp only [g]
    split_ifs
    exacts [le_rfl, hf0 _ _]
  have hj : StronglyMeasurable (Function.uncurry g) := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hgc fun s => (hgm s).stronglyMeasurable
  have hgf {ω : Ω} (hω : ω ∉ A) {s : ℝ} (hs : 0 ≤ s) : g s ω = f s ω := by simp only [g, ite_eq_right hω, max_eq_left hs]
  have hgM (s : ℝ) (hs : s ∈ Icc 0 t) : Integrable (fun ω => g s ω ^ (n + 1)) P ∧ ∫ ω, g s ω ^ (n + 1) ∂P ≤ M := by
    have h : (fun ω => f s ω ^ (n + 1)) =ᵐ[P] fun ω => g s ω ^ (n + 1) := hA.mono fun ω hω => by simp only [hgf hω hs.1]
    exact ⟨(hM s hs).1.congr h, (integral_congr_ae h).symm.trans_le (hM s hs).2⟩
  have hM0 : 0 ≤ M := (integral_nonneg fun ω => pow_nonneg (hg0 0 ω) _).trans (hgM 0 ⟨le_rfl, ht⟩).2
  have hκi : IntervalIntegrable κ volume 0 t := hκ.intervalIntegrable 0 t
  -- the double integral
  have hF : StronglyMeasurable (Function.uncurry fun s ω => κ s * g s ω ^ (n + 1)) := (hκ.stronglyMeasurable.comp_measurable measurable_fst).mul (hj.pow (n + 1))
  have hin (s : ℝ) (hs : s ∈ Ioc 0 t) : ∫ ω, ‖κ s * g s ω ^ (n + 1)‖ ∂P ≤ κ s * M := by
    simp only [Real.norm_of_nonneg (mul_nonneg (hκ0 s) (pow_nonneg (hg0 s _) _))]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hgM s ⟨hs.1.le, hs.2⟩).2 (hκ0 s)
  have hint : Integrable (Function.uncurry fun s ω => κ s * g s ω ^ (n + 1)) ((volume.restrict (Ioc 0 t)).prod P) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs => (hgM s ⟨hs.1.le, hs.2⟩).1.const_mul (κ s))
    · refine Integrable.mono' ((hκi.1).mul_const M) hF.norm.integral_prod_right.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs => ?_))
      rw [Real.norm_of_nonneg (integral_nonneg fun ω => norm_nonneg _)]
      exact hin s hs
  have hJ : Integrable (fun ω => ∫ s in (0 : ℝ)..t, κ s * g s ω ^ (n + 1)) P := by
    simp only [intervalIntegral.integral_of_le ht]
    exact hint.integral_prod_right
  have hJb : ∫ ω, (∫ s in (0 : ℝ)..t, κ s * g s ω ^ (n + 1)) ∂P ≤ K * M := by
    simp only [intervalIntegral.integral_of_le ht]
    rw [← integral_integral_swap hint, ← intervalIntegral.integral_of_le ht]
    calc ∫ s in (0 : ℝ)..t, (∫ ω, κ s * g s ω ^ (n + 1) ∂P) ≤ ∫ s in (0 : ℝ)..t, κ s * M := by
          refine intervalIntegral.integral_mono_on_of_le_Ioo ht ?_ (hκi.mul_const M) fun s hs => ?_
          · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
            exact hint.integral_prod_left
          · rw [integral_const_mul]
            exact mul_le_mul_of_nonneg_left (hgM s ⟨hs.1.le, hs.2.le⟩).2 (hκ0 s)
      _ = (∫ s in (0 : ℝ)..t, κ s) * M := intervalIntegral.integral_mul_const _ _
      _ ≤ K * M := mul_le_mul_of_nonneg_right hκK hM0
  -- Jensen
  have hZ (ω : Ω) : (∫ s in (0 : ℝ)..t, κ s * g s ω) ^ (n + 1) ≤ K ^ n * ∫ s in (0 : ℝ)..t, κ s * g s ω ^ (n + 1) :=
    pow_integral_le ht hκ.continuousOn hκ0 (hgc ω).continuousOn (fun s => hg0 s ω) hK hκK n
  have hZ0 (ω : Ω) : 0 ≤ (∫ s in (0 : ℝ)..t, κ s * g s ω) ^ (n + 1) := pow_nonneg (intervalIntegral.integral_nonneg ht fun s _ => mul_nonneg (hκ0 s) (hg0 s ω)) _
  have hZm : StronglyMeasurable fun ω => (∫ s in (0 : ℝ)..t, κ s * g s ω) ^ (n + 1) := by
    simp only [intervalIntegral.integral_of_le ht]
    have h1 : StronglyMeasurable (Function.uncurry fun s ω => κ s * g s ω) := (hκ.stronglyMeasurable.comp_measurable measurable_fst).mul hj
    exact (StronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc 0 t)) h1).pow _
  have hZi : Integrable (fun ω => (∫ s in (0 : ℝ)..t, κ s * g s ω) ^ (n + 1)) P :=
    Integrable.mono' (hJ.const_mul (K ^ n)) hZm.aestronglyMeasurable (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (hZ0 ω)]; exact hZ ω)
  have he : (fun ω => (∫ s in (0 : ℝ)..t, κ s * g s ω) ^ (n + 1)) =ᵐ[P] fun ω => (∫ s in (0 : ℝ)..t, κ s * f s ω) ^ (n + 1) := by
    refine hA.mono fun ω hω => ?_
    simp only
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    simp only [hgf hω hs.1]
  refine ⟨hZi.congr he, ?_⟩
  rw [← integral_congr_ae he]
  calc _ ≤ ∫ ω, K ^ n * (∫ s in (0 : ℝ)..t, κ s * g s ω ^ (n + 1)) ∂P := integral_mono hZi (hJ.const_mul _) hZ
    _ ≤ K ^ n * (K * M) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hJb (pow_nonneg hK.le n)
    _ = _ := by ring

/-! ### The moments of `Z_t(x)` -/

open LowerKernel MovingWeights

variable {B : LowerBlock}

private theorem integral_exp_le {a t : ℝ} (ha : 1 / 2 ≤ a) : ∫ s in (0 : ℝ)..t, Real.exp (-(a * (t - s))) ≤ 2 := by
  have ha0 : 0 < a := by linarith
  have h (s : ℝ) : HasDerivAt (fun s => Real.exp (-(a * (t - s))) / a) (Real.exp (-(a * (t - s)))) s := by
    have h1 : HasDerivAt (fun s => -(a * (t - s))) a s := (((hasDerivAt_id s).const_sub t).const_mul a).neg.congr_deriv (by ring)
    exact (h1.exp.div_const a).congr_deriv (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s) ((by fun_prop : Continuous fun s => Real.exp (-(a * (t - s)))).intervalIntegrable 0 t), sub_self, mul_zero, neg_zero,
    Real.exp_zero]
  have h2 : 1 / a ≤ 2 := by rw [div_le_iff₀ ha0]; linarith
  linarith [div_nonneg (Real.exp_pos (-(a * (t - 0)))).le ha0.le]

/-- The law of `h_s` for the chain with the base `(r_0, k)`. -/
theorem map_path (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀) {k : B.Fld} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld}
    (hch : B.IsChainFrom 0 k φ H P) {s : ℝ} (hs : 0 ≤ s) : Measurable (H (B.len s)) ∧ P.map (H (B.len s)) = B.stepLaw 0 s k := by
  have h0 := B.len_pos hr 0
  have hb : IsChainBase (.ofReal (B.len 0)) k := ⟨ENNReal.ofReal_pos.2 h0, fun h => absurd h ENNReal.ofReal_ne_top⟩
  have hm : B.len s ∈ chainLengths (.ofReal (B.len 0)) := ⟨B.len_pos hr s, ENNReal.ofReal_le_ofReal (len_anti hr hs)⟩
  exact ⟨hch.measurable_obs _ hm, Fluctuations.chain_map_obs hε.le hε1 hg hb hch hm⟩

/-- **The moments of `Z_t(x)` given `h_0 = k`**: `E[Z_t(x)^m] ≤ 2^m C (2 ρ_0(x))^{9m}`, `m = n + 1`. -/
theorem moment_weightInt_le (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀) {k : B.Fld} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld} (hch : B.IsChainFrom 0 k φ H P) (hc : ∀ᵐ ω ∂P, ContinuousOn (B.path H ω) (Ici 0)) {t C : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C) (n : ℕ) (x : TorusSite B.N)
    (hS : ∀ s ∈ Icc 0 t, Integrable (fun k' => B.ρ s k' x ^ (9 * (n + 1))) (B.stepLaw 0 s k) ∧
      ∫ k', B.ρ s k' x ^ (9 * (n + 1)) ∂B.stepLaw 0 s k ≤ C * (1 + Real.exp (-((3 - B.α) * (s - 0) / 2)) * B.ρ 0 k x) ^ (9 * (n + 1))) :
    Integrable (fun ω => weightInt B (B.path H ω) t x ^ (n + 1)) P ∧ ∫ ω, weightInt B (B.path H ω) t x ^ (n + 1) ∂P ≤ 2 ^ (n + 1) * (C * (2 * B.ρ 0 k x) ^ (9 * (n + 1))) := by
  have hα := alpha_bounds hε hε1
  have hρ0 := one_le_rho hr 0 k x
  refine moment_integral_le (f := fun s ω => B.ρ s (B.path H ω s) x ^ 9) ht (by fun_prop) (fun s => (Real.exp_pos _).le) two_pos (integral_exp_le (by linarith)) ?_ ?_ ?_ n fun s hs => ?_
  · exact hc.mono fun ω hω => (continuousOn_rho hr hω x).pow 9
  · exact fun s hs => ((measurable_rho B s x).comp (map_path hε hε1 hg hr hch hs).1).pow_const 9
  · exact fun s ω => pow_nonneg (zero_le_one.trans (one_le_rho hr s _ x)) 9
  · obtain ⟨hm, hl⟩ := map_path hε hε1 hg hr hch hs.1
    obtain ⟨h1, h2⟩ := hS s hs
    rw [← hl] at h1 h2
    have hms : AEStronglyMeasurable (fun k' => B.ρ s k' x ^ (9 * (n + 1))) (P.map (H (B.len s))) := ((measurable_rho B s x).pow_const _).aestronglyMeasurable
    rw [integral_map hm.aemeasurable hms] at h2
    simp only [← pow_mul]
    refine ⟨(integrable_map_measure hms hm.aemeasurable).1 h1, h2.trans ?_⟩
    have h3 : Real.exp (-((3 - B.α) * (s - 0) / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hs.1])
    have h4 := Real.exp_pos (-((3 - B.α) * (s - 0) / 2))
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hC
    nlinarith

end Phi44Eps.Proofs.LowerFree
