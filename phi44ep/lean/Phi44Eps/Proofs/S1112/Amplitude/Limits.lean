module

public import Phi44Eps.Proofs.S1112.Amplitude.Solve
import Phi44Eps.Proofs.S1112.Amplitude.Continuity
import Phi44Eps.Proofs.S1112.Amplitude.Decay
import Phi44Eps.Proofs.S1112.Amplitude.Fixed
import Phi44Eps.Proofs.S1112.Amplitude.Leading
import Phi44Eps.Proofs.S1112.Amplitude.Transforms
import Phi44Eps.Proofs.S1112.Free.Increment
import Phi44Eps.Proofs.S1112.Free.Symbol
import Phi44Eps.Proofs.S1112.Free.Heat

/-!
# The limits of the transforms at a fixed cutoff

As `ε ↓ 0`, at a fixed cutoff `r` and fixed momenta: the transforms of `𝒫_r`, `𝒫°_r` tend to the one of `𝒢_r` at `ε = 0`, those of `𝒱_{2,r}` and `𝒱_{3,r}`, divided by `g_*` and `g_*²`, to their leading terms
(e.ampl.leading, line 4541 of `paper/phi44eps.tex`), and a trace can be passed to the limit under the integral (`tendsto_trace`).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Phi44Eps.Proofs.SmallEps

open CovFlow

variable {C r : ℝ}

/-! ### Numbers -/

theorem limit_eq {f : ℝ → ℝ} {l : Filter ℝ} {a b : ℝ} (h : Tendsto f l (𝓝 a)) (e : a = b) : Tendsto f l (𝓝 b) := e ▸ h

theorem tendsto_rpow (hr : 0 < r) {a : ℝ → ℝ} (ha : ContinuousAt a 0) : Tendsto (fun ε => r ^ a ε) (𝓝[>] 0) (𝓝 (r ^ a 0)) :=
  tendsto_of_continuousAt ((Real.continuousAt_const_rpow hr.ne').comp ha)

theorem tendsto_rpow_neg (hr : 0 < r) : Tendsto (fun ε : ℝ => r ^ (-ε)) (𝓝[>] 0) (𝓝 1) := by
  simpa using tendsto_rpow hr (a := fun ε => -ε) (by fun_prop)

theorem tendsto_rpow_alpha (hr : 0 < r) : Tendsto (fun ε : ℝ => r ^ alphaExp ε) (𝓝[>] 0) (𝓝 (r ^ alphaExp 0)) := tendsto_rpow hr continuous_alphaExp.continuousAt

theorem cutMass_zero_pos (hr : 0 < r) : 0 < cutMass 0 r := FreeField.cutMass_pos zero_lt_one hr

/-- `g_*(ε)/ε → 2π²/9`. -/
theorem tendsto_coupling_div (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Small C ε) : Tendsto (fun ε => fixedCoupling ε / ε) (𝓝[>] 0) (𝓝 (2 * Real.pi ^ 2 / 9)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hS.mono fun ε H => ?_) (by simpa using tendsto_id.const_mul C)
  have h0 := H.pos
  have e : fixedCoupling ε / ε - 2 * Real.pi ^ 2 / 9 = (fixedCoupling ε - 2 * Real.pi ^ 2 / 9 * ε) / ε := by field_simp
  rw [Real.norm_eq_abs, e, abs_div, abs_of_pos h0, div_le_iff₀ h0]
  exact H.coupling.trans_eq (by ring)

theorem tendsto_div_coupling (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Small C ε) : Tendsto (fun ε => ε / fixedCoupling ε) (𝓝[>] 0) (𝓝 (2 * Real.pi ^ 2 / 9)⁻¹) := by
  have := (tendsto_coupling_div hS).inv₀ (by positivity)
  simpa only [inv_div] using this

/-! ### The two covariances -/

theorem tendsto_shifted (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Small C ε) (hr : 0 < r) (q : Space) : Tendsto (fun ε => signedFourier (shiftedCov ε r) q) (𝓝[>] 0) (𝓝 (freeCutFourier 0 r q)) := by
  have h0 : Tendsto (fun ε => signedFourier (shiftedCov ε r) q - freeCutFourier ε r q) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb : Tendsto (fun ε => C * ε ^ 2 * r ^ (alphaExp ε + 2) * ‖q‖ ^ 2) (𝓝[>] 0) (𝓝 (C * 0 ^ 2 * r ^ (alphaExp 0 + 2) * ‖q‖ ^ 2)) :=
      (((tendsto_id.pow 2).const_mul C).mul (tendsto_rpow hr (a := fun ε => alphaExp ε + 2) (by have := continuous_alphaExp; fun_prop))).mul_const _
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hS.mono fun ε H => ?_) (by simpa using hb)
    rw [Real.norm_eq_abs, ← (H.flow.defect hr).2.2 q]
    exact H.defect r hr q
  simpa using h0.add (tendsto_freeCutFourier hr q)

theorem tendsto_P (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Small C ε) (hr : 0 < r) (q : Space) : Tendsto (fun ε => measureFourier (fixedCutCov ε r) q) (𝓝[>] 0) (𝓝 (freeCutFourier 0 r q)) := by
  have h0 : Tendsto (fun ε => signedFourier (shiftedCov ε r) q - measureFourier (fixedCutCov ε r) q) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb : Tendsto (fun ε => 8 * (C * ε) / cutMass ε r) (𝓝[>] 0) (𝓝 (8 * (C * 0) / cutMass 0 r)) :=
      ((tendsto_id.const_mul C).const_mul 8).div (tendsto_cutMass hr) (cutMass_zero_pos hr).ne'
    exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hS.mono fun ε H => H.abs_shifted_sub hr q) (by simpa using hb)
  simpa using (tendsto_shifted hS hr q).sub h0

/-! ### The vertices -/

private theorem chi_le {ε : ℝ} (H : Small C ε) : fixedScaledChi ε ≤ 2 / cutMass ε 1 := div_le_div_of_nonneg_right (by linarith [H.mass_le']) (H.d_pos one_pos).le

private theorem tendsto_chi : Tendsto (fun ε => 2 / cutMass ε 1) (𝓝[>] 0) (𝓝 (2 / cutMass 0 1)) := tendsto_const_nhds.div (tendsto_cutMass one_pos) (cutMass_zero_pos one_pos).ne'

/-- One local vertex at the order `g_*`. -/
theorem tendsto_V₂ (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Small C ε) (hr : 0 < r) {q : Fin 4 → Space} (hq : ∑ i, q i = 0) :
    Tendsto (fun ε => configFourier (fixedCutShape ε 2 r) q / fixedCoupling ε) (𝓝[>] 0) (𝓝 (6 * ∏ i, freeCutFourier 0 r (q i))) := by
  have h1 : Tendsto (fun ε => 6 * r ^ (-ε) * ∏ i, measureFourier (fixedCutCov ε r) (q i)) (𝓝[>] 0) (𝓝 (6 * 1 * ∏ i, freeCutFourier 0 r (q i))) :=
    ((tendsto_rpow_neg hr).const_mul 6).mul (tendsto_finsetProd _ fun i _ => tendsto_P hS hr (q i))
  have h0 : Tendsto (fun ε => configFourier (fixedCutShape ε 2 r) q / fixedCoupling ε - 6 * r ^ (-ε) * ∏ i, measureFourier (fixedCutCov ε r) (q i)) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb : Tendsto (fun ε => (2 / cutMass ε 1) ^ 4 * (r ^ (-ε) * (r ^ alphaExp ε) ^ 4) * (testSize r q * (C * ε))) (𝓝[>] 0)
        (𝓝 ((2 / cutMass 0 1) ^ 4 * (1 * (r ^ alphaExp 0) ^ 4) * (testSize r q * (C * 0)))) :=
      ((tendsto_chi.pow 4).mul ((tendsto_rpow_neg hr).mul ((tendsto_rpow_alpha hr).pow 4))).mul ((tendsto_id.const_mul C).const_mul _)
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hS.mono fun ε H => ?_) (by simpa using hb)
    have hg := H.coupling_pos
    have hL : 0 < testSize r q := one_pos.trans_le (one_le_testSize hr q)
    have hC : 0 < C := one_pos.trans_le H.one_le
    have hε := H.pos
    have hχ := H.chi_pos
    have e : configFourier (fixedCutShape ε 2 r) q / fixedCoupling ε - 6 * r ^ (-ε) * ∏ i, measureFourier (fixedCutCov ε r) (q i) =
        (configFourier (fixedCutShape ε 2 r) q - 6 * fixedCoupling ε * r ^ (-ε) * ∏ i, measureFourier (fixedCutCov ε r) (q i)) / fixedCoupling ε := by field_simp
    rw [e, Real.norm_eq_abs, abs_div, abs_of_pos hg, div_le_iff₀ hg]
    refine (H.quartic_leading hr hq).trans ?_
    have e2 : (2 / cutMass ε 1) ^ 4 * (r ^ (-ε) * (r ^ alphaExp ε) ^ 4) * (testSize r q * (C * ε)) * fixedCoupling ε =
        (2 / cutMass ε 1) ^ 4 * (r ^ (-ε) * (r ^ alphaExp ε) ^ 4) * (testSize r q * (C * (ε * fixedCoupling ε))) := by ring
    rw [e2]
    have h3 : ε ^ 2 ≤ ε * fixedCoupling ε := by rw [sq]; exact mul_le_mul_of_nonneg_left H.coupling_bounds.1 hε.le
    have h4 := chi_le H
    gcongr
  simpa using h0.add h1

/-- Two local vertices at the order `g_*²`. -/
theorem tendsto_V₃ (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Small C ε) (hr : 0 < r) {q : Fin 6 → Space} (hq : ∑ i, q i = 0) :
    Tendsto (fun ε => configFourier (fixedCutShape ε 3 r) q / fixedCoupling ε ^ 2) (𝓝[>] 0) (𝓝 (36 * ∑ B ∈ tripleSplits, (∏ i, freeCutFourier 0 r (q i)) * freeCutFourier 0 r (∑ i ∈ B, q i))) := by
  have h1 : Tendsto (fun ε => 36 * (r ^ (-ε)) ^ 2 * ∑ B ∈ tripleSplits, (∏ i, measureFourier (fixedCutCov ε r) (q i)) * measureFourier (fixedCutCov ε r) (∑ i ∈ B, q i)) (𝓝[>] 0)
      (𝓝 (36 * 1 ^ 2 * ∑ B ∈ tripleSplits, (∏ i, freeCutFourier 0 r (q i)) * freeCutFourier 0 r (∑ i ∈ B, q i))) :=
    (((tendsto_rpow_neg hr).pow 2).const_mul 36).mul (tendsto_finsetSum _ fun B _ => (tendsto_finsetProd _ fun i _ => tendsto_P hS hr (q i)).mul (tendsto_P hS hr _))
  have h0 : Tendsto (fun ε => configFourier (fixedCutShape ε 3 r) q / fixedCoupling ε ^ 2 -
      36 * (r ^ (-ε)) ^ 2 * ∑ B ∈ tripleSplits, (∏ i, measureFourier (fixedCutCov ε r) (q i)) * measureFourier (fixedCutCov ε r) (∑ i ∈ B, q i)) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb : Tendsto (fun ε => (2 / cutMass ε 1) ^ 6 * ((r ^ (-ε)) ^ 2 * (r ^ alphaExp ε) ^ 7) * (testSize r q * (C * ε))) (𝓝[>] 0)
        (𝓝 ((2 / cutMass 0 1) ^ 6 * (1 ^ 2 * (r ^ alphaExp 0) ^ 7) * (testSize r q * (C * 0)))) :=
      ((tendsto_chi.pow 6).mul (((tendsto_rpow_neg hr).pow 2).mul ((tendsto_rpow_alpha hr).pow 7))).mul ((tendsto_id.const_mul C).const_mul _)
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hS.mono fun ε H => ?_) (by simpa using hb)
    have hg := H.coupling_pos
    have hL : 0 < testSize r q := one_pos.trans_le (one_le_testSize hr q)
    have hC : 0 < C := one_pos.trans_le H.one_le
    have hε := H.pos
    have hχ := H.chi_pos
    have h2 := H.sextic_leading hr hq
    generalize ∑ B ∈ tripleSplits, (∏ i, measureFourier (fixedCutCov ε r) (q i)) * measureFourier (fixedCutCov ε r) (∑ i ∈ B, q i) = T at h2 ⊢
    have e : configFourier (fixedCutShape ε 3 r) q / fixedCoupling ε ^ 2 - 36 * (r ^ (-ε)) ^ 2 * T =
        (configFourier (fixedCutShape ε 3 r) q - 36 * fixedCoupling ε ^ 2 * (r ^ (-ε)) ^ 2 * T) / fixedCoupling ε ^ 2 := by field_simp
    rw [e, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hg 2), div_le_iff₀ (pow_pos hg 2)]
    refine h2.trans ?_
    have e2 : (2 / cutMass ε 1) ^ 6 * ((r ^ (-ε)) ^ 2 * (r ^ alphaExp ε) ^ 7) * (testSize r q * (C * ε)) * fixedCoupling ε ^ 2 =
        (2 / cutMass ε 1) ^ 6 * ((r ^ (-ε)) ^ 2 * (r ^ alphaExp ε) ^ 7) * (testSize r q * (C * (ε * fixedCoupling ε ^ 2))) := by ring
    rw [e2]
    have h3 : ε ^ 3 ≤ ε * fixedCoupling ε ^ 2 := by
      rw [pow_succ' ε 2]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le H.coupling_bounds.1 2) hε.le
    have h4 := chi_le H
    gcongr
  simpa using h0.add h1

/-- The transforms of the vertices are bounded, uniformly in the momenta. -/
theorem exists_abs_V_le (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Small C ε) (hr : 0 < r) {n : ℕ} (hn : n = 2 ∨ n = 3) :
    ∃ B : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q : Fin (2 * n) → Space, |configFourier (fixedCutShape ε n r) q / fixedCoupling ε ^ (n - 1)| ≤ B := by
  have ht : Tendsto (fun ε => r ^ (n * alphaExp ε + 3 * (n - 1))) (𝓝[>] 0) (𝓝 (r ^ (n * alphaExp 0 + 3 * ((n : ℝ) - 1)))) :=
    tendsto_rpow hr (a := fun ε => n * alphaExp ε + 3 * ((n : ℝ) - 1)) (by have := continuous_alphaExp; fun_prop)
  refine ⟨(r ^ (n * alphaExp 0 + 3 * ((n : ℝ) - 1)) + 1) * C, ?_⟩
  filter_upwards [hS, ht.eventually_le_const (lt_add_one _)] with ε H hle q
  have := H.finV n (by omega) 1
  have hC : 0 < C := one_pos.trans_le H.one_le
  have hg := H.coupling_pos
  have hε := H.pos
  have h1 : (fixedCutShape ε n 1).real univ ≤ C * ε ^ (n - 1) := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans ?_ (H.momentV n hn))
    calc fixedCutShape ε n 1 univ = ∫⁻ _, 1 ∂fixedCutShape ε n 1 := by simp
      _ ≤ _ := lintegral_mono fun z => by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))
  have h2 : |configFourier (fixedCutShape ε n 1) (r • q)| ≤ C * fixedCoupling ε ^ (n - 1) :=
    ((abs_configFourier_le _ _).trans h1).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le H.coupling_bounds.1 _) hC.le)
  rw [abs_div, abs_of_pos (pow_pos hg _), div_le_iff₀ (pow_pos hg _), H.V_scale hr, abs_mul, abs_of_nonneg (by positivity), mul_assoc]
  exact mul_le_mul hle h2 (abs_nonneg _) (by positivity)

/-! ### The trace -/

/-- A trace passes to the limit. The limit is integrable. -/
theorem tendsto_trace (hr : 0 < r) {f : ℝ → Space → ℝ} {f₀ : Space → ℝ} {B : ℝ} (hf : ∀ k, Tendsto (fun ε => f ε k) (𝓝[>] 0) (𝓝 (f₀ k)))
    (hm : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (f ε) volume) (hB : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k, |f ε k| ≤ B) :
    Integrable (fun k => cutDensityFourier 0 r k * f₀ k) ∧
      Tendsto (fun ε => (2 * Real.pi)⁻¹ ^ 3 * ∫ k : Space, cutDensityFourier ε r k * f ε k) (𝓝[>] 0) (𝓝 ((2 * Real.pi)⁻¹ ^ 3 * ∫ k : Space, cutDensityFourier 0 r k * f₀ k)) := by
  classical
  have hm0 : AEStronglyMeasurable f₀ volume := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0 : ℝ)) (f := fun ε k => if AEStronglyMeasurable (f ε) volume then f ε k else 0) (fun ε => ?_) (.of_forall fun k => ?_)
    · by_cases h : AEStronglyMeasurable (f ε) volume
      · simp only [h, ite_true]
      · simpa only [h, ite_false] using aestronglyMeasurable_const
    · exact (hf k).congr' (hm.mono fun ε h => by simp only [h, ite_true])
  have hB0 (k : Space) : |f₀ k| ≤ B := le_of_tendsto (hf k).abs (hB.mono fun ε h => h k)
  refine ⟨(integrable_cutDensityFourier 0 hr).mul_bdd hm0 (.of_forall hB0), ?_⟩
  have hA : Tendsto (fun ε => alphaExp ε * cutMass ε r) (𝓝[>] 0) (𝓝 (alphaExp 0 * cutMass 0 r)) := (tendsto_of_continuousAt continuous_alphaExp.continuousAt).mul (tendsto_cutMass hr)
  refine (tendsto_integral_filter_of_dominated_convergence (fun k => (alphaExp 0 * cutMass 0 r + 1) * Real.exp (-(r ^ 2 * ‖k‖ ^ 2)) * B) (hm.mono fun ε h => ?_) ?_ ?_
    (.of_forall fun k => (tendsto_cutDensityFourier hr k).mul (hf k))).const_mul _
  · exact (integrable_cutDensityFourier ε hr).aestronglyMeasurable.mul h
  · filter_upwards [hB, hA.eventually_le_const (lt_add_one _), eventually_range one_pos] with ε h1 h2 h3
    refine .of_forall fun k => ?_
    have h4 : 0 ≤ alphaExp ε * cutMass ε r := mul_nonneg (by rw [alphaExp_eq]; linarith [h3.1]) (FreeField.cutMass_pos h3.2 hr).le
    rw [Real.norm_eq_abs, abs_mul, cutDensityFourier, abs_mul, abs_of_nonneg h4, Real.abs_exp]
    exact mul_le_mul (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)) (h1 k) (abs_nonneg _) (mul_nonneg (h4.trans h2) (Real.exp_nonneg _))
  · exact ((FreeField.integrable_gauss (b := r ^ 2) (by positivity)).const_mul _).mul_const _

end Phi44Eps.Proofs.SmallEps
