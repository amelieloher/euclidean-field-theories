module

public import Phi44Eps.Proofs.S20.Weights.Setting
import Phi44Eps.Proofs.S9.ChainExists.Existence
import Phi44Eps.Proofs.S9.Size.Amplitude
import Phi44Eps.Proofs.S9.Size.Torus
import Phi44Eps.Proofs.S9.Tangent.Response
import Phi44Eps.Proofs.S15.Fluctuations.Size
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Weights.Covariance

/-!
# The size of the weight

Paper `paper/phi44eps.tex`, e.lower.size (line 8794), from Lemma 9.9. Its hypotheses hold on a good torus by part (iii) of Definition 15.2 and by e.vol.row. For `s < t` the factor `(r_t/r_s)^{(3-α)/2}` is `e^{-(3-α)(t-s)/2}`; for `s = t` the law of `h_t` given `h_s = k`
is the unit mass at `k`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace MovingWeights

variable {S : StaticConstants} {G : GoodTorusConstants} {c C : ℝ} {B : LowerBlock} {R : ℝ}

theorem measurable_rho (B : LowerBlock) (t : ℝ) (x : TorusSite B.N) : Measurable fun k : B.Fld => B.ρ t k x :=
  (ObsSize.measurable_amplitudeFrom (X := TorusSite B.N)).const_add 1

theorem isProbabilityMeasure_stepLaw (hB : Facts S G c C B R) (s t : ℝ) (k : B.Fld) : IsProbabilityMeasure (B.stepLaw s t k) :=
  ObsLaws.isProbabilityMeasure_obsLaw hB.param.1 _ _ _

theorem isProbabilityMeasure_obsLaw (hB : Facts S G c C B R) (t : ℝ) : IsProbabilityMeasure (B.obsLaw t) :=
  ObsLaws.isProbabilityMeasure_obsLaw hB.param.1 _ _ _

/-- Moments pass from a chain to the law of the observation. -/
private theorem moment_law (hB : Facts S G c C B R) {T : ℝ≥0∞} {h : B.Fld} (hb : IsChainBase T h) {r : ℝ} (hr : r ∈ chainLengths T) {x : TorusSite B.N} {m : ℕ} {M : ℝ}
    (H : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), IsTorusChain B.N B.ε B.g B.lam T h φ H P →
      HasAmplitudeMoment P (fun ω => torusSourceAmplitude B.N B.ε r x (H r ω)) m M) :
    HasAmplitudeMoment (torusObsLaw B.N B.ε B.g B.lam r T h) (torusSourceAmplitude B.N B.ε r x) m M := by
  obtain ⟨Ω, _, P, φ, H', hch⟩ := observationChainExists.1 B.N B.ε B.g B.lam T h hB.ε_pos.le hB.ε_le hB.param hb
  obtain ⟨h1, h2⟩ := H Ω P φ H' hch
  have hY := hch.measurable_obs r hr
  have hm : Measurable fun k : B.Fld => (1 + torusSourceAmplitude B.N B.ε r x k) ^ m := ((ObsSize.measurable_amplitudeFrom (X := TorusSite B.N)).const_add 1).pow_const m
  rw [← Fluctuations.chain_map_obs hB.ε_pos.le hB.ε_le hB.param hb hch hr]
  exact ⟨(integrable_map_measure hm.aestronglyMeasurable hY.aemeasurable).2 h1, (integral_map hY.aemeasurable hm.aestronglyMeasurable).trans_le h2⟩

/-- **The size of the weight** for one `m`, with a constant that depends on `m`, `c`, `C` and the constants of good tori. -/
theorem exists_size (G : GoodTorusConstants) {c C : ℝ} (hc : 0 < c) (m : ℕ) : ∃ C' : ℝ, 0 < C' ∧ ∀ (S : StaticConstants) (B : LowerBlock) (R : ℝ), Facts S G c C B R →
    ∀ t : ℝ, -1 ≤ t → t ≤ B.last → ∀ x : TorusSite B.N,
      (∀ s : ℝ, -1 ≤ s → s ≤ t → ∀ k : B.Fld, Integrable (fun k' => B.ρ t k' x ^ m) (B.stepLaw s t k) ∧
        ∫ k', B.ρ t k' x ^ m ∂B.stepLaw s t k ≤ C' * (1 + Real.exp (-((3 - B.α) * (t - s) / 2)) * B.ρ s k x) ^ m) ∧
      Integrable (fun k => B.ρ t k x ^ m) (B.obsLaw t) ∧ ∫ k, B.ρ t k x ^ m ∂B.obsLaw t ≤ C' := by
  obtain ⟨_, Cm, hsize⟩ := observationSizeTorus (max G.C ((1 + c⁻¹) * C))
  refine ⟨1 + |Cm m|, by positivity, fun S B R hB t ht1 ht x => ?_⟩
  have hr0 := hB.r_pos
  have htm : t ∈ Set.Icc (-1) B.last := ⟨ht1, ht⟩
  have hlt := B.len_pos hr0 t
  have hexp (s : ℝ) (k : B.Fld) : 1 ≤ 1 + Real.exp (-((3 - B.α) * (t - s) / 2)) * B.ρ s k x :=
    le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (zero_le_one.trans (one_le_rho hr0 s k x)))
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h1 := isProbabilityMeasure_obsLaw hB t
    refine ⟨fun s _ _ k => ?_, by simp only [pow_zero]; exact integrable_const _, by simp⟩
    have h2 := isProbabilityMeasure_stepLaw hB s t k
    exact ⟨by simp only [pow_zero]; exact integrable_const _, by simp⟩
  obtain ⟨h1, h2⟩ := hsize B.N B.ε B.g B.lam hB.ε_pos.le hB.ε_le hB.param hB.good.criticalMass_lt
    (Fluctuations.hasBallMass_of_good ⟨hB.ε_pos.le, hB.ε_le⟩ hB.good (le_max_left _ _))
  refine ⟨fun s hs hst k => ?_, ?_⟩
  · have hls := B.len_pos hr0 s
    have hsm : s ∈ Set.Icc (-1) B.last := ⟨hs, hst.trans ht⟩
    rcases hst.eq_or_lt with rfl | hst
    · have e : B.stepLaw s s k = Measure.dirac k := ObsLaws.obsLaw_self hB.param.1 hls k
      rw [e]
      refine ⟨integrable_dirac (by simp), ?_⟩
      rw [integral_dirac]
      have h3 : B.ρ s k x ^ m ≤ (1 + Real.exp (-((3 - B.α) * (s - s) / 2)) * B.ρ s k x) ^ m :=
        pow_le_pow_left₀ (zero_le_one.trans (one_le_rho hr0 s k x)) (by simp) m
      exact h3.trans (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans (hexp s k)) m) (le_add_of_nonneg_right (abs_nonneg _)))
    · have hlen : B.len t < B.len s := mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) hr0
      have hw := Fluctuations.hasWeightedMass_of_row (C₁ := max G.C ((1 + c⁻¹) * C)) hc hls (le_max_right _ _) (fun x => twoPoint_nonneg hB s x) (hB.row s hsm)
      have hb : IsChainBase (ENNReal.ofReal (B.len s)) k := ⟨ENNReal.ofReal_pos.2 hls, fun h => absurd h ENNReal.ofReal_ne_top⟩
      obtain ⟨h3, h4⟩ := moment_law hB hb ((mem_chainLengths_ofReal hls).2 ⟨hlt, hlen.le⟩) (x := x) (m := m)
        fun Ω _ P φ H hch => ((h1 _ _ k (hB.one_le t htm) hlen (hB.le_side hsm) hw Ω P φ H hch).2 x m hm).1
      refine ⟨h3, h4.trans ?_⟩
      have h5 : (B.len t / B.len s) ^ ((3 - alphaExp B.ε) / 2) = Real.exp (-((3 - B.α) * (t - s) / 2)) := by
        have h6 : B.len t / B.len s = Real.exp (-(t - s)) := by
          rw [div_eq_iff hls.ne', LowerKernel.len_eq_mul B t s, mul_comm]
          congr 2
          ring
        rw [h6, ← Real.exp_mul, LowerBlock.α]
        congr 1
        ring
      rw [h5]
      have h7 : 0 ≤ torusSourceAmplitude B.N B.ε (B.len s) x k := amplitudeFrom_nonneg hls fun _ => norm_nonneg _
      have h8 : 0 ≤ Real.exp (-((3 - B.α) * (t - s) / 2)) := (Real.exp_pos _).le
      refine mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)) (pow_le_pow_left₀ (by positivity) ?_ m) (by positivity) (by positivity)
      have h9 : torusSourceAmplitude B.N B.ε (B.len s) x k ≤ B.ρ s k x := le_add_of_nonneg_left zero_le_one
      gcongr
  · obtain ⟨h3, h4⟩ := moment_law hB (T := ⊤) (h := 0) ⟨ENNReal.zero_lt_top, fun _ => rfl⟩ (mem_chainLengths_top.2 hlt) (x := x) (m := m)
      fun Ω _ P φ H hch => ((h2 _ (hB.one_le t htm) (hB.le_side htm) Ω P φ H hch).2 x m hm).1
    exact ⟨h3, h4.trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))⟩

end MovingWeights

open MovingWeights

/-- **The size of the weight** (e.lower.size, line 8794). -/
theorem weightSize : Phi44Eps.WeightSize.Stmt :=
  forLowerBlocks_of_facts fun S G _ _ _ hc _ m => by
    obtain ⟨C', hC', h⟩ := exists_size G hc m
    exact ⟨C', hC', fun B R hB _ => h S B R hB⟩

end Phi44Eps.Proofs
