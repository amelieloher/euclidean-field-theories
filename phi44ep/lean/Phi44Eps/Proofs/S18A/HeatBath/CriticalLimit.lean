module

public import Phi44Eps.Statements.S18A.HeatBathStatements
import Phi44Eps.Proofs.Foundations.HeatBath.CondExp
import Phi44Eps.Proofs.Foundations.HeatBath.Matrix
import Phi44Eps.Proofs.Foundations.HeatBathForm.Spectrum
import Phi44Eps.Proofs.Foundations.LaplaceTransforms.Limits
import Phi44Eps.Proofs.S15.Correlation.Kernel
import Phi44Eps.Proofs.S15.LocalLimits.Main
import Phi44Eps.Proofs.S15.LocalLimits.Moments
import Phi44Eps.Proofs.S15.LocalLimits.Pairing
import Phi44Eps.Proofs.S15.LocalLimits.Source
import Phi44Eps.Proofs.S18A.HeatBath.KernelLimit
import Phi44Eps.Proofs.S18A.HeatBath.Schur
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.Limits.Torus
import Phi44Eps.Proofs.S5.Threshold.Finite
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Lemma A.2(iii): the critical limit of the response

Paper `paper/phi44eps.tex`, `l.heatbath.facts`(iii), lines 9368 and 9398–9412. The response is `∫₀^∞ κ e^{-κt} ⟨v, I_t v⟩ dt` with `0 ≤ ⟨v, I_t v⟩ ≤ b t |v|²`, and `⟨v, I_t v⟩` converges for
every `t` (`KernelLimit.lean`). Dominated convergence needs a filter with a countable basis, and the critical limit is an iterated limit without one. But the convergence of `⟨v, I_t v⟩` uses
only countably many conditions, the convergence of the parameters and of the moments of finitely many spins, and these define a coarser filter with a countable basis
(`exists_countable_localLimit`). The limits are Stieltjes transforms by Helly's theorem (`stieltjesTransformLimit`).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace IsingResponse

open HeatBath

variable {l : Filter (ℝ × ℕ+)} {ε lam : ℝ} {m : Finset Site → ℝ}

/-! ### The time integral -/

private theorem integrableOn_mul_exp {κ : ℝ} (hκ : 0 < κ) : IntegrableOn (fun t : ℝ => t * Real.exp (-κ * t)) (Ioi 0) := by
  simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (by norm_num) one_pos hκ

private theorem exists_tendsto_response [l.IsCountablyGenerated] (H : HasLocalLimit l ε lam m) {v : ∀ q : ℝ × ℕ+, TorusField q.2} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ q, sqNorm (v q) ≤ M) (hlim : ∀ t : ℝ, 0 ≤ t → ∃ I, Tendsto (fun q : ℝ × ℕ+ => torusDelayForm q.2 ε q.1 (v q) t) l (𝓝 I)) {κ : ℝ} (hκ : 0 < κ) :
    ∃ S, Tendsto (fun q : ℝ × ℕ+ => torusHeatBathResponse ε q.1 q.2 κ (v q)) l (𝓝 S) := by
  choose! I hI using hlim
  have hmass : ∀ᶠ q : ℝ × ℕ+ in l, q.1 < 0 ∧ -q.1 ≤ -lam + 1 := by
    filter_upwards [H.mass.eventually_lt_const H.neg, H.mass.eventually_const_lt (sub_one_lt lam)] with q h1 h2
    exact ⟨h1, by linarith⟩
  have hw (t : ℝ) : 0 ≤ κ * Real.exp (-κ * t) := mul_nonneg hκ.le (Real.exp_pos _).le
  have h : Tendsto (fun q : ℝ × ℕ+ => ∫ t in Ioi (0 : ℝ), κ * Real.exp (-κ * t) * torusDelayForm q.2 ε q.1 (v q) t) l
      (𝓝 (∫ t in Ioi (0 : ℝ), κ * Real.exp (-κ * t) * I t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => κ * ((-lam + 1) * M) * (t * Real.exp (-κ * t))) ?_ ?_ ((integrableOn_mul_exp hκ).const_mul _) ?_
    · exact hmass.mono fun q hq => (torusResponse_eq H.range hq.1 (v q) hκ).1.aestronglyMeasurable
    · refine hmass.mono fun q hq => (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      have ht0 : 0 ≤ t := le_of_lt ht
      obtain ⟨h1, h2⟩ := torusDelayForm_mem H.range hq.1 (v q) ht0
      rw [Real.norm_of_nonneg (mul_nonneg (hw t) h1)]
      have h3 : t * (-q.1 * sqNorm (v q)) ≤ t * ((-lam + 1) * M) :=
        mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (hM q) (neg_pos.2 hq.1).le).trans (mul_le_mul_of_nonneg_right hq.2 hM0)) ht0
      calc _ ≤ κ * Real.exp (-κ * t) * (t * ((-lam + 1) * M)) := mul_le_mul_of_nonneg_left (h2.trans h3) (hw t)
        _ = _ := by ring
    · exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => (hI t (le_of_lt ht)).const_mul _)
  exact ⟨_, h.congr' (hmass.mono fun q hq => (torusResponse_eq H.range hq.1 (v q) hκ).2.symm)⟩

/-! ### The critical limit -/

/-- The conditions of `HasLocalLimit` are countably many. -/
private theorem exists_countable_localLimit (H : HasLocalLimit l ε lam m) : ∃ l' : Filter (ℝ × ℕ+), l'.IsCountablyGenerated ∧ l ≤ l' ∧ HasLocalLimit l' ε lam m := by
  let F : ℝ × ℕ+ → Finset Site → ℝ := fun q S => ∫ φ, ∏ u ∈ S, φ (torusProj q.2 u) ∂torusLaw q.2 ε ⊤ q.1 0 0
  have hF : Tendsto F l (𝓝 m) := tendsto_pi_nhds.2 H.moments
  refine ⟨comap Prod.fst (𝓝 lam) ⊓ comap (fun q : ℝ × ℕ+ => (q.2 : ℕ)) atTop ⊓ comap F (𝓝 m), inferInstance,
    le_inf (le_inf H.mass.le_comap H.side.le_comap) hF.le_comap, ⟨H.range, H.neg, ?_, ?_, fun S => ?_⟩⟩
  · exact tendsto_comap.mono_left (inf_le_left.trans inf_le_left)
  · exact tendsto_comap.mono_left (inf_le_left.trans inf_le_right)
  · exact tendsto_pi_nhds.1 (tendsto_comap.mono_left inf_le_right : Tendsto F _ (𝓝 m)) S

/-- The laws on the tori have a local limit in the critical limit. -/
private theorem hasLocalLimit_critical (hε : ε ∈ Ioc (0 : ℝ) (1 / 5)) : ∃ m, HasLocalLimit (criticalLimit ε ⊤) ε (criticalMass ε ⊤) m := by
  have hε' : ε ∈ Icc (0 : ℝ) (1 / 5) := ⟨hε.1.le, hε.2⟩
  have hloc := (criticalLimitOfMoments ε hε ⊤ ENNReal.zero_lt_top).2.1
  refine ⟨fun S => ∫ φ, ∏ u ∈ S, φ u ∂criticalLaw ε ⊤, hε', neg_pos.1 ((susceptibilityThresholdFinite ε hε' ⊤ ENNReal.zero_lt_top).2.2.2 rfl).1,
    LocalLimits.tendsto_criticalLimit_fst.mono_right nhdsWithin_le_nhds, LocalLimits.tendsto_criticalLimit_snd, fun S => ?_⟩
  refine ((GrowingSource.isLocal_prod S fun u => GrowingSource.isLocal_apply u).tendsto_integral hloc).congr' ?_
  filter_upwards [Limits.eventually_cube (LocalLimits.tendsto_criticalLimit_snd (ε := ε) (g := ⊤)) S] with q hq
  have h := Limits.spinMoment_torusFieldLaw (N := q.2) (ε := ε) (g := ⊤) (lam := q.1) (R := ⊤) S (x := fun u => u) hq
  rw [LocalLimits.torusCutLawTop_top] at h
  exact h

/-- The response of a bounded family of waves converges, and the limit is a Stieltjes transform. -/
private theorem response_limit (hε : ε ∈ Ioc (0 : ℝ) (1 / 5)) {v : ∀ q : ℝ × ℕ+, TorusField q.2} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ q, sqNorm (v q) ≤ M)
    (hlim : ∀ (l : Filter (ℝ × ℕ+)) (lam : ℝ) (m : Finset Site → ℝ), HasLocalLimit l ε lam m → ∀ t : ℝ, 0 ≤ t →
      ∃ I, Tendsto (fun q : ℝ × ℕ+ => torusDelayForm q.2 ε q.1 (v q) t) l (𝓝 I)) :
    (∀ κ : ℝ, 0 < κ → Tendsto (fun q : ℝ × ℕ+ => torusHeatBathResponse ε q.1 q.2 κ (v q)) (criticalLimit ε ⊤)
      (𝓝 (limUnder (criticalLimit ε ⊤) fun q => torusHeatBathResponse ε q.1 q.2 κ (v q)))) ∧
    ∃ ϱ : Measure ℝ, IsFiniteMeasure ϱ ∧ ϱ (Iio 0) = 0 ∧ ∀ κ : ℝ, 0 < κ → (limUnder (criticalLimit ε ⊤) fun q => torusHeatBathResponse ε q.1 q.2 κ (v q)) = ∫ x, (κ + x)⁻¹ ∂ϱ := by
  obtain ⟨m, H⟩ := hasLocalLimit_critical hε
  obtain ⟨l', hl', hle, H'⟩ := exists_countable_localLimit H
  have h1 (κ : ℝ) (hκ : 0 < κ) : Tendsto (fun q : ℝ × ℕ+ => torusHeatBathResponse ε q.1 q.2 κ (v q)) (criticalLimit ε ⊤)
      (𝓝 (limUnder (criticalLimit ε ⊤) fun q => torusHeatBathResponse ε q.1 q.2 κ (v q))) := by
    obtain ⟨S, hS⟩ := exists_tendsto_response H' hM0 hM (hlim l' _ m H') hκ
    exact tendsto_nhds_limUnder ⟨S, hS.mono_left hle⟩
  refine ⟨h1, ?_⟩
  -- the spectral measures on the tori
  have h2 (q : ℝ × ℕ+) : ∃ ϱ : Measure ℝ, q.1 < 0 → IsFiniteMeasure ϱ ∧ ϱ (Iio 0) = 0 ∧ ϱ.real univ ≤ -q.1 * M ∧
      ∀ κ : ℝ, 0 < κ → torusHeatBathResponse ε q.1 q.2 κ (v q) = ∫ x, (κ + x)⁻¹ ∂ϱ := by
    by_cases hq : q.1 < 0
    · have hb : 0 < -q.1 := neg_pos.2 hq
      have hJ := (Correlation.isFerromagnetic_torusMatrix (n := q.2) H.range q.1).1
      have hP : IsProbabilityMeasure (torusLaw q.2 ε ⊤ q.1 0 0) := ((isingHeatBathMatrix (TorusSite q.2)).2 _ _ 0 hb hJ).1
      have hv : fieldPairing (v q) = fun φ => v q ⬝ᵥ φ := funext fun φ => tsum_fintype _
      have hm : Measurable (fieldPairing (v q)) := by
        rw [hv]
        unfold dotProduct
        fun_prop
      obtain ⟨ϱ, a1, a2, a3, a4⟩ := heatBathSpectrum.1 (TorusSite q.2) (torusLaw q.2 ε ⊤ q.1 0 0) (fieldPairing (v q)) hm (memLp_law _ 0 hb hm 2)
      refine ⟨ϱ, fun _ => ⟨a1, a2, ?_, a4⟩⟩
      rw [a3, hv]
      exact (heatBathSpectrum.2 (TorusSite q.2) (-q.1) (torusMatrix q.2 ε q.1 0) 0 (v q) hb hJ).trans (mul_le_mul_of_nonneg_left (hM q) hb.le)
    · exact ⟨0, fun h => absurd h hq⟩
  choose ρ hρ using h2
  have hmass : ∀ᶠ q : ℝ × ℕ+ in criticalLimit ε ⊤, q.1 < 0 ∧ -q.1 ≤ -criticalMass ε ⊤ + 1 := by
    filter_upwards [H.mass.eventually_lt_const H.neg, H.mass.eventually_const_lt (sub_one_lt _)] with q h1 h2
    exact ⟨h1, by linarith⟩
  obtain ⟨ϱ, b1, b2, -, b4⟩ := stieltjesTransformLimit (ℝ × ℕ+) (criticalLimit ε ⊤) ρ (fun κ => limUnder (criticalLimit ε ⊤) fun q => torusHeatBathResponse ε q.1 q.2 κ (v q))
    ((-criticalMass ε ⊤ + 1) * M)
    (hmass.mono fun q hq => ⟨(hρ q hq.1).1, (hρ q hq.1).2.1, (hρ q hq.1).2.2.1.trans (mul_le_mul_of_nonneg_right hq.2 hM0)⟩)
    fun κ hκ => (h1 κ hκ).congr' (hmass.mono fun q hq => (hρ q hq.1).2.2.2 κ hκ)
  exact ⟨ϱ, b1, b2, b4⟩

/-- `|v|² ≤ ‖v‖_{ℓ¹}²` for the periodisation. -/
private theorem sqNorm_periodize_le (N : ℕ) [NeZero N] {v : Field} (hv : Summable fun x => |v x|) : sqNorm (periodize N v) ≤ (∑' x, |v x|) * ∑' x, |v x| := by
  have h1 (z : TorusSite N) : |periodize N v z| ≤ ∑' x, |v x| := by
    have h2 : Summable fun x : {x : Site // torusProj N x = z} => |v x| := hv.subtype _
    exact (tsum_of_norm_bounded h2.hasSum fun x => le_of_eq (Real.norm_eq_abs _)).trans (hv.tsum_subtype_le _ {x | torusProj N x = z} fun x => abs_nonneg _)
  have h3 := LocalLimits.fieldPairing_periodize N hv (periodize N v)
  rw [fieldPairing, tsum_fintype] at h3
  have h4 : sqNorm (periodize N v) = fieldPairing v fun x => periodize N v (torusProj N x) := by
    rw [← h3, sqNorm]
    exact Finset.sum_congr rfl fun z _ => sq _
  rw [h4, ← tsum_mul_right, fieldPairing]
  refine (Real.le_norm_self _).trans (tsum_of_norm_bounded (hv.mul_right _).hasSum fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (h1 _) (abs_nonneg _)

end IsingResponse

open IsingResponse

/-- **Lemma A.2(iii)** (`l.heatbath.facts`, line 9368). -/
theorem heatBathResponseCriticalLimit : Phi44Eps.HeatBathResponse.partCriticalLimit.Stmt := fun _ hε =>
  ⟨response_limit hε zero_le_one (fun q => (sqNorm_zeroWave (N := q.2)).le) fun _ _ _ H _ ht => exists_tendsto_zeroWave H ht,
    fun _ hv => response_limit hε (mul_nonneg (tsum_nonneg fun _ => abs_nonneg _) (tsum_nonneg fun _ => abs_nonneg _)) (fun q => sqNorm_periodize_le q.2 hv)
      fun _ _ _ H _ ht => exists_tendsto_periodize H hv ht⟩

end Phi44Eps.Proofs
