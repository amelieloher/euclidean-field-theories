module

public import Phi44Eps.Statements.S9.BackwardPath
public import Phi44Eps.Proofs.S9.LinearEquation.Spread
import Phi44Eps.Proofs.S9.BackwardPath.Extension
import Phi44Eps.Proofs.S10.Calculus.Tests

/-!
# The amplitude of a source at the points of a configuration

Paper `paper/phi44eps.tex`, lines 3087–3108. The amplitude `[f]_a` as a function of the point `a`: `1 + [f]_a ≤ (1+|a-b|)(1+[f]_b)`, so it is continuous, and `(1 + max_i [f]_{b_i})^{40ℓ}`, here `amp f b`, varies by a bounded factor in unit
balls. The single value of a form is at most `formSup` times this factor (`value_le`). Tests and sources after an orthogonal transformation (from `S10/LateLaw/Rotate.lean`, where they are private).
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LinearEq

open BackPath KernelNorm

variable {l : ℕ}

/-! ### The amplitude at one point -/

theorem abs_coordDeriv_le_amplitude {f : Space → ℝ} (hf : IsC2Source f) (a : Space) {k : ℕ} (hk : k ≤ 2) (i : Fin k → Fin 3) (z : Space) : |coordDeriv i f z| ≤ c2Amplitude f a * (1 + ‖z - a‖) := by
  obtain ⟨-, M, hM⟩ := hf
  have hM0 : 0 ≤ M := by
    have h := (abs_nonneg _).trans (hM 0 (by norm_num) (fun i => i.elim0) 0)
    simpa using h
  have hb (p : (k : Fin 3) × (Fin k → Fin 3)) : BddAbove (Set.range fun z : Space => |coordDeriv p.2 f z| / (1 + ‖z - a‖)) := by
    refine ⟨M * (1 + ‖a‖), ?_⟩
    rintro _ ⟨z, rfl⟩
    dsimp only
    rw [div_le_iff₀ (by positivity), mul_assoc]
    refine (hM _ (by omega) p.2 z).trans (mul_le_mul_of_nonneg_left ?_ hM0)
    have h1 : ‖z‖ ≤ ‖z - a‖ + ‖a‖ := by simpa using norm_add_le (z - a) a
    nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg (z - a))]
  rw [← div_le_iff₀ (by positivity)]
  exact (le_ciSup (hb ⟨⟨k, by omega⟩, i⟩) z).trans
    (le_ciSup (f := fun p : (k : Fin 3) × (Fin k → Fin 3) => ⨆ z : Space, |coordDeriv p.2 f z| / (1 + ‖z - a‖)) (Set.finite_range _).bddAbove ⟨⟨k, by omega⟩, i⟩)

theorem c2Amplitude_le_of {f : Space → ℝ} {a : Space} {B : ℝ} (hB : 0 ≤ B) (h : ∀ k ≤ 2, ∀ (i : Fin k → Fin 3) z, |coordDeriv i f z| ≤ B * (1 + ‖z - a‖)) : c2Amplitude f a ≤ B :=
  Real.iSup_le (fun p => Real.iSup_le (fun z => (div_le_iff₀ (by positivity)).2 (h p.1 (by omega) p.2 z)) hB) hB

/-- e.src.shift for the `C²` amplitude. -/
theorem one_add_amplitude_shift {f : Space → ℝ} (hf : IsC2Source f) (a b : Space) : 1 + c2Amplitude f a ≤ (1 + ‖a - b‖) * (1 + c2Amplitude f b) := by
  have h0 := c2Amplitude_nonneg f b
  have h : c2Amplitude f a ≤ c2Amplitude f b * (1 + ‖a - b‖) := by
    refine c2Amplitude_le_of (by positivity) fun k hk i z => (abs_coordDeriv_le_amplitude hf b hk i z).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ h0
    have h1 : ‖z - b‖ ≤ ‖z - a‖ + ‖a - b‖ := norm_sub_le_norm_sub_add_norm_sub z a b
    nlinarith [mul_nonneg (norm_nonneg (a - b)) (norm_nonneg (z - a))]
  nlinarith [norm_nonneg (a - b)]

theorem continuous_c2Amplitude {f : Space → ℝ} (hf : IsC2Source f) : Continuous (c2Amplitude f) := by
  rw [continuous_iff_continuousAt]
  intro b
  have h1 : Filter.Tendsto (fun a => (1 + ‖a - b‖) * (1 + c2Amplitude f b) - 1) (nhds b) (nhds (c2Amplitude f b)) := by
    have : Continuous fun a => (1 + ‖a - b‖) * (1 + c2Amplitude f b) - 1 := by fun_prop
    simpa using this.tendsto b
  have h2 : Filter.Tendsto (fun a => (1 + c2Amplitude f b) / (1 + ‖a - b‖) - 1) (nhds b) (nhds (c2Amplitude f b)) := by
    have : Continuous fun a => (1 + c2Amplitude f b) / (1 + ‖a - b‖) - 1 := (continuous_const.div (by fun_prop) fun a => by positivity).sub continuous_const
    simpa using this.tendsto b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 h1 (fun a => ?_) fun a => ?_
  · have := one_add_amplitude_shift hf b a
    rw [norm_sub_rev] at this
    have h3 : (1 + c2Amplitude f b) / (1 + ‖a - b‖) ≤ 1 + c2Amplitude f a := (div_le_iff₀' (by positivity)).2 this
    dsimp only
    linarith
  · have := one_add_amplitude_shift hf a b
    dsimp only
    linarith

/-! ### The largest amplitude -/

/-- `max_i [f]_{b_i}`. -/
@[expose] noncomputable def maxAmp (f : Space → ℝ) (b : Fin l → Space) : ℝ := ⨆ i, c2Amplitude f (b i)

theorem maxAmp_nonneg (f : Space → ℝ) (b : Fin l → Space) : 0 ≤ maxAmp f b := Real.iSup_nonneg fun _ => c2Amplitude_nonneg _ _

theorem le_maxAmp (f : Space → ℝ) (b : Fin l → Space) (i : Fin l) : c2Amplitude f (b i) ≤ maxAmp f b := le_ciSup (f := fun i => c2Amplitude f (b i)) (Set.finite_range _).bddAbove i

theorem maxAmp_le {f : Space → ℝ} {b : Fin l → Space} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, c2Amplitude f (b i) ≤ B) : maxAmp f b ≤ B := Real.iSup_le h hB

/-- `(1 + max_i [f]_{b_i})^{40ℓ}`. -/
@[expose] noncomputable def amp (f : Space → ℝ) (b : Fin l → Space) : ℝ≥0∞ := ENNReal.ofReal ((1 + maxAmp f b) ^ (40 * l))

theorem measurable_amp {f : Space → ℝ} (hf : IsC2Source f) : Measurable (amp f : (Fin l → Space) → ℝ≥0∞) := by
  have h1 : Measurable fun b : Fin l → Space => maxAmp f b := Measurable.iSup fun i => (continuous_c2Amplitude hf).measurable.comp (measurable_pi_apply i)
  exact ((h1.const_add 1).pow_const _).ennreal_ofReal

theorem amp_ne_top (f : Space → ℝ) (b : Fin l → Space) : amp f b ≠ ⊤ := ENNReal.ofReal_ne_top

/-- A single value of a form. -/
theorem value_le (T : SourceForm l) {f : Space → ℝ} (hf : IsC2Source f) {b : Fin l → Space} {q : Fin l → Space → ℝ} (hq : ∀ i, IsUnitTest (b i) (q i)) : ENNReal.ofReal |T f q| ≤ formSup T b * amp f b := by
  have h1 : ENNReal.ofReal (|T f q| / (1 + ⨆ i, c2Amplitude f (0 + b i)) ^ (40 * l)) ≤ formSup T b :=
    le_iSup_of_le 0 (le_iSup₂_of_le f hf (le_iSup₂_of_le q (fun i => by rw [zero_add]; exact hq i) le_rfl))
  simp only [zero_add] at h1
  refine le_trans ?_ (mul_le_mul_left h1 _)
  have h2 : 0 < (1 + maxAmp f b) ^ (40 * l) := pow_pos (by linarith [maxAmp_nonneg f b]) _
  change _ ≤ ENNReal.ofReal (|T f q| / (1 + maxAmp f b) ^ (40 * l)) * _
  rw [amp, ← ENNReal.ofReal_mul (div_nonneg (abs_nonneg _) h2.le)]
  exact ENNReal.ofReal_le_ofReal (div_mul_cancel₀ _ h2.ne').ge

/-- To bound `formSup` it suffices to bound the values. -/
theorem formSup_le {T : SourceForm l} {a : Fin l → Space} {B : ℝ≥0∞} (h : ∀ x f, IsC2Source f → ∀ q : Fin l → Space → ℝ, (∀ i, IsUnitTest (x + a i) (q i)) → ENNReal.ofReal |T f q| ≤ B * amp f fun i => x + a i) : formSup T a ≤ B := by
  refine iSup_le fun x => iSup₂_le fun f hf => iSup₂_le fun q hq => ?_
  have h2 : 0 < (1 + maxAmp f fun i => x + a i) ^ (40 * l) := pow_pos (by linarith [maxAmp_nonneg f fun i => x + a i]) _
  change ENNReal.ofReal (_ / (1 + maxAmp f fun i => x + a i) ^ (40 * l)) ≤ B
  rw [ENNReal.ofReal_div_of_pos h2]
  exact ENNReal.div_le_of_le_mul (h x f hf q hq)

theorem formSup_shift (T : SourceForm l) : Invariant (formSup T) := by
  have h (a : Fin l → Space) (y : Space) : formSup T (fun i => a i + y) ≤ formSup T a := by
    refine iSup_le fun x => ?_
    refine le_iSup_of_le (x + y) (le_of_eq ?_)
    simp only [add_assoc, add_comm y]
  refine fun a y => le_antisymm (h a y) ?_
  have := h (fun i => a i + y) (-y)
  simpa using this

/-! ### Orthogonal transformations -/

variable (O : Space ≃ₗᵢ[ℝ] Space)

theorem source_rotate {f : Space → ℝ} (hf : IsC2Source f) : IsC2Source (f ∘ O) := by
  refine ⟨hf.1.comp O.contDiff, 9 * c2Amplitude f 0, fun k hk i z => (abs_coordDeriv_le i _ z).trans ?_⟩
  rw [O.norm_iteratedFDeriv_comp_right]
  refine (jet_le_c2Amplitude hf 0 hk (O z)).trans_eq ?_
  rw [sub_zero, O.norm_map, mul_assoc]

theorem test_rotate {b : Space} {q : Space → ℝ} (hq : IsUnitTest b q) : IsUnitTest (O.symm b) fun z => 9⁻¹ * (q ∘ O) z := by
  refine unitTest_of_hasJet (by norm_num) (hq.contDiff.comp O.contDiff) (fun z hz => hq.eq_zero _ ?_) fun z k hk => ?_
  · rwa [← O.symm.norm_map, map_sub, O.symm_apply_apply]
  · rw [O.norm_iteratedFDeriv_comp_right]
    exact hasJet_unitTest hq (O z) k hk

theorem compact_rotate {q : Space → ℝ} (hq : HasCompactSupport q) : HasCompactSupport (q ∘ O) := hq.comp_homeomorph O.toHomeomorph

end Phi44Eps.Proofs.LinearEq
