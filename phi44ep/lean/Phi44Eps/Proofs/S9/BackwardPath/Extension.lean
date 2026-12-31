module

public import Phi44Eps.Statements.S9.BackwardPath
public import Phi44Eps.Proofs.S9.BackwardPath.Blend
import Phi44Eps.Proofs.S9.BackwardPath.Differences
import Phi44Eps.Proofs.S9.Size.Amplitude

/-!
# Extensions to functions on `ℝ³`, and the amplitude

`IsExt pos E D ϱ`: the linear map `E` takes a function on `X` to an extension on `ℝ³`, and the derivatives of `E(G ∘ pos)` are bounded by those of `G` at the distance `ϱ`. For `X = ℝ³` it is the identity, for `X = ℤ³` the interpolation
`blend 0`. So one argument gives the function `f_r` of the paper's Lemma 9.11 in both situations (`paper/phi44eps.tex`, line 3240), and `f_r` is a measurable function of the path. Here are also bounds of derivatives by the
amplitude `[f]_a` of (e.src.c2amp), and conversely.
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.BackPath

/-- The properties of an extension to functions on `ℝ³`. -/
structure IsExt {X : Type} (pos : X → Space) (E : (X → ℝ) → Space → ℝ) (D ϱ : ℝ) : Prop where
  site : ∀ g x, E g (pos x) = g x
  add : ∀ g g' z, E (fun x => g x + g' x) z = E g z + E g' z
  contDiff : ∀ G, ContDiff ℝ 2 G → ContDiff ℝ 2 (E fun x => G (pos x))
  jet : ∀ G, ContDiff ℝ 2 G → ∀ k ≤ 2, ∀ z A, (∀ ξ, ‖ξ - z‖ ≤ ϱ → ‖iteratedFDeriv ℝ k G ξ‖ ≤ A) → ‖iteratedFDeriv ℝ k (E fun x => G (pos x)) z‖ ≤ D * A
  meas : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (g : Ω → X → ℝ), (∀ x, AEMeasurable (fun ω => g ω x) P) → ∀ z, AEMeasurable (fun ω => E (g ω) z) P

theorem isExt_id : IsExt (fun x : Space => x) (fun g => g) 1 0 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ h => h, fun G _ k _ z A h => by rw [one_mul]; exact h z (by simp), fun _ _ h => h⟩

theorem exists_isExt_blend : ∃ D : ℝ, 0 ≤ D ∧ IsExt siteToSpace (blend 0) D 6 := by
  obtain ⟨D, hD1, hD⟩ := exists_jet_blend_le
  refine ⟨D, by linarith, fun g x => blend_site g x, fun g g' z => ?_, fun G _ => by exact_mod_cast contDiff_infty.1 (blend_contDiff 0 _) 2, fun G hG k hk z A h => ?_, fun P g hg z => ?_⟩
  · simp only [blend, add_mul, Finset.sum_add_distrib]
  · refine hD _ hk z A fun i x hx => ?_
    obtain ⟨ξ, h1, h2⟩ := exists_iteratedLatticeDiff_le hG zero_le_one hk i x
    simp only [one_smul, one_pow, one_mul] at h1 h2
    exact h2.trans (h ξ (by linarith [norm_sub_le_norm_sub_add_norm_sub ξ (siteToSpace x) z]))
  · unfold blend
    exact Finset.aemeasurable_fun_sum _ fun x _ => (hg x).mul_const _

/-! ### The amplitude -/

theorem c2Amplitude_nonneg (f : Space → ℝ) (a : Space) : 0 ≤ c2Amplitude f a :=
  Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => by positivity

theorem jet_le_c2Amplitude {f : Space → ℝ} (hf : IsC2Source f) (a : Space) {k : ℕ} (hk : k ≤ 2) (z : Space) : ‖iteratedFDeriv ℝ k f z‖ ≤ 9 * (c2Amplitude f a * (1 + ‖z - a‖)) := by
  obtain ⟨-, M, hM⟩ := hf
  have hM0 : 0 ≤ M := by
    have h := (abs_nonneg _).trans (hM 0 (by norm_num) (fun i => i.elim0) 0)
    simpa using h
  have hb (p : (k : Fin 3) × (Fin k → Fin 3)) : BddAbove (range fun z : Space => |coordDeriv p.2 f z| / (1 + ‖z - a‖)) := by
    refine ⟨M * (1 + ‖a‖), ?_⟩
    rintro _ ⟨z, rfl⟩
    dsimp only
    rw [div_le_iff₀ (by positivity), mul_assoc]
    refine (hM _ (by omega) p.2 z).trans (mul_le_mul_of_nonneg_left ?_ hM0)
    have h1 : ‖z‖ ≤ ‖z - a‖ + ‖a‖ := by simpa using norm_add_le (z - a) a
    nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg (z - a))]
  have h1 (i : Fin k → Fin 3) : |coordDeriv i f z| ≤ c2Amplitude f a * (1 + ‖z - a‖) := by
    rw [← div_le_iff₀ (by positivity)]
    exact (le_ciSup (hb ⟨⟨k, by omega⟩, i⟩) z).trans (le_ciSup (f := fun p : (k : Fin 3) × (Fin k → Fin 3) => ⨆ z : Space, |coordDeriv p.2 f z| / (1 + ‖z - a‖)) (finite_range _).bddAbove ⟨⟨k, by omega⟩, i⟩)
  have h3 : (3 : ℝ) ^ k ≤ 9 := (pow_le_pow_right₀ (by norm_num) hk).trans_eq (by norm_num)
  exact (norm_iteratedFDeriv_le h1).trans (mul_le_mul_of_nonneg_right h3 (mul_nonneg (c2Amplitude_nonneg f a) (by positivity)))

theorem c2Amplitude_le {f : Space → ℝ} {b : Space} {Q : ℝ≥0∞} (h : ∀ k ≤ 2, ∀ z, ENNReal.ofReal ‖iteratedFDeriv ℝ k f z‖ ≤ Q * ENNReal.ofReal (1 + ‖z - b‖)) : ENNReal.ofReal (c2Amplitude f b) ≤ Q := by
  refine (ObsSize.ofReal_iSup_le _).trans (iSup_le fun p => (ObsSize.ofReal_iSup_le _).trans (iSup_le fun z => ?_))
  have h0 : 0 < 1 + ‖z - b‖ := by positivity
  rw [ENNReal.ofReal_div_of_pos h0, ENNReal.div_le_iff (ENNReal.ofReal_pos.2 h0).ne' ENNReal.ofReal_ne_top]
  exact (ENNReal.ofReal_le_ofReal (abs_coordDeriv_le _ _ _)).trans (h p.1 (by omega) z)

theorem isC2Source_of_jet {f : Space → ℝ} (hf : ContDiff ℝ 2 f) {b : Space} {Q : ℝ≥0∞} (hQ : Q ≠ ⊤) (h : ∀ k ≤ 2, ∀ z, ENNReal.ofReal ‖iteratedFDeriv ℝ k f z‖ ≤ Q * ENNReal.ofReal (1 + ‖z - b‖)) : IsC2Source f := by
  lift Q to NNReal using hQ
  refine ⟨hf, Q * (1 + ‖b‖), fun k hk i z => (abs_coordDeriv_le i f z).trans ?_⟩
  have h1 := h k hk z
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul Q.coe_nonneg, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  rw [mul_assoc]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ Q.coe_nonneg)
  nlinarith [norm_sub_le z b, mul_nonneg (norm_nonneg b) (norm_nonneg z)]

end Phi44Eps.Proofs.BackPath
