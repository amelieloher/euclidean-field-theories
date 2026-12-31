module

public import Phi44Eps.Statements.S9.Amplitude
public import Phi44Eps.Proofs.S1112.Coupling.Moments
import Phi44Eps.Proofs.S9.BackwardPath.Extension
import Phi44Eps.Proofs.S9.BackwardPath.WeightedSup
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Moments of the `C²` amplitude of a random function

Paper `paper/phi44eps.tex`, line 3995 (e.scal.amp). `AmpLe P F K`: almost surely `F_ω` is a `C²` function, and its derivatives of order at most two are bounded by `W(1 + |z-b|)` with `‖W‖_p ≤ K_p`, `p ≥ 4`, for every
centre `b`. It follows from the moments of the maxima over unit balls (`ampLe_of_balls`), since `∑_n (1+|n-b|)^{-4}` is bounded.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ObsCoupling

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F F' : Ω → Space → ℝ} {K K' : ℕ → ℝ≥0∞}

/-- The derivatives of order at most two of `f` are at most `W (1 + |z-b|)`. -/
@[expose] def JetLe (f : Space → ℝ) (W : ℝ≥0∞) (b : Space) : Prop := ∀ k ≤ 2, ∀ z, ENNReal.ofReal ‖iteratedFDeriv ℝ k f z‖ ≤ W * ENNReal.ofReal (1 + ‖z - b‖)

/-- Moments of the amplitude. -/
@[expose] def AmpLe (P : Measure Ω) (F : Ω → Space → ℝ) (K : ℕ → ℝ≥0∞) : Prop :=
  ∀ b : Space, ∃ W : Ω → ℝ≥0∞, Measurable W ∧ (∀ p : ℕ, 4 ≤ p → nm P p W ≤ K p) ∧ ∀ᵐ ω ∂P, ContDiff ℝ 2 (F ω) ∧ JetLe (F ω) (W ω) b

theorem AmpLe.congr (h : AmpLe P F K) (he : ∀ᵐ ω ∂P, F ω = F' ω) : AmpLe P F' K := fun b => by
  obtain ⟨W, h1, h2, h3⟩ := h b
  exact ⟨W, h1, h2, (h3.and he).mono fun ω hω => hω.2 ▸ hω.1⟩

theorem AmpLe.add (h : AmpLe P F K) (h' : AmpLe P F' K') : AmpLe P (fun ω z => F ω z + F' ω z) fun p => K p + K' p := fun b => by
  obtain ⟨W, h1, h2, h3⟩ := h b
  obtain ⟨W', h1', h2', h3'⟩ := h' b
  refine ⟨fun ω => W ω + W' ω, h1.add h1', fun p hp => (nm_add_le (by exact_mod_cast (by omega : 1 ≤ p)) h1 h1').trans (add_le_add (h2 p hp) (h2' p hp)), ?_⟩
  filter_upwards [h3, h3'] with ω hω hω'
  refine ⟨hω.1.add hω'.1, fun k hk z => ?_⟩
  have h4 : iteratedFDeriv ℝ k (fun z => F ω z + F' ω z) z = iteratedFDeriv ℝ k (F ω) z + iteratedFDeriv ℝ k (F' ω) z :=
    iteratedFDeriv_add_apply (hω.1.of_le (by exact_mod_cast hk)).contDiffAt (hω'.1.of_le (by exact_mod_cast hk)).contDiffAt
  rw [h4, add_mul]
  refine (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact add_le_add (hω.2 k hk z) (hω'.2 k hk z)

theorem AmpLe.mono (h : AmpLe P F K) (hK : ∀ p, 4 ≤ p → K p ≤ K' p) : AmpLe P F K' := fun b => by
  obtain ⟨W, h1, h2, h3⟩ := h b
  exact ⟨W, h1, fun p hp => (h2 p hp).trans (hK p hp), h3⟩

theorem AmpLe.ae_source (h : AmpLe P F K) (hK : K 4 ≠ ⊤) : ∀ᵐ ω ∂P, IsC2Source (F ω) := by
  obtain ⟨W, h1, h2, h3⟩ := h 0
  have h4 := ae_lt_top_of_nm (P := P) (by norm_num) h1 ((h2 4 le_rfl).trans_lt hK.lt_top).ne
  filter_upwards [h3, h4] with ω hω hω'
  exact BackPath.isC2Source_of_jet hω.1 hω'.ne hω.2

/-- The values of the function. -/
theorem AmpLe.nm_apply_le (h : AmpLe P F K) {p : ℕ} (hp : 4 ≤ p) (z : Space) : nm P p (fun ω => ‖F ω z‖ₑ) ≤ K p := by
  obtain ⟨W, -, h2, h3⟩ := h z
  refine (nm_mono_ae (by exact_mod_cast (by omega : 0 < p)) (h3.mono fun ω hω => ?_)).trans (h2 p hp)
  have h4 := hω.2 0 (by norm_num) z
  rwa [norm_iteratedFDeriv_zero, sub_self, norm_zero, add_zero, ENNReal.ofReal_one, mul_one, ofReal_norm] at h4

theorem exists_site_near (z : Space) : ∃ n : Site, ‖z - siteToSpace n‖ < 1 := by
  refine ⟨fun k => round (z k), ?_⟩
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos, Fin.sum_univ_three]
  have h (k : Fin 3) : ‖(z - siteToSpace fun k => round (z k)) k‖ ^ 2 ≤ 1 / 4 := by
    have h1 : ‖(z - siteToSpace fun k => round (z k)) k‖ ≤ 1 / 2 := abs_sub_round (z k)
    calc _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = _ := by norm_num
  linarith [h 0, h 1, h 2]

/-- **The amplitude from the maxima over unit balls.** -/
theorem ampLe_of_balls : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → Space → ℝ} {K : ℕ → ℝ≥0∞} (V : Site → Ω → ℝ≥0∞), (∀ n, Measurable (V n)) →
    (∀ n, ∀ p : ℕ, 4 ≤ p → nm P p (V n) ≤ K p) →
    (∀ᵐ ω ∂P, ContDiff ℝ 2 (F ω) ∧ ∀ n z, ‖z - siteToSpace n‖ < 1 → ∀ k ≤ 2, ENNReal.ofReal ‖iteratedFDeriv ℝ k (F ω) z‖ ≤ V n ω) → AmpLe P F fun p => C * K p := by
  obtain ⟨S, -, hS⟩ := BackPath.exists_tsum_weight_le
  set S' : ℝ≥0∞ := max 1 (ENNReal.ofReal S) with hS'
  refine ⟨2 * S', ENNReal.mul_ne_top (by simp) (max_lt ENNReal.one_lt_top ENNReal.ofReal_lt_top).ne, fun {Ω} _ {P F K} V hV hK hF b => ?_⟩
  let w : Site → ℝ≥0∞ := fun n => ENNReal.ofReal ((1 + ‖siteToSpace n - b‖)⁻¹)
  have hm : Measurable fun ω => ⨆ n, V n ω * w n := Measurable.iSup fun n => (hV n).mul_const _
  refine ⟨fun ω => 2 * ⨆ n, V n ω * w n, hm.const_mul _, fun p hp => ?_, hF.mono fun ω hω => ⟨hω.1, fun k hk z => ?_⟩⟩
  · have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    rw [nm_const_mul hp0 2 hm]
    change _ ≤ 2 * S' * K p
    rw [mul_assoc]
    refine mul_le_mul_right (nm_le_of_lintegral hp0 ?_) _
    calc ∫⁻ ω, (⨆ n, V n ω * w n) ^ (p : ℝ) ∂P ≤ ∫⁻ ω, ∑' n, V n ω ^ (p : ℝ) * w n ^ p ∂P := by
          refine lintegral_mono fun ω => ?_
          simp only [ENNReal.rpow_natCast]
          exact (BackPath.iSup_pow_le_tsum _ (by omega)).trans_eq (tsum_congr fun n => mul_pow _ _ _)
      _ = ∑' n, (∫⁻ ω, V n ω ^ (p : ℝ) ∂P) * w n ^ p := by
          rw [lintegral_tsum fun n => (((hV n).pow_const _).mul_const _).aemeasurable]
          exact tsum_congr fun n => lintegral_mul_const _ ((hV n).pow_const _)
      _ ≤ ∑' n, K p ^ (p : ℝ) * w n ^ p := ENNReal.tsum_le_tsum fun n => mul_le_mul_left (lintegral_rpow_le hp0 (hK n p hp)) _
      _ ≤ K p ^ (p : ℝ) * S' := by
          rw [ENNReal.tsum_mul_left]
          exact mul_le_mul_right ((hS b p hp).trans (le_max_right _ _)) _
      _ ≤ (S' * K p) ^ (p : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, mul_comm]
          refine mul_le_mul_left ?_ _
          rw [ENNReal.rpow_natCast]
          exact le_self_pow₀ (le_max_left _ _) (by omega)
  · obtain ⟨n, hn⟩ := exists_site_near z
    have h5 : 0 < 1 + ‖siteToSpace n - b‖ := by positivity
    have h6 : 1 ≤ w n * ENNReal.ofReal (2 * (1 + ‖z - b‖)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ENNReal.one_le_ofReal, inv_mul_eq_div, one_le_div h5]
      have := norm_sub_le_norm_sub_add_norm_sub (siteToSpace n) z b
      rw [norm_sub_rev (siteToSpace n) z] at this
      linarith [norm_nonneg (z - b)]
    calc _ ≤ V n ω := hω.2 n z hn k hk
      _ ≤ V n ω * (w n * ENNReal.ofReal (2 * (1 + ‖z - b‖))) := le_mul_of_one_le_right zero_le h6
      _ = 2 * (V n ω * w n) * ENNReal.ofReal (1 + ‖z - b‖) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          ring
      _ ≤ _ := mul_le_mul_left (mul_le_mul_right (le_iSup (fun n => V n ω * w n) n) _) _

/-- `∫ e^{-|z|} dz < ∞`. -/
theorem lintegral_exp_neg_norm : ∫⁻ z : Space, ENNReal.ofReal (Real.exp (-‖z‖)) ≠ ⊤ := by
  have h4 : Integrable fun p : Space => (1 + ‖p‖) ^ (-(4 : ℝ)) := integrable_one_add_norm (by simp; norm_num)
  have h : Integrable fun z : Space => Real.exp (-‖z‖) := by
    refine (h4.const_mul (24 * Real.exp 1)).mono' (by fun_prop) (.of_forall fun z => ?_)
    have h1 : 0 < 1 + ‖z‖ := by positivity
    have h2 := Real.pow_div_factorial_le_exp (1 + ‖z‖) h1.le 4
    have h3 : (1 + ‖z‖) ^ (4 : ℝ) = (1 + ‖z‖) ^ 4 := by exact_mod_cast Real.rpow_natCast (1 + ‖z‖) 4
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_neg h1.le, h3, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity), show ((4 : ℕ).factorial : ℝ) = 24 by norm_num [Nat.factorial]] at h2
    calc Real.exp (-‖z‖) * (1 + ‖z‖) ^ 4 ≤ Real.exp (-‖z‖) * (Real.exp (1 + ‖z‖) * 24) := by gcongr
      _ = 24 * (Real.exp (-‖z‖) * Real.exp (1 + ‖z‖)) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  exact h.lintegral_lt_top.ne

end Phi44Eps.Proofs.ObsCoupling
