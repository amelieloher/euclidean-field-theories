module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Positivity

/-!
# Convergence of measures against continuous functions of polynomial growth

Paper `paper/phi44eps.tex`, line 3354 ("the measures converge against continuous functions of polynomial growth"). `PolyConv l μ ν` is this convergence along a filter `l`; for sequences it is
`ConvergesPolynomially`. It follows from weak convergence if all moments are bounded.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace Phi44Eps.Proofs.FixedStationary

variable {κ E E' : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [NormedAddCommGroup E'] [MeasurableSpace E']

/-- `F` grows at most polynomially. -/
@[expose] def PolyGrowth (F : E → ℝ) : Prop := ∃ (A : ℝ) (p : ℕ), ∀ z, |F z| ≤ A * (1 + ‖z‖) ^ p

/-- The measures `μ k` converge to `ν` along `l`, against continuous functions of polynomial growth, with absolutely convergent integrals. -/
@[expose] def PolyConv (l : Filter κ) (μ : κ → Measure E) (ν : Measure E) : Prop :=
  ∀ F : E → ℝ, Continuous F → PolyGrowth F → Integrable F ν ∧ (∀ᶠ k in l, Integrable F (μ k)) ∧ Tendsto (fun k => ∫ z, F z ∂μ k) l (𝓝 (∫ z, F z ∂ν))

omit [MeasurableSpace E] in
theorem polyGrowth_weight (p : ℕ) : PolyGrowth fun z : E => (1 + ‖z‖) ^ p :=
  ⟨1, p, fun z => by rw [abs_of_nonneg (by positivity), one_mul]⟩

omit [MeasurableSpace E] in
theorem continuous_weight (p : ℕ) : Continuous fun z : E => (1 + ‖z‖) ^ p := (continuous_const.add continuous_norm).pow p

omit [MeasurableSpace E] in
theorem PolyGrowth.exists_pos {F : E → ℝ} (h : PolyGrowth F) : ∃ (A : ℝ) (p : ℕ), 0 ≤ A ∧ ∀ z, |F z| ≤ A * (1 + ‖z‖) ^ p := by
  obtain ⟨A, p, h⟩ := h
  exact ⟨|A|, p, abs_nonneg A, fun z => (h z).trans (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity))⟩

omit [MeasurableSpace E] [MeasurableSpace E'] in
/-- The composition with a map of polynomial growth. -/
theorem PolyGrowth.comp {F : E' → ℝ} (hF : PolyGrowth F) {φ : E → E'} {B : ℝ} {q : ℕ} (hφ : ∀ z, ‖φ z‖ ≤ B * (1 + ‖z‖) ^ q) : PolyGrowth fun z => F (φ z) := by
  obtain ⟨A, p, hA, h⟩ := hF.exists_pos
  refine ⟨A * (1 + |B|) ^ p, q * p, fun z => (h _).trans ?_⟩
  have h1 : (1 : ℝ) ≤ (1 + ‖z‖) ^ q := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg z))
  have h2 : 1 + ‖φ z‖ ≤ (1 + |B|) * (1 + ‖z‖) ^ q := by
    have h3 := (hφ z).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (zero_le_one.trans h1))
    linarith
  rw [mul_assoc, pow_mul, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 p) hA

omit [MeasurableSpace E] in
theorem PolyGrowth.mul {F G : E → ℝ} (hF : PolyGrowth F) (hG : PolyGrowth G) : PolyGrowth fun z => F z * G z := by
  obtain ⟨A, p, hA, h⟩ := hF.exists_pos
  obtain ⟨B, q, hB, h'⟩ := hG.exists_pos
  refine ⟨A * B, p + q, fun z => ?_⟩
  rw [abs_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h z) (h' z) (abs_nonneg _) (by positivity)

omit [MeasurableSpace E] in
theorem PolyGrowth.of_bounded {F : E → ℝ} {B : ℝ} (h : ∀ z, |F z| ≤ B) : PolyGrowth F := ⟨B, 0, fun z => by simpa using h z⟩

variable {l : Filter κ} {μ : κ → Measure E} {ν : Measure E} {μ' : κ → Measure E'} {ν' : Measure E'}

omit [NormedAddCommGroup E] in
private theorem finite_of_one {ρ : Measure E} (h : Integrable (fun _ : E => (1 : ℝ)) ρ) : IsFiniteMeasure ρ := by
  simpa [integrable_const_iff, isFiniteMeasure_iff] using h

omit [MeasurableSpace E] in
private theorem growth_one : PolyGrowth fun _ : E => (1 : ℝ) := .of_bounded (B := 1) (by simp)

theorem PolyConv.finite_limit (h : PolyConv l μ ν) : IsFiniteMeasure ν := finite_of_one (h _ continuous_const growth_one).1

theorem PolyConv.finite (h : PolyConv l μ ν) : ∀ᶠ k in l, IsFiniteMeasure (μ k) := (h _ continuous_const growth_one).2.1.mono fun _ => finite_of_one

theorem PolyConv.congr {μ₂ : κ → Measure E} (h : PolyConv l μ ν) (he : ∀ᶠ k in l, μ₂ k = μ k) : PolyConv l μ₂ ν := fun F hF hg => by
  obtain ⟨h1, h2, h3⟩ := h F hF hg
  refine ⟨h1, ?_, h3.congr' (he.mono fun k hk => by simp only [hk])⟩
  filter_upwards [h2, he] with k h hk
  rwa [hk]

/-! ### Weak convergence and bounded moments -/

private def cut (L t : ℝ) : ℝ := max (-L) (min t L)

private theorem abs_cut_le {L : ℝ} (hL : 0 ≤ L) (t : ℝ) : |cut L t| ≤ L :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

private theorem abs_sub_cut_le {L : ℝ} (hL : 0 < L) (t : ℝ) : |t - cut L t| ≤ t ^ 2 / L := by
  rw [le_div_iff₀ hL, cut]
  rcases le_total t L with h | h
  · rw [min_eq_left h]
    rcases le_total (-L) t with h' | h'
    · rw [max_eq_right h', sub_self, abs_zero, zero_mul]; positivity
    · rw [max_eq_left h', abs_of_nonpos (by linarith)]; nlinarith
  · rw [min_eq_right h, max_eq_right (by linarith), abs_of_nonneg (by linarith)]; nlinarith

private theorem continuous_cut (L : ℝ) : Continuous (cut L) := continuous_const.max (continuous_id.min continuous_const)

variable [BorelSpace E]

/-- Weak convergence and bounded moments give convergence against functions of polynomial growth. -/
theorem PolyConv.of_weak [SecondCountableTopology E] [IsFiniteMeasure ν] (hf : ∀ᶠ k in l, IsFiniteMeasure (μ k)) (hν : ∀ p : ℕ, Integrable (fun z : E => (1 + ‖z‖) ^ p) ν)
    (hμ : ∀ p : ℕ, ∃ M : ℝ, ∀ᶠ k in l, Integrable (fun z : E => (1 + ‖z‖) ^ p) (μ k) ∧ ∫ z, (1 + ‖z‖) ^ p ∂μ k ≤ M)
    (hw : ∀ G : E → ℝ, Continuous G → (∃ B, ∀ z, |G z| ≤ B) → Tendsto (fun k => ∫ z, G z ∂μ k) l (𝓝 (∫ z, G z ∂ν))) : PolyConv l μ ν := by
  intro F hF hg
  obtain ⟨A, p, hA, hg⟩ := hg.exists_pos
  have hdom {ρ : Measure E} (h : Integrable (fun z : E => (1 + ‖z‖) ^ p) ρ) : Integrable F ρ := (h.const_mul A).mono' hF.aestronglyMeasurable (Eventually.of_forall hg)
  obtain ⟨Mp, hMp⟩ := hμ p
  refine ⟨hdom (hν p), hMp.mono fun k h => hdom h.1, ?_⟩
  obtain ⟨M, hM⟩ := hμ (2 * p)
  set M' := max M (∫ z, (1 + ‖z‖) ^ (2 * p) ∂ν)
  have hM0 : 0 ≤ M' := (integral_nonneg fun z => by positivity).trans (le_max_right _ _)
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set L := 4 * (A ^ 2 * M' + 1) / δ with hLdef
  have hL : 0 < L := by positivity
  have hsmall : A ^ 2 / L * M' < δ / 4 := by
    rw [hLdef, div_mul_eq_mul_div, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg A) hM0]
  have h1 := Metric.tendsto_nhds.1 (hw (fun z => cut L (F z)) ((continuous_cut L).comp hF) ⟨L, fun z => abs_cut_le hL.le _⟩) (δ / 2) (half_pos hδ)
  have h2 {ρ : Measure E} [IsFiniteMeasure ρ] (hi : Integrable F ρ) (hi2 : Integrable (fun z : E => (1 + ‖z‖) ^ (2 * p)) ρ) (hm : ∫ z, (1 + ‖z‖) ^ (2 * p) ∂ρ ≤ M') :
      |∫ z, F z ∂ρ - ∫ z, cut L (F z) ∂ρ| < δ / 4 := by
    have h2 : Integrable (fun z => cut L (F z)) ρ :=
      Integrable.of_bound ((continuous_cut L).comp hF).aestronglyMeasurable L (Eventually.of_forall fun z => abs_cut_le hL.le _)
    rw [← integral_sub hi h2, ← Real.norm_eq_abs]
    refine lt_of_le_of_lt ((norm_integral_le_of_norm_le (hi2.const_mul (A ^ 2 / L)) (Eventually.of_forall fun z => ?_)).trans ?_) hsmall
    · refine (abs_sub_cut_le hL _).trans ?_
      rw [div_mul_eq_mul_div, mul_comm 2 p, pow_mul, ← mul_pow, ← sq_abs]
      gcongr
      exact hg z
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hm (by positivity)
  have h3 := h2 (hdom (hν p)) (hν (2 * p)) (le_max_right _ _)
  filter_upwards [h1, hM, hMp, hf] with k h1 hM hMp hf
  have h4 := h2 (hdom hMp.1) hM.1 (hM.2.trans (le_max_left _ _))
  rw [Real.dist_eq] at h1 ⊢
  rw [abs_lt] at *
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2, h4.1, h4.2]

end Phi44Eps.Proofs.FixedStationary
