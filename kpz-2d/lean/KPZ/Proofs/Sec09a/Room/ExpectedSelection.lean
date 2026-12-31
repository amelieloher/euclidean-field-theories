module

public import KPZ.Defs.Sec09a.Level
import KPZ.Proofs.Sec09a.Room.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Expected score of the selected pattern

Integrate the best-half estimate, then use the same per-offset shortfall
bound for all offsets (Step 3 of the proof of Lemma 9.15).
-/

open Filter MeasureTheory ProbabilityTheory Set

namespace KPZ.Room

/-- Two integrable envelopes imply integrability of the score between them. -/
public theorem integrable_between {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {f A B : Ω → ℝ} (hf : AEStronglyMeasurable f P)
    (hA : Integrable A P) (hB : Integrable B P)
    (h : ∀ᵐ ω ∂P, A ω ≤ f ω ∧ f ω ≤ B ω) :
    Integrable f P := by
  refine (hA.abs.add hB.abs).mono' hf ?_
  filter_upwards [h] with ω hw
  change ‖f ω‖ ≤ |A ω| + |B ω|
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith only [hw.1, neg_abs_le (A ω), abs_nonneg (B ω)],
    by linarith only [hw.2, le_abs_self (B ω), abs_nonneg (A ω)]⟩

/-- The expected best-half bound with a fixed approximation tolerance. -/
public theorem expected_best_half {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure (Ω × E)) [IsProbabilityMeasure μ]
    (hμ : μ.map Prod.fst = P) {N n : ℕ} (hN : (levelRun N).Nonempty) (hn : 0 < n)
    (S : ℕ → Ω × E → ℝ) (V : ℕ → Ω → ℝ) (L : Fin (2 * n) → ℕ → Ω × E → ℝ)
    (hSi : ∀ k ∈ levelRun N, Integrable (S k) μ)
    (hVi : ∀ k ∈ levelRun N, Integrable (V k) P)
    (hLi : ∀ i k, k ∈ levelRun N → Integrable (L i k) μ)
    {A δ : ℝ} (hLb : ∀ i, levelRunAverage N (fun k => ∫ p, L i k p ∂μ) ≤ A)
    (hpoint : ∀ k ∈ levelRun N, ∀ᵐ p ∂μ, S k p ≤ V k p.1 + δ + (∑ i, L i k p) / (n : ℝ)) :
    levelRunAverage N (fun k => ∫ p, S k p ∂μ) ≤
      levelRunAverage N (fun k => ∫ ω, V k ω ∂P) + δ + 2 * A := by
  let f (k : ℕ) := ∫ ω, V k ω ∂P
  let g (k : ℕ) := (∑ i, ∫ p, L i k p ∂μ) / (n : ℝ)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp (k) (hk : k ∈ levelRun N) : (∫ p, S k p ∂μ) ≤ f k + δ + g k := by
    have hVmap : Integrable (V k) (μ.map Prod.fst) := hμ ▸ hVi k hk
    have hVi' : Integrable (fun p : Ω × E => V k p.1) μ := hVmap.comp_measurable measurable_fst
    have hSumi : Integrable (fun p => ∑ i, L i k p) μ :=
      integrable_finsetSum _ (fun i _ => hLi i k hk)
    have h := integral_mono_ae (hSi k hk) ((hVi'.add (integrable_const δ)).add (hSumi.div_const _))
      (hpoint k hk)
    change (∫ p, S k p ∂μ) ≤ ∫ p, V k p.1 + δ + (∑ i, L i k p) / (n : ℝ) ∂μ at h
    have hi₀ : Integrable (fun p : Ω × E => V k p.1 + δ) μ := hVi'.add (integrable_const δ)
    have hi₁ : Integrable (fun p : Ω × E => (∑ i, L i k p) / (n : ℝ)) μ := hSumi.div_const n
    rw [integral_add hi₀ hi₁,
      integral_add hVi' (integrable_const δ), integral_const, probReal_univ, one_smul,
      integral_div, integral_finsetSum _ (fun i _ => hLi i k hk),
      ← integral_map measurable_fst.aemeasurable hVmap.aestronglyMeasurable, hμ] at h
    exact h
  have hsum : levelRunAverage N g = (∑ i, levelRunAverage N (fun k => ∫ p, L i k p ∂μ)) / (n : ℝ) := by
    unfold levelRunAverage g
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    rw [← mul_assoc, Finset.sum_comm, Finset.mul_sum]
  have hG : levelRunAverage N g ≤ 2 * A := by
    rw [hsum]
    apply (div_le_iff₀ hn').mpr
    calc
      _ ≤ ∑ _ : Fin (2 * n), A := Finset.sum_le_sum (fun i _ => hLb i)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]; push_cast; ring
  have hh := levelAverage_le hp
  change levelRunAverage N (fun k => ∫ p, S k p ∂μ) ≤
    levelRunAverage N ((f + (fun _ => δ)) + g) at hh
  rw [levelAverage_add, levelAverage_add, levelAverage_const hN] at hh
  exact hh.trans (add_le_add le_rfl hG)

end KPZ.Room
