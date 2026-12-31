module

public import SigmaModel.Proofs.Euclid.Pair.ResponseMoment

/-!
# ConditionalInverse: scalar moment arithmetic for the source comparison
P2:L2574–2586.
-/

public section

namespace SigmaModel.ConditionalInverse

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0}

/-- Retain integrability together with its finite moment bound. -/
abbrev ScalarMoment (μ : Measure Ω) (p : ℝ≥0) (f : Ω → ℝ) (A : ℝ) : Prop :=
  MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤ A

theorem ScalarMoment.nonneg {f : Ω → ℝ} {A : ℝ} (h : ScalarMoment μ p f A) : 0 ≤ A :=
  ENNReal.toReal_nonneg.trans h.2

theorem ScalarMoment.of_le {f : Ω → ℝ} {A B : ℝ} (h : ScalarMoment μ p f A) (hAB : A ≤ B) :
    ScalarMoment μ p f B := ⟨h.1, h.2.trans hAB⟩

theorem ScalarMoment.add (hp : 1 ≤ p) {f g : Ω → ℝ} {A B : ℝ}
    (hf : ScalarMoment μ p f A) (hg : ScalarMoment μ p g B) :
    ScalarMoment μ p (fun z => f z + g z) (A+B) :=
  ⟨hf.1.add hg.1, (lpNorm_add_le hf.1 (by exact_mod_cast hp)).trans (add_le_add hf.2 hg.2)⟩

theorem ScalarMoment.neg {f : Ω → ℝ} {A : ℝ} (hf : ScalarMoment μ p f A) :
    ScalarMoment μ p (fun z => -f z) A := by
  refine ⟨hf.1.neg, ?_⟩
  change lpNorm (-f) _ _ ≤ A
  rw [lpNorm_neg]
  exact hf.2

theorem ScalarMoment.sub (hp : 1 ≤ p) {f g : Ω → ℝ} {A B : ℝ}
    (hf : ScalarMoment μ p f A) (hg : ScalarMoment μ p g B) :
    ScalarMoment μ p (fun z => f z - g z) (A+B) := by
  simpa only [sub_eq_add_neg] using hf.add hp hg.neg

theorem ScalarMoment.scale {f : Ω → ℝ} {A c : ℝ} (hc : 0 ≤ c) (hf : ScalarMoment μ p f A) :
    ScalarMoment μ p (fun z => c * f z) (c*A) := by
  refine ⟨hf.1.const_smul c, ?_⟩
  change lpNorm (c • f) _ _ ≤ _
  rw [lpNorm_const_smul, Real.nnnorm_of_nonneg hc, NNReal.coe_mk]
  exact mul_le_mul_of_nonneg_left hf.2 hc

theorem ScalarMoment.majorize {f g : Ω → ℝ} {A : ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : ScalarMoment μ p g A) (h : ∀ z, |f z| ≤ |g z|) :
    ScalarMoment μ p f A := by
  have hh : ∀ z, ‖f z‖ ≤ ‖g z‖ := fun z => by simpa only [Real.norm_eq_abs] using h z
  exact ⟨hg.1.of_le hf (Filter.Eventually.of_forall hh),
    (lpNorm_mono_real hg.1.norm hh).trans (by
      rw [lpNorm_norm hg.1.aestronglyMeasurable]
      exact hg.2)⟩

theorem ScalarMoment.mul (hp : 0 < p) {f g : Ω → ℝ} {A B : ℝ}
    (hf : ScalarMoment μ (2*p) f A) (hg : ScalarMoment μ (2*p) g B) :
    ScalarMoment μ p (fun z => f z * g z) (A*B) := by
  obtain ⟨hm, hl⟩ := EuclidPair.norm_mul_lp hp hf.1 hg.1
  exact ScalarMoment.majorize (hf.1.aestronglyMeasurable.mul hg.1.aestronglyMeasurable)
    ⟨hm, hl.trans (mul_le_mul hf.2 hg.2 ENNReal.toReal_nonneg hf.nonneg)⟩
    (fun z => by simp [abs_mul])

theorem ScalarMoment.sum {I : Type*} [Fintype I] (hp : 1 ≤ p)
    {f : I → Ω → ℝ} {A : I → ℝ} (h : ∀ i, ScalarMoment μ p (f i) (A i)) :
    ScalarMoment μ p (fun z => ∑ i, f i z) (∑ i, A i) := by
  refine ⟨memLp_finsetSum Finset.univ (fun i _ => (h i).1), ?_⟩
  have he : (fun z => ∑ i, f i z) = ∑ i, f i := by funext z; simp [Finset.sum_apply]
  rw [he]
  exact (lpNorm_sum_le (fun i _ => (h i).1) (by exact_mod_cast hp)).trans
    (Finset.sum_le_sum fun i _ => (h i).2)

theorem ScalarMoment.comp_map {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'}
    {T : Ω' → Ω} (hT : Measurable T) (hν : ν.map T = μ)
    {f : Ω → ℝ} {A : ℝ} (hf : ScalarMoment μ p f A) :
    ScalarMoment ν p (fun z => f (T z)) A := by
  have hm : MemLp f (p : ℝ≥0∞) (ν.map T) := hν ▸ hf.1
  have he := eLpNorm_map_measure hm.aestronglyMeasurable hT.aemeasurable (p := (p : ℝ≥0∞))
  rw [hν] at he
  refine ⟨hm.comp_of_map hT.aemeasurable, ?_⟩
  change (eLpNorm (f ∘ T) (p : ℝ≥0∞) ν).toReal ≤ A
  rw [← he]
  exact hf.2

end

end SigmaModel.ConditionalInverse
