module

public import KPZ.Proofs.Foundations.Independence.Isometry
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Test functions whose noise has a version measurable for a given σ-algebra

For a σ-algebra `m` on `Ω`, say that `h ∈ H` is `m`-versioned if `ξ h` agrees almost surely with an
`m`-measurable function. The `m`-versioned `h` contain every `h` with `comap (ξ h) ≤ m`, contain
`0`, and are closed under sums and under limits in `H` (an `L²(P)` limit has an almost surely
convergent subsequence, `TendstoInMeasure.exists_seq_tendsto_ae`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProductSpace Topology

namespace KPZ.Foundations.NoiseGen

variable {l : ℝ≥0∞} {Ω : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ}

/-- `ξ h` agrees almost surely with an `m`-measurable function. -/
def HasVersion (ξ : NoiseSpace l → Ω → ℝ) (P : Measure Ω) (m : MeasurableSpace Ω)
    (h : NoiseSpace l) : Prop :=
  ∃ g : Ω → ℝ, Measurable[m] g ∧ ξ h =ᵐ[P] g

theorem hasVersion_of_comap_le {h : NoiseSpace l}
    (hm : MeasurableSpace.comap (ξ h) inferInstance ≤ m) : HasVersion ξ P m h :=
  ⟨ξ h, Measurable.of_comap_le hm, Filter.EventuallyEq.rfl⟩

theorem hasVersion_zero (hξ : IsWhiteNoise l ξ P) :
    HasVersion ξ P m 0 := by
  refine ⟨0, @measurable_const ℝ Ω _ m 0, ?_⟩
  have h0 : noiseLp hξ 0 = 0 := by
    rw [← norm_eq_zero, norm_noiseLp, norm_zero]
  filter_upwards [noiseLp_coeFn hξ 0, (Lp.coeFn_zero ℝ 2 P : ⇑(0 : Lp ℝ 2 P) =ᵐ[P] 0)] with ω a b
  rw [← a, h0, b]

theorem hasVersion_add (hξ : IsWhiteNoise l ξ P) {h h' : NoiseSpace l}
    (H : HasVersion ξ P m h) (H' : HasVersion ξ P m h') : HasVersion ξ P m (h + h') := by
  obtain ⟨g, hg, e⟩ := H
  obtain ⟨g', hg', e'⟩ := H'
  refine ⟨fun ω => g ω + g' ω, hg.add hg', ?_⟩
  filter_upwards [noise_add_ae hξ h h', e, e'] with ω a b c
  rw [a, b, c]

/-- Versions pass to limits in `H`. -/
theorem hasVersion_of_tendsto (hξ : IsWhiteNoise l ξ P)
    {hn : ℕ → NoiseSpace l} {h : NoiseSpace l}
    (hlim : Tendsto hn atTop (𝓝 h)) (H : ∀ n, HasVersion ξ P m (hn n)) :
    HasVersion ξ P m h := by
  have hdist : Tendsto (fun n => eLpNorm (ξ (hn n) - ξ h) 2 P) atTop (𝓝 0) := by
    have h1 : ∀ n, eLpNorm (ξ (hn n) - ξ h) 2 P = ‖hn n - h‖ₑ := by
      intro n
      have : (⇑(noiseLp hξ (hn n) - noiseLp hξ h) : Ω → ℝ) =ᵐ[P] ξ (hn n) - ξ h :=
        (Lp.coeFn_sub _ _).trans
          ((noiseLp_coeFn hξ (hn n)).sub (noiseLp_coeFn hξ h))
      rw [← eLpNorm_congr_ae this, ← Lp.enorm_def, ← ofReal_norm,
        ← ofReal_norm, norm_noiseLp_sub]
    simp only [h1]
    have := (tendsto_iff_edist_tendsto_0.1 hlim)
    simpa [edist_eq_enorm_sub] using this
  have hmeas' : TendstoInMeasure P (fun n => ξ (hn n)) atTop (ξ h) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hdist
  obtain ⟨ns, hns, hae⟩ := hmeas'.exists_seq_tendsto_ae
  choose g hg hge using H
  have hae2 : ∀ᵐ ω ∂P, ∀ k, ξ (hn (ns k)) ω = g (ns k) ω := by
    rw [ae_all_iff]; exact fun k => hge (ns k)
  have hmeas : Measurable[m] (fun ω => limUnder atTop (fun k => g (ns k) ω)) := by
    let := m
    exact (StronglyMeasurable.limUnder fun k => (hg (ns k)).stronglyMeasurable).measurable
  refine ⟨fun ω => limUnder atTop (fun k => g (ns k) ω), hmeas, ?_⟩
  filter_upwards [hae, hae2] with ω a b
  have : Tendsto (fun k => g (ns k) ω) atTop (𝓝 (ξ h ω)) := by
    simpa only [b] using a
  exact this.limUnder_eq.symm

end KPZ.Foundations.NoiseGen
