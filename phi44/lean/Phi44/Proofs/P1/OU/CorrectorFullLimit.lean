module

public import Phi44.Proofs.P1.OU.CorrectorBoxLimit
import Phi44.Proofs.P1.OU.BracketRemoveBox
import Phi44.Proofs.P1.OU.BracketTail
import Phi44.Proofs.P1.DynExist.Moments
import Phi44.Proofs.S1314.Analytic.TorusForm

/-!
# Concentration of the sampled corrector average

The box-truncated averages from line 4987 converge first in volume and
then in scale. The omitted weights have total mass tending to zero
uniformly in scale, giving concentration for the full sum in line 4973.
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

namespace Phi44.Proofs

private theorem ou_integral_sq_bracket {L : ℕ} {μ : Measure (TorusField L)}
    {v : TorusField L → ℂ} (hv : MemLp v 2 μ) :
    (∫ φ, ‖v φ‖ ^ 2 ∂μ) = lpNorm v 2 μ ^ 2 := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hv.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← one_div (2 : ℝ), ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

/-- Removing the spatial cutoff from the corrector average preserves
concentration in the consecutive volume and scale limits. -/
public theorem ou_corrector_centered_two_limits {D : TunedSetup} {g : ℝ} (hg : 0 < g)
    (T : TunedFlow D g) (v : ∀ M, TorusField (D.side M) → ℂ)
    (hv : ∀ M, MemLp (v M) 2 (T.gibbs M))
    (hV : ∀ᶠ M in atTop, lpNorm (v M) 2 (T.gibbs M) ≤ 1) (h : SchwartzTestFn) :
    let w := fun R (x : Site) =>
      (R⁻¹) ^ 4 * (h (R⁻¹ • WithLp.toLp 2 (fun k : Fin 4 => (x k : ℝ)))) ^ 2
    let F := fun M x φ => ‖torusShift (D.side M) (toTorusSite (D.side M) x) (v M) φ‖ ^ 2
    (∀ a ≥ (0 : ℝ), ∀ ε > (0 : ℝ),
      let Θ := fun (R : ℝ) M φ => ∑ x ∈ box ⌊a * R⌋₊, w R x * F M x φ
      ∀ᶠ R in atTop, ∀ᶠ M in atTop,
        (∫ φ, |Θ R M φ - ∫ ψ, Θ R M ψ ∂T.gibbs M| ∂T.gibbs M) < ε) →
    ∀ ε > (0 : ℝ),
      let Θ := fun (R : ℝ) M φ => ∑' x, w R x * F M x φ
      ∀ᶠ R in atTop, ∀ᶠ M in atTop,
        (∫ φ, |Θ R M φ - ∫ ψ, Θ R M ψ ∂T.gibbs M| ∂T.gibbs M) < ε := by
  intro w F hBox ε hε Θ
  obtain ⟨C, hC, hW⟩ := ou_sampled_bracket_weight_tail h
  let a := 4 * C / ε
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hTail : 2 * (C / (1 + a)) ≤ ε / 2 := by
    have hεa : a * ε = 4 * C := div_mul_cancel₀ _ hε.ne'
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hεa, hε]
  filter_upwards [hBox a ha (ε / 2) (half_pos hε), eventually_ge_atTop (1 : ℝ)] with R hB hR
  filter_upwards [hB, hV] with M hM hVM
  let μ := T.gibbs M
  let _ : IsProbabilityMeasure μ := DynExist.isProbabilityMeasure_torusGibbs (D.side M) (T.lam M) g hg
  let S := fun z (φ : TorusField (D.side M)) i => φ (i + z)
  have hS (z : TorusSite (D.side M)) : MeasurePreserving (S z) μ μ :=
    measurePreserving_torusGibbs_shift (T.lam M) g z
  have hLp (z : TorusSite (D.side M)) : MemLp (v M ∘ S z) 2 μ :=
    (hv M).comp_measurePreserving (hS z)
  have hI (z : TorusSite (D.side M)) : Integrable (fun φ => ‖v M (S z φ)‖ ^ 2) μ := by
    simp only [pow_two]
    change Integrable ((fun φ => ‖(v M ∘ S z) φ‖) * fun φ => ‖(v M ∘ S z) φ‖) μ
    exact (hLp z).norm.integrable_mul (hLp z).norm
  have hNorm (z : TorusSite (D.side M)) : lpNorm (v M ∘ S z) 2 μ = lpNorm (v M) 2 μ := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_comp_measurePreserving (hv M).aestronglyMeasurable (hS z)]
  have hF (x : Site) : Integrable (F M x) μ := hI (toTorusSite (D.side M) x)
  have hF₁ (x : Site) : (∫ φ, F M x φ ∂μ) ≤ 1 := by
    change (∫ φ, ‖(v M ∘ S (toTorusSite (D.side M) x)) φ‖ ^ 2 ∂μ) ≤ 1
    rw [ou_integral_sq_bracket (hLp _), hNorm, ← one_pow (n := 2) (M := ℝ)]
    exact pow_le_pow_left₀ lpNorm_nonneg hVM 2
  let K := fun φ => ∑ z : TorusSite (D.side M), ‖v M (S z φ)‖ ^ 2
  have hK : Integrable K μ := integrable_finsetSum _ (fun z _ => hI z)
  have hFK (x : Site) (φ : TorusField (D.side M)) : F M x φ ≤ K φ :=
    Finset.single_le_sum (fun z _ => sq_nonneg ‖v M (S z φ)‖) (Finset.mem_univ (toTorusSite (D.side M) x))
  have hRemoved := ou_bracket_remove_finite_cutoff (μ := μ) (w R)
    (fun x => by unfold w; positivity) (hW R hR).1 (F M) hF
    (fun x φ => sq_nonneg _) hF₁ K hK hFK (box ⌊a * R⌋₊)
  have hErr : 2 * (∑' x, if x ∈ box ⌊a * R⌋₊ then 0 else w R x) ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left ((hW R hR).2 a ha) (by norm_num)).trans hTail
  exact hRemoved.trans_lt ((add_lt_add_of_lt_of_le hM hErr).trans_eq (add_halves ε))

end Phi44.Proofs
