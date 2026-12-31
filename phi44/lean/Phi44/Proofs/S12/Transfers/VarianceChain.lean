module

public import Phi44.Proofs.S12.Transfers.Martingale
public import Phi44.Proofs.S12.Transfers.Posterior
import Phi44.Proofs.S1314.TwoGrad.KernelContraction

/-!
# Variance along the chain

The martingale sum in Proposition 12.3, paper lines 4092–4096, in terms
of the pointwise posterior and the successive conditional means.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44.Proofs.Transfers

variable (Ch : ObservationChain)
  (hK : ∀ i (hi : i ≤ Ch.M), Measurable (Ch.stepLaw i hi))
  (hDom : ∀ e d (h : e + (d + 1) ≤ Ch.M + 1) φ,
      IsProbabilityMeasure (Ch.stepLawUp e (d + 1) h φ) ∧
        ∃ K : ℝ≥0∞, K < ∞ ∧ Ch.stepLawUp e (d + 1) h φ ≤ K • Ch.extLaw e)

/-- Conditional variance contributed by the last link of a prefix. -/
@[expose] public noncomputable def varianceLink (e d : ℕ) (h : e + (d + 1) ≤ Ch.M + 1)
    (F : TorusField (Ch.extSide e) → ℂ) (φ : TorusField (Ch.extSide (e + (d + 1)))) : ℝ≥0∞ :=
  let μ := Ch.stepLaw (e + d) (by omega) φ
  let G := Ch.condExpUp e d (by omega) F
  ∫⁻ ψ, ‖G ψ - ∫ η, G η ∂μ‖ₑ ^ 2 ∂μ

private theorem posterior_one (e : ℕ) (h : e + 1 ≤ Ch.M + 1)
    (φ : TorusField (Ch.extSide (e + 1))) :
    Ch.stepLawUp e 1 h φ = Ch.stepLaw e (by omega) φ := by
  rw [show Ch.stepLawUp e 1 h φ = (Ch.stepLaw e (by omega) φ).bind Measure.dirac from rfl,
    Measure.bind_dirac]

include hK hDom in
/-- The variance at depth one more than a given prefix splits into the mean
of the variance of the prefix and the variance contributed by the final link. -/
public theorem variance_step (e d : ℕ) (h : e + (d + 1) ≤ Ch.M + 1)
    {F : TorusField (Ch.extSide e) → ℂ} (hF : MemLp F 2 (Ch.extLaw e))
    (φ : TorusField (Ch.extSide (e + (d + 1)))) :
    Ch.condVarUp e (d + 1) h F φ =
      (∫⁻ ψ, Ch.condVarUp e d (by omega) F ψ ∂Ch.stepLaw (e + d) (by omega) φ) +
        varianceLink Ch e d h F φ := by
  cases d with
  | zero =>
    have hzero (ψ : TorusField (Ch.extSide e)) : Ch.condVarUp e 0 (by omega) F ψ = 0 := by
      simp only [ObservationChain.condVarUp, ObservationChain.stepLawUp, integral_dirac,
        lintegral_dirac, sub_self, enorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
    simp only [hzero, lintegral_zero, zero_add, varianceLink, ObservationChain.condExpUp]
    unfold ObservationChain.condVarUp
    rw [posterior_one]
    rfl
  | succ d =>
    have hprev : e + (d + 1) ≤ Ch.M + 1 := by omega
    let μ := Ch.stepLaw (e + (d + 1)) (by omega) φ
    let κ : Kernel _ _ := ⟨Ch.stepLawUp e (d + 1) hprev, measurable_stepLawUp Ch hK e _ hprev⟩
    have hstep := (hDom (e + (d + 1)) 0 (by omega) φ).1
    rw [posterior_one Ch] at hstep
    let : IsProbabilityMeasure μ := hstep
    let : IsMarkovKernel κ := ⟨posterior_probability Ch hDom e _ hprev⟩
    have hf' : MemLp F 2 (Ch.stepLawUp e (d + 1 + 1) h φ) :=
      posterior_memLp Ch hDom e (d + 1) h hF φ
    have hcomp : κ ∘ₘ μ = Ch.stepLawUp e (d + 1 + 1) h φ := rfl
    have hf : MemLp F 2 (κ ∘ₘ μ) := hcomp ▸ hf'
    have hκ (ψ : TorusField (Ch.extSide (e + (d + 1)))) : MemLp F 2 (κ ψ) :=
      posterior_memLp Ch hDom e d hprev hF ψ
    let G (ψ : TorusField (Ch.extSide (e + (d + 1)))) := ∫ η, F η ∂κ ψ
    have hG : MemLp G 2 μ := (TwoGrad.kernel_contraction μ κ (Kernel.measurable κ)
      (fun ψ => (inferInstance : IsProbabilityMeasure (κ ψ)).measure_univ.le) _ hf).1
    have hvar := varianceC_comp μ κ hf (ae_of_all _ hκ) hG
    have hi : Integrable (fun ψ => varianceC (κ ψ) F) μ := by
      have hs : Integrable (fun x => ‖F x‖ ^ 2) (κ ∘ₘ μ) := hf.integrable_norm_pow (by decide)
      have hs' : Integrable (fun ψ => ∫ x, ‖F x‖ ^ 2 ∂κ ψ) μ := by
        simpa only [Real.norm_of_nonneg (sq_nonneg _)] using
          Measure.integrable_integral_norm_of_integrable_comp hs
      refine (hs'.sub (hG.integrable_norm_pow (by decide))).congr ?_
      exact ae_of_all _ fun ψ => (varianceC_eq _ (hκ ψ)).symm
    have hnv (ψ : TorusField (Ch.extSide (e + (d + 1)))) : 0 ≤ varianceC (κ ψ) F :=
      integral_nonneg fun _ => sq_nonneg _
    have hge : Ch.condExpUp e (d + 1) hprev F = G :=
      funext (condExp_eq_posterior Ch hK hDom e (d + 1) hprev hF)
    have hvc (ψ : TorusField (Ch.extSide (e + (d + 1)))) :
        Ch.condVarUp e (d + 1) hprev F ψ = ENNReal.ofReal (varianceC (κ ψ) F) :=
      by
        let : IsProbabilityMeasure (Ch.stepLawUp e (d + 1) hprev ψ) := (hDom e d hprev ψ).1
        exact lintegral_centered_sq _ (hκ ψ)
    have hinner : 0 ≤ ∫ ψ, varianceC (κ ψ) F ∂μ := integral_nonneg hnv
    have hout : 0 ≤ varianceC μ G := integral_nonneg fun _ => sq_nonneg _
    calc
      _ = ENNReal.ofReal (varianceC (κ ∘ₘ μ) F) := by
        rw [hcomp]
        exact @lintegral_centered_sq _ _ _ (hDom e (d + 1) h φ).1 F hf'
      _ = _ := by
        rw [hvar, ENNReal.ofReal_add hinner hout,
          ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hnv), ← lintegral_centered_sq μ hG]
        simp only [varianceLink, hge]
        rw [show (fun ψ => ENNReal.ofReal (varianceC (κ ψ) F)) =
          Ch.condVarUp e (d + 1) hprev F from (funext hvc).symm]

include hK hDom in
/-- Sum the bounds for the martingale increments. The coefficient of each
increment is chosen before its field is integrated out. -/
public theorem variance_bound (e : ℕ)
    {F : TorusField (Ch.extSide e) → ℂ} (hF : MemLp F 2 (Ch.extLaw e))
    (E : TorusField (Ch.extSide e) → ℝ≥0∞) (c : ℕ → ℝ≥0∞) (hc : ∀ d, c d ≠ ∞)
    (hlink : ∀ d (h : e + (d + 1) ≤ Ch.M + 1) φ,
      varianceLink Ch e d h F φ ≤ c d * Ch.condSqUp e (d + 1) h E φ) :
    ∀ d (h : e + d ≤ Ch.M + 1) φ,
      Ch.condVarUp e d h F φ ≤ (∑ j ∈ Finset.range d, c j) * Ch.condSqUp e d h E φ := by
  intro d
  induction d with
  | zero =>
    intro h φ
    simp [ObservationChain.condVarUp, ObservationChain.stepLawUp, integral_dirac, lintegral_dirac]
  | succ d ih =>
    intro h φ
    rw [variance_step Ch hK hDom e d h hF φ, Finset.sum_range_succ, add_mul]
    refine add_le_add ?_ (hlink d h φ)
    refine (lintegral_mono (ih (by omega))).trans_eq ?_
    have hfin : (∑ j ∈ Finset.range d, c j) ≠ ∞ := ENNReal.sum_ne_top.mpr fun j _ => hc j
    rw [lintegral_const_mul' _ _ hfin, ObservationChain.condSqUp]

end Phi44.Proofs.Transfers
