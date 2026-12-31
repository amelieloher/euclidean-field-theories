module

public import Phi44.Proofs.S12.Transfers.Integrated
public import Phi44.Proofs.S12.Transfers.Pointwise
public import Phi44.Statements.S12.Integration
import Phi44.Proofs.S1314.TwoGrad.BackwardNorm

/-!
# Moving the pointwise estimate to the terminal marginal

The tower law removes the conditional gradient energy and the Bochner
identity controls the shifted Hessian energy, paper lines 4064–4068.
-/

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexConjugate Matrix ContDiff

namespace Phi44.Proofs.Transfers

/-- Continuity of the Hessian entries for the observed smooth energy. -/
public theorem hessian_entry_continuous {N : ℕ} [NeZero N] {H : TorusField N → ℝ}
    (hH : ContDiff ℝ ∞ H) (i j : TorusSite N) :
    Continuous (fun z => hessian H z i j) := by
  exact (continuous_eval_const (fun k : Fin 2 => (Pi.single (![i, j] k) 1 : TorusField N))).comp (hH.continuous_iteratedFDeriv (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))

/-- The bracket in (e.bochner) in the complex Euclidean notation. -/
public theorem quadratic_bochner {I : Type*} [Fintype I] (H : Matrix I I ℝ) (v : I → ℂ) :
    quadratic H v = (∑ i, ∑ j, conj (v i) * (H i j : ℂ) * v j).re := by
  simp only [quadratic, pairing, act, Finset.mul_sum, ← mul_assoc]

private theorem quadratic_upper {I : Type*} [Fintype I] (H : Matrix I I ℝ) {B : ℝ}
    (hB : ∀ u, u ⬝ᵥ (H *ᵥ u) ≤ B * (u ⬝ᵥ u)) (v : I → ℂ) :
    quadratic H v ≤ B * energy v := by
  rw [quadratic_split, energy_split, mul_add]
  exact add_le_add (by simpa only [dotProduct, ← sq] using hB (fun i => (v i).re))
    (by simpa only [dotProduct, ← sq] using hB (fun i => (v i).im))

private theorem quadratic_integrable {X I : Type*} [MeasurableSpace X] [Fintype I]
    (μ : Measure X) (H : X → Matrix I I ℝ) (v : X → I → ℂ)
    (hv : ∀ i, MemLp (fun φ => v φ i) 2 μ)
    (hHm : ∀ i j, Measurable (fun φ => H φ i j))
    {B a : ℝ} (hUpper : ∀ φ u, u ⬝ᵥ (H φ *ᵥ u) ≤ B * (u ⬝ᵥ u))
    (hQ₀ : ∀ φ, 0 ≤ quadratic (H φ) (v φ) + a * energy (v φ)) :
    Integrable (fun φ => quadratic (H φ) (v φ) + a * energy (v φ)) μ ∧
      Integrable (fun φ => quadratic (H φ) (v φ)) μ := by
  let q (φ : X) := quadratic (H φ) (v φ) + a * energy (v φ)
  have hn := integrable_energy hv
  have hqm : AEStronglyMeasurable q μ := by
    have hM : AEStronglyMeasurable (fun φ => (∑ i, ∑ j,
        conj (v φ i) * (H φ i j : ℂ) * v φ j)) μ := by
      refine (Finset.aestronglyMeasurable_sum Finset.univ fun i _ =>
        Finset.aestronglyMeasurable_sum Finset.univ fun j _ =>
          ((hv i).aestronglyMeasurable.star.mul (hHm i j).complex_ofReal.aestronglyMeasurable).mul
            (hv j).aestronglyMeasurable).congr (ae_of_all _ fun φ => ?_)
      simp only [Finset.sum_apply, Pi.mul_apply, Pi.star_apply, starRingEnd_apply]
    simp only [q, quadratic_bochner]
    exact hM.re.add (hn.aestronglyMeasurable.const_mul _)
  have hqi : Integrable q μ := by
    refine (hn.const_mul (B + a)).mono' hqm (ae_of_all _ fun φ => ?_)
    rw [Real.norm_of_nonneg (hQ₀ φ)]
    rw [add_mul]
    exact add_le_add_left (quadratic_upper _ (hUpper φ) _) _
  refine ⟨hqi, (hqi.sub (hn.const_mul a)).congr (ae_of_all _ fun φ => ?_)⟩
  change q φ - a * energy (v φ) = _
  dsimp only [q]
  ring

/-- Integrate the pointwise transfer on the actual chain marginals. -/
public theorem marginal_transfer (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (h : e + (d + 1) ≤ M + 1) :
    let Ch := depthChain b Q M mass g
    ∀ (v : TorusField (Ch.extSide (e + (d + 1))) → TorusSite (Ch.extSide (e + (d + 1))) → ℂ)
      (G : TorusField (Ch.extSide e) → TorusSite (Ch.extSide e) → ℂ)
      (W : TorusField (Ch.extSide (e + (d + 1))) → TorusSite (Ch.extSide (e + (d + 1))) → ℂ),
      (∀ j, MemLp (fun φ => v φ j) 2 (Ch.extLaw (e + (d + 1)))) →
      (∀ i, MemLp (fun φ => G φ i) 2 (Ch.extLaw e)) →
      (∀ j, MemLp (fun φ => W φ j) 2 (Ch.extLaw (e + (d + 1)))) →
      ContDiff ℝ ∞ (Ch.H (e + d)) →
      ∀ (K L gi B E : ℝ), 0 ≤ K → 0 ≤ L → 0 ≤ gi → 0 ≤ E →
        let μ := Ch.extLaw (e + (d + 1))
        let H := fun φ : TorusField (Ch.extSide (e + (d + 1))) =>
          (show Matrix (TorusSite (Ch.extSide (e + (d + 1))))
            (TorusSite (Ch.extSide (e + (d + 1)))) ℝ from hessian (Ch.H (e + d)) φ)
        let q := fun φ => quadratic (H φ) (v φ) + L * gi * energy (v φ)
        (∀ φ u, u ⬝ᵥ (H φ *ᵥ u) ≤ B * (u ⬝ᵥ u)) →
        (∀ φ, 0 ≤ q φ) →
        (∫ φ, quadratic (H φ) (v φ) ∂μ) ≤ E →
        (∀ φ, ‖pairing (v φ) (W φ)‖ₑ ^ 2 ≤
          ENNReal.ofReal (K * (Real.sqrt (energy (v φ)) * Real.sqrt (q φ))) *
            Ch.condSqUp e (d + 1) h (fun ψ => vectorSq (G ψ)) φ) →
        ‖l2InnerField μ v W‖ ≤
          Real.sqrt K * (L * gi * (sqNormField μ v).toReal + E) ^ (1 / 4 : ℝ) *
            (sqNormField μ v).toReal ^ (1 / 4 : ℝ) *
              Real.sqrt (sqNormField (Ch.extLaw e) G).toReal := by
  intro Ch v G W hv hG hW hH K L gi B E hK hL hgi hE μ H q hUpper hQ₀ hBochner hpt
  let n (φ : TorusField (Ch.extSide (e + (d + 1)))) := energy (v φ)
  have hn := integrable_energy hv
  have hn₀ (φ : TorusField (Ch.extSide (e + (d + 1)))) : 0 ≤ n φ := energy_nonneg _
  have hHm (i j : TorusSite (Ch.extSide (e + (d + 1)))) :
      Measurable (fun φ : TorusField (Ch.extSide (e + (d + 1))) => H φ i j) :=
    (hessian_entry_continuous hH i j).measurable
  obtain ⟨hqi, hHi⟩ := quadratic_integrable μ H v hv hHm hUpper hQ₀
  have hI : (∫ φ, q φ ∂μ) ≤ L * gi * (sqNormField μ v).toReal + E := by
    change (∫ φ, quadratic (H φ) (v φ) + L * gi * n φ ∂μ) ≤ _
    rw [integral_add hHi (hn.const_mul _), integral_const_mul, sqNormField_energy hv]
    linarith only [hBochner]
  have hAm : AEMeasurable (fun ψ => vectorSq (G ψ)) (Ch.extLaw e) := by
    refine (Finset.aemeasurable_sum Finset.univ fun i _ =>
      (hG i).aestronglyMeasurable.enorm.pow_const (2 : ℕ)).congr (ae_of_all _ fun ψ => ?_)
    exact Finset.sum_apply ψ _ _
  obtain ⟨hCond, hCondI⟩ :=
    TwoGrad.lintegral_condSqUp hCons b Q M mass g hg e (d + 1) h (fun ψ => vectorSq (G ψ)) hAm
  have hF : (∫⁻ φ, Ch.condSqUp e (d + 1) h (fun ψ => vectorSq (G ψ)) φ ∂μ) =
      ENNReal.ofReal (sqNormField (Ch.extLaw e) G).toReal := by
    rw [sqNormField_energy hG, integral_energy_eq hG]
    exact hCondI
  have hE' : 0 ≤ L * gi * (sqNormField μ v).toReal + E := by positivity
  have hInt := integrate_transfer μ (pairing_integrable hv hW) hn hqi hn₀ hQ₀ hCond
    hK hE' ENNReal.toReal_nonneg hI hF (ae_of_all _ hpt)
  rw [sqNormField_energy hv] at hInt ⊢
  exact hInt

end Phi44.Proofs.Transfers
