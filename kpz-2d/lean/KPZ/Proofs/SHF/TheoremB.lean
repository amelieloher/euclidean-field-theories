module

public import KPZ.Statements.SHF.Coupling
import KPZ.Proofs.SHF.TheoremB.Covariance
import KPZ.Proofs.SHF.TheoremB.Flow
import KPZ.Proofs.SHF.TheoremB.PartII
import KPZ.Proofs.SHF.TheoremB.PartIII
import KPZ.Proofs.SHF.TheoremB.PartIV

/-!
# Theorem B of the SHF paper (weak and strong coupling), conditional on Proposition 5.3

Source: `paper-shf/sections/01-introduction.tex:137-163` (`t.B`), proof
`paper-shf/sections/05-coupling.tex:100-127`.

`KPZ.SHF.theoremB_of`: `MeasurementLimits.Stmt → TheoremB.Stmt`. Proposition 5.3
is the only missing input; everything else is proved:
* (i): Proposition 5.3; the second future is square integrable
  (`MeasurementsProof.futureCovariance_eq_condCov`); `κ_T` is measurable in the point
  (`TheoremBProof.aestronglyMeasurable_futureCovariance`) and integrable by the bound of
  Proposition 5.3; `g_R > 0` from Part (iv);
* (ii): `TheoremBProof.partII` (paper 1, Proposition 6.16, Lemma 5.1) and
  `TheoremBProof.flow_sum` (the elementary sum, `05-coupling.tex:113-117`);
* (iii): `TheoremBProof.partIII` (paper 2, Theorem B and Lemma 7.11; Proposition 2.4(i));
* (iv): `TheoremBProof.partIV` (paper 2, Corollary 1.3).
The constants are the largest of those of the parts; they depend only on `η` (`ρ = η ∗ η`).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace KPZ.SHF

open TheoremBProof in
/-- **Theorem B of the SHF paper, conditional on Proposition 5.3.** -/
public theorem theoremB_of (h53 : MeasurementLimits.Stmt) : TheoremB.Stmt := by
  intro η
  obtain ⟨uStar, c₀, c₁, C₁, hu, hu1, hC₁, hK, hII⟩ := partII h53 η
  obtain ⟨C₃, hC₃, hIII⟩ := partIII h53 η uStar
  obtain ⟨C₄, hC₄, hIV⟩ := partIV h53 η
  obtain ⟨C53, -, -, h5⟩ := h53 η
  set Cf := 2 * (|c₁| + 2 * C₁ * (1 + 2 * Real.pi / Real.log 2)) with hCf
  set C := max (max C₁ Cf) (max C₃ C₄) with hCdef
  have hC3C : C₃ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC4C : C₄ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC1C : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCfC : Cf ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC1 : 1 ≤ C := hC₃.trans hC3C
  refine ⟨uStar, c₀, c₁, C, hu, one_pos.trans_le hC1, ?_⟩
  intro θ S φ hφ Ω _ P _ ν1 ν2 Z1 Z2 Ψ hTF
  have hRe : scatteringLength θ * Real.exp (-(2 * Real.pi / uStar)) = TheoremBProof.exitRadius θ uStar :=
    (exitRadius_def θ uStar).symm
  have hTwo := hTF.2.1
  obtain ⟨-, hmeas, -, hΨ, -⟩ := hTF.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (i)
    intro R hR
    obtain ⟨hfin, -, hN1, hcov, hconv⟩ := h5 θ S φ hφ Ω P ν1 ν2 Z1 Z2 Ψ hTF R hR
    refine ⟨hfin, fun y => ?_, ?_, hN1, (hIV θ S φ hφ Ω P ν1 ν2 Z1 Z2 Ψ hTF R hR).1, hconv⟩
    · exact integrable_future_product hTwo hΨ _ (R ^ 2) y (hcov 0).1 (hcov y).1
    · exact integrable_of_decay (aestronglyMeasurable_futureCovariance
        (hmeas _).aemeasurable (aemeasurable_future_two hTwo hΨ _) (R ^ 2)) hR
        (fun y => ⟨(hcov y).2.2.2.1, (hcov y).2.2.2.2⟩)
  · -- (ii), (e.B.meas) and (e.B.second)
    intro R hR hRle
    rw [hRe] at hRle
    obtain ⟨hu0, -⟩ := runningCoupling_mem hu hR hRle
    obtain ⟨a, b, c⟩ := hII θ S φ hφ Ω P ν1 ν2 Z1 Z2 Ψ hTF R hR hRle
    refine ⟨a.trans (mul_le_mul_of_nonneg_right hC1C hu0.le),
      b.trans (mul_le_mul_of_nonneg_right hC1C (sq_nonneg _)),
      c.trans (mul_le_mul_of_nonneg_right hC1C (sq_nonneg _))⟩
  · -- (ii), (e.B.flow)
    intro R₀ i j hR₀ hij hj
    rw [hRe] at hj
    have hg : ∀ R, 0 < R → R ≤ TheoremBProof.exitRadius θ uStar →
        0 < limitCoupling P (ν1 0) (ν1 (R ^ 2).toNNReal) (ν2 (R ^ 2).toNNReal) R ∧
        |1 / limitCoupling P (ν1 0) (ν1 (R ^ 2).toNNReal) (ν2 (R ^ 2).toNNReal) R -
          1 / runningCoupling θ R - c₀ - c₁ * runningCoupling θ R| ≤
          C₁ * runningCoupling θ R ^ 2 := fun R hR hRle =>
      ⟨(hIV θ S φ hφ Ω P ν1 ν2 Z1 Z2 Ψ hTF R hR).1,
        (hII θ S φ hφ Ω P ν1 ν2 Z1 Z2 Ψ hTF R hR hRle).2.2⟩
    have hs := flow_sum hu hu1 hC₁ hK _ hg R₀ i j hR₀ hij hj
    have hgj := (hIV θ S φ hφ Ω P ν1 ν2 Z1 Z2 Ψ hTF ((2 : ℝ) ^ j * R₀) (by positivity)).1
    exact hs.trans (mul_le_mul_of_nonneg_right hCfC hgj.le)
  · -- (iii)
    intro R hR
    rw [hRe] at hR
    obtain ⟨a, b, c, d⟩ := hIII θ S φ hφ Ω P ν1 ν2 Z1 Z2 Ψ hTF R hR
    have hinv : C⁻¹ ≤ C₃⁻¹ := inv_anti₀ (one_pos.trans_le hC₃) hC3C
    exact ⟨hinv.trans a.1, a.2.trans hC3C, hinv.trans b.1, b.2.trans hC3C,
      hinv.trans c.1, c.2.trans hC3C, hinv.trans d.1, d.2.trans hC3C⟩
  · -- (iv)
    intro R hR
    exact (hIV θ S φ hφ Ω P ν1 ν2 Z1 Z2 Ψ hTF R hR).2.trans hC4C

end KPZ.SHF
