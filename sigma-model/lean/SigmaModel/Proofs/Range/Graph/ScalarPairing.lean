module

public import SigmaModel.Statements.Range.Spectral
import SigmaModel.Proofs.FieldLimit.Coupling.ResolventGraph
import SigmaModel.Proofs.FieldLimit.Resolvent.Shifted
import SigmaModel.Proofs.Model.Heat.Semigroup
import SigmaModel.Proofs.Range.Graph.InverseExists
import SigmaModel.Proofs.Range.Graph.WeakInverse
import SigmaModel.Proofs.Range.Tests.Laplace
import SigmaModel.Proofs.Range.Upper.InverseUnique

/-!
# RelaxScalarPairing (P2:L6353, P2:L6462–6475)

At zero shift the scalar datum is centred. At positive shift the paper's
resolvent pairing is the Laplace transform of the heat pairing.


-/

public section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

namespace SigmaModel.RelaxGraph

open Bg.Spectrum

private theorem positive_inverse {ι : Type*} [MeasurableSpace ι] {n : ℕ}
    {μ : Measure (Config ι n)} {P : (ℝ≥0 → ℂ) → FunL2 μ →L[ℂ] FunL2 μ}
    (hP : IsFormCalculus (gradGraph μ) P) {v : ℝ} (hv : 0 < v)
    {F : WithLp 2 (FunL2 μ × FormL2 μ)} (hF : F ∈ gradGraph μ) :
    ∃ X, IsGradientInverse μ v F.snd X ∧ Bg.GraphAdjoint (gradGraph μ) X
      (F.fst - P (resolventSymbol v⁻¹) F.fst) := by
  let R := P (resolventSymbol v⁻¹) F.fst
  obtain ⟨a, hgen, ha⟩ := shifted_resolvent_generator hP (inv_pos.mpr hv) F.fst
  let s : ℝ := v⁻¹
  obtain ⟨X, hX, hadj⟩ := FieldCouplingProof.generator_smul (s : ℂ) hgen
  have ha' : (s : ℂ) • a = F.fst - R := by
    have hs := RCLike.real_smul_eq_coe_smul (K := ℂ) s a
    exact hs.symm.trans ha
  rw [ha'] at hadj
  have hvs : v * s = 1 := mul_inv_cancel₀ hv.ne'
  have hscale : (v : ℂ) • (s : ℂ) • R = R := by
    rw [smul_smul, ← Complex.ofReal_mul, hvs, Complex.ofReal_one, one_smul]
  refine ⟨X, inverse_of_weak_shift hF hX ?_, hadj⟩
  rwa [hscale]

end SigmaModel.RelaxGraph

namespace SigmaModel

theorem RelaxScalarPairing.proof : RelaxScalarPairing.Stmt := by
  intro ι _ _ _ n μ _ hclosed g hg hgap v hv F G hF hG
  obtain ⟨P, hP, _, hheat⟩ := ModelHeatCalculus.proof μ hclosed
  have hlap (h : 0 < v) := Bg.Spectrum.laplace_heat_resolvent P hP.calculus v h F.fst G.fst
  simp_rw [← hheat] at hlap
  refine ⟨fun h => (hlap h).1, fun X hX => ?_⟩
  have pairing (Y : FormL2 μ) (a : FunL2 μ) (ha : Bg.GraphAdjoint (gradGraph μ) Y a) :
      ⟪G.snd, Y⟫_ℂ = ⟪G.fst, a⟫_ℂ := by
    simpa only [inner_conj_symm] using (congrArg (starRingEnd ℂ) (ha G hG)).symm
  by_cases hpos : 0 < v
  · obtain ⟨Y, hY, ha⟩ := RelaxGraph.positive_inverse hP hpos hF
    rw [RelaxUpper.inverse_unique hv hX hY, pairing _ _ ha, relaxScalarPairing,
      ite_eq_left hpos, inner_sub_right, (hlap hpos).2]
  · obtain ⟨u, Y, hY, ha⟩ := RelaxGraph.inverse_with_centred_adjoint hP hg hgap hv hF
    have hv₀ : v = 0 := le_antisymm (le_of_not_gt hpos) hv
    have ha' : Bg.GraphAdjoint (gradGraph μ) Y
        (F.fst - Lp.const 2 μ (∫ q, F.fst q ∂μ)) := by
      simpa only [hv₀, Complex.ofReal_zero, zero_smul, sub_zero] using ha
    rw [RelaxUpper.inverse_unique hv hX hY, pairing _ _ ha', relaxScalarPairing,
      ite_eq_right hpos]

end SigmaModel
