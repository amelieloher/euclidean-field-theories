module

public import Phi44.Statements.S12.TransferOfGradients
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.TwoGrad.BackwardNorm
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Unweighted transfer on finite arrays

Integrate the first part of (T2) at weight one, as in paper line 4288.
The input to each use can contain the polynomial weight or a commutator.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.Average

/-- The factor in the unweighted transfer across any number of links. -/
public theorem unweighted_array_transfer (hT : TransferOfGradients.Stmt) (hCons : ChainConsistency.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g →
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M → let Ch := depthChain D.b D.Q M (T.lam M) g
      ∀ J : Ch.LinkFamily, Ch.IsLinkFamily J →
      ∀ (e d : ℕ) (h : e + (d + 1) ≤ M + 1),
      ∀ (U : Type) [Fintype U]
        (A : TorusField (Ch.extSide e) → U → TorusSite (Ch.extSide e) → ℂ),
        (∀ x u, MemLp (fun φ => A φ x u) 2 (Ch.extLaw e)) →
        (∫⁻ ψ, ∑ x, ∑ y, ‖Ch.linkUp J e (d + 1) h A ψ x y‖ₑ ^ 2 ∂Ch.extLaw (e + (d + 1))) ≤
          ENNReal.ofReal (C * (Ch.extEll e / Ch.extEll (e + (d + 1)))⁻¹ ^ 2) *
            ∫⁻ φ, ∑ x, ∑ u, ‖A φ x u‖ₑ ^ 2 ∂Ch.extLaw e := by
  refine MobilityAux.tunedEventually_mono ?_ hT
  intro D ⟨c, hc, C, hC, hT⟩
  refine ⟨C, hC, ?_⟩
  filter_upwards [hT] with g hTg
  intro hg T M hM Ch J hJ e d h U _ A hA
  have hwgt (_x : U) (y y' : TorusSite (levelSide D.Q D.b M 0)) :
      |Real.log (1 : ℝ) - Real.log 1| ≤ c * torusDist y y' / Ch.extEll (e + (d + 1)) := by
    simp only [sub_self, abs_zero]
    apply div_nonneg
    · exact mul_nonneg hc.le (Real.sqrt_nonneg _)
    · rw [show e + (d + 1) = e + d + 1 from rfl, ObservationChain.extEll]
      positivity
  have ht := (hTg T M hM J hJ e d h).2.1 U (fun _ _ => 1)
    (fun _ _ => zero_lt_one) hwgt A hA
  have ht' (ψ : TorusField (Ch.extSide (e + (d + 1)))) :
      (∑ x, ∑ y, ‖Ch.linkUp J e (d + 1) h A ψ x y‖ₑ ^ 2) ≤
        ENNReal.ofReal (C * (Ch.extEll e / Ch.extEll (e + (d + 1)))⁻¹ ^ 2) *
          Ch.condSqUp e (d + 1) h (fun φ => ∑ x, ∑ u, ‖A φ x u‖ₑ ^ 2) ψ := by
    simpa only [ObservationChain.weightAt, Complex.ofReal_one, one_mul] using ht ψ
  have hnorm (x : U) (u : TorusSite (Ch.extSide e)) :
      AEMeasurable (fun φ => ‖A φ x u‖ₑ ^ 2) (Ch.extLaw e) :=
    (hA x u).aemeasurable.enorm.pow_const _
  have hmeas : AEMeasurable (fun φ => ∑ x, ∑ u, ‖A φ x u‖ₑ ^ 2) (Ch.extLaw e) := by
    fun_prop
  obtain ⟨hm, hInt⟩ := TwoGrad.lintegral_condSqUp hCons D.b D.Q M (T.lam M) g hg e (d + 1) h _ hmeas
  refine (lintegral_mono ht').trans ?_
  rw [lintegral_const_mul'' _ hm, hInt]

end Phi44.Proofs.Average
