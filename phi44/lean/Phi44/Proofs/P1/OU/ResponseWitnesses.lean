module

public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.S1314.Columns
import Phi44.Proofs.P1.DynExist.Moments

/-!
# Response and corrector witnesses on the torus

The response families in paper line 4952 and the vector resolvents in line
4969 can be chosen simultaneously at all momenta. At momentum zero the
vector resolvent is the corrector used in lines 4977–4985.
-/

open MeasureTheory

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L]

/-- At all momenta, one can choose response families to use across scales. -/
public theorem ou_response_families
    (h : ResponseFamily.ExistsUnique.Stmt) (mass g : ℝ) (hg : 0 < g) :
    ∃ (A : TorusSite L → ℝ → ℝ) (Z : TorusSite L → ℝ → TorusField L → ℂ)
      (G : TorusSite L → ℝ → TorusField L → TorusSite L → ℂ),
      ∀ j, IsResponseFamily (torusGibbs L mass g) (wave j) (waveCoeff j)
        (A j) (Z j) (G j) := by
  classical
  have hex (j : TorusSite L) := (h L mass g hg j).2.2.1
  choose A Z G hF using hex
  exact ⟨A, Z, G, hF⟩

/-- All phased vector responses exist, with the zero-momentum response in
the domain required for the local corrector approximation. -/
public theorem ou_phased_resolvents (h : HResolventExistsUnique.Stmt)
    (mass g : ℝ) (hg : 0 < g) (r : ℝ) (hr : 0 < r) :
    ∃ (u : TorusSite L → TorusField L → TorusSite L → ℂ)
      (Gu : TorusSite L → TorusSite L → TorusField L → TorusSite L → ℂ),
      (∀ j, IsHResolvent (torusGibbs L mass g) mass g r
        (fun _ x => Complex.exp (wavePhase j x * Complex.I)) (u j) (Gu j)) ∧
      IsCorrector (torusGibbs L mass g) mass g r (u 0) (Gu 0) := by
  classical
  let := DynExist.isProbabilityMeasure_torusGibbs L mass g hg
  have hex (j : TorusSite L) := (h L mass g hg r hr
    (fun _ x => Complex.exp (wavePhase j x * Complex.I)) (fun _ => memLp_const _)).1
  choose u Gu hu using hex
  refine ⟨u, Gu, hu, ?_⟩
  have hzero (x : TorusSite L) : wavePhase (0 : TorusSite L) x = 0 := by
    simp [wavePhase]
  simpa only [hzero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, IsCorrector] using hu 0

/-- The selected weak gradient of each normalized response is the phased
translate of the single-site vector resolvent in paper lines 4969–4971. -/
public theorem ou_normalized_response_gradient
    (h : TorusSectorResponseBridge.Stmt) (mass g : ℝ) (hg : 0 < g) (r : ℝ) (hr : 0 < r)
    (j : TorusSite L) (A : ℝ) (Z : TorusField L → ℂ) (G : TorusField L → TorusSite L → ℂ)
    (hZ : IsResponse (torusGibbs L mass g) (wave j) (waveCoeff j) r A Z G)
    (u : TorusField L → TorusSite L → ℂ)
    (Gu : TorusSite L → TorusField L → TorusSite L → ℂ)
    (hu : IsHResolvent (torusGibbs L mass g) mass g r
      (fun _ x => Complex.exp (wavePhase j x * Complex.I)) u Gu) (x : TorusSite L) :
    let α := responseCoeff (torusGibbs L mass g) (wave j) Z
    ∀ᵐ ψ ∂torusGibbs L mass g,
      ((L : ℂ) ^ 2) * (G ψ x / (α : ℂ)) =
        (((r ^ 2 * A : ℝ) : ℂ) / (α : ℂ)) *
          Complex.exp (wavePhase j x * Complex.I) * torusShift L x (fun ψ => u ψ 0) ψ := by
  intro α
  obtain ⟨hgrad, hsector, _⟩ := h L mass g hg r hr j A Z G hZ u Gu hu
  filter_upwards [hgrad x, hsector x] with ψ h₁ h₂
  rw [← mul_div_assoc, h₁, h₂]
  simp only [div_eq_mul_inv]
  ring

end Phi44.Proofs
