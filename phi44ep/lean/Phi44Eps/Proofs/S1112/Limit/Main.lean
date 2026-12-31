module

public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Statements.S1112.ScalingStatements
import Phi44Eps.Proofs.S1112.Limit.SecondMoment
import Phi44Eps.Proofs.S1112.Limit.Derivatives
import Phi44Eps.Proofs.S1112.Limit.Version
import Phi44Eps.Proofs.S1112.Moments.RemoveCutoff
import Phi44Eps.Proofs.Foundations.Convergence.Uniqueness

/-! Proposition 11.2 (paper lines 3823–3847), from Proposition 10.1 and the
convergence of its derivatives. -/

public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

open ScalingLimit

theorem scalingLimitExists_of (h1 : FixedPointUniqueness.partFunctional.Stmt)
    (h2 : FixedPointUniqueness.partDerivatives.Stmt) : ScalingLimitExists.Stmt := by
  obtain ⟨C, R₀, -, hcut⟩ := removeCutoff
  obtain ⟨ε₁, hε₁, hcut⟩ := hcut R₀ le_rfl
  obtain ⟨ε₂, hε₂, hW⟩ := cutoff_limits h1 h2
  obtain ⟨B, ε₃, hε₃, hsecond⟩ := rescaledSecondMoment_of h1 h2
  refine ⟨min (min ε₁ ε₂) (min ε₃ (1 / 5)), by positivity, fun ε h0 hlt => ?_⟩
  have ha := hlt.trans_le (min_le_left _ _)
  have hb := hlt.trans_le (min_le_right _ _)
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨h0.le, (hb.trans_le (min_le_right _ _)).le⟩
  have hW' := hW ε h0 (ha.trans_le (min_le_right _ _))
  have hLog := all_log_limits hε (C := C) (R₀ := R₀)
    (fun g hg a f ha hf hfa hM R ℓ hR hℓ hr =>
      (hcut ε h0 (hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))) g hg a f ha hf hfa hM R ℓ hR hℓ hr).2.2)
    (fun g hg => (hW' g hg).1)
  have hJoint (k : ℕ) (f : Fin k → Space → ℝ) (hf : ∀ i, IsCc (f i)) :=
    critical_joint_limits hε (fun q hq => by
      obtain ⟨w, hw⟩ := hLog q hq
      exact ⟨Real.exp w, hw.1⟩) f hf
  have hFamily := finite_law_family hε
    (fun k f hf => ⟨(hJoint k f hf).1, (hJoint k f hf).2 1 one_pos⟩)
    (C := B) (fun a b f hf hfa hM => (hsecond ε h0 (hb.trans_le (min_le_left _ _)) a b f hf hfa hM).2)
  refine ⟨distribution_of_family hFamily, fun g hg k f hf => (hJoint k f hf).2 g hg, ?_, ?_⟩
  · intro f hf
    obtain ⟨w, hw, hlim⟩ := hLog f hf
    let F : Fin 1 → Space → ℝ := fun _ => f
    have hc := (hJoint 1 F (fun _ => hf)).2 1 one_pos
    have hLap : ExpBounded (fun y : Fin 1 → ℝ => Real.exp (y 0)) := by
      unfold ExpBounded
      simpa only [Fin.sum_univ_one, one_mul] using Convergence.linear_expBound (fun _ : Fin 1 => 1)
    have hconv := (hc _ (by fun_prop) hLap).2.2
    have eqR : ∀ᶠ R in atTop, (∫ y : Fin 1 → ℝ, Real.exp (y 0) ∂rescaledLaw ε 1 R F) =
        ∫ φ, Real.exp (rescaledField ε R f φ) ∂criticalLaw ε 1 := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      simpa only [Fin.sum_univ_one, one_mul, F, rescaledLaw] using laplace_map hR (criticalLaw ε 1) F
        (fun _ => hf) (fun _ => 1)
    have he := tendsto_nhds_unique (hconv.congr' eqR) (hw 1 one_pos)
    rw [scalingLaw₁, integral_map (measurable_pi_apply 0).aemeasurable Real.continuous_exp.aestronglyMeasurable]
    change Tendsto _ _ (𝓝 (Real.log (∫ y : Fin 1 → ℝ, Real.exp (y 0) ∂scalingLaw ε F)))
    rw [he, Real.log_exp]
    exact hlim
  · intro f q hf hq
    have H := hJoint 2 ![f,q] (fun i => by fin_cases i <;> assumption)
    exact derivative_limit hε (hW' 1 one_pos).1 (hW' 1 one_pos).2
      (fun f hf => (hLog f hf).imp fun _ h => ⟨h.1 1 one_pos, h.2⟩)
      hf hq H.1 (H.2 1 one_pos)

end Phi44Eps.Proofs
