module

public import SigmaModel.Proofs.Exp.IntegralBase.TransferPrep
public import SigmaModel.Statements.Exp.Local

/-! The localized marginal integral and its output support, L1487–L1491. -/

public section

namespace SigmaModel.IntegralBase

open MeasureTheory Filter Set Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
    (C : Finset (StepLabel G G')) (base : Config G' n) (choice : G' → Option Lattice)
    (a b : ℝ)

local notation "B" => X.selections.support C
local notation "m" => StepOn.patternOf C
local notation "ηType" => Config (X.fixed B m) n
local notation "ZType" => (X.free B m × Fin n → ℝ)

@[expose] noncomputable def marginal (η : ηType) (V : Config G' n) : 𝕜 :=
  ∫ Z, localIntegrand X C base choice a b V (X.sample B m V η Z) ∂X.noise n B m

theorem marginal_frozen (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hlocal : ∀ V, DependsOn (X.integrand B C V choice)
      ((readSites X B C ∪ X.fixed B m : Finset G) : Set G))
    (η : ηType) (V : Config G' n) :
    marginal X C base choice a b η V =
      let W := freezeConfig B base V
      (graphGuard X.T' (X.selections.graph X.T' C) a b W : 𝕜) *
        ∫ Z, X.integrand B C W choice (X.sample B m W η Z) ∂X.noise n B m := by
  let W := freezeConfig B base V
  have he (Z : ZType) :
      X.integrand B C W choice (X.sample B m V η Z) =
        X.integrand B C W choice (X.sample B m W η Z) := by
    apply hlocal W
    intro x hx
    have hx' : x ∈ X.sites B := by
      rcases Finset.mem_union.mp hx with hx|hx
      · exact (Finset.mem_filter.mp (read_subset_free X B C hx)).1
      · exact (Finset.mem_filter.mp hx).1
    exact (sample_on_region X hg hc B m V W (freeze_agrees B base V) η Z x hx').symm
  let c : 𝕜 := graphGuard X.T' (X.selections.graph X.T' C) a b W
  change (∫ Z, c * X.integrand B C W choice (X.sample B m V η Z) ∂X.noise n B m) =
    c * ∫ Z, X.integrand B C W choice (X.sample B m W η Z) ∂X.noise n B m
  rw [integral_const_mul]
  exact congrArg (c * ·) (integral_congr_ae (Filter.Eventually.of_forall he))

theorem marginal_local (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hlocal : ∀ V, DependsOn (X.integrand B C V choice)
      ((readSites X B C ∪ X.fixed B m : Finset G) : Set G))
    (η : ηType) : DependsOn (marginal X C base choice a b η) (B : Set G') := by
  intro V W h
  rw [marginal_frozen X C base choice a b hg hc hlocal,
    marginal_frozen X C base choice a b hg hc hlocal]
  have he : freezeConfig B base V = freezeConfig B base W := by
    funext y
    by_cases hy : y ∈ B
    · simp [freezeConfig,hy,h y hy]
    · simp [freezeConfig,hy]
  rw [he]

theorem marginal_measurable_eta (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hlocal : ∀ V, DependsOn (X.integrand B C V choice)
      ((readSites X B C ∪ X.fixed B m : Finset G) : Set G))
    (V : Config G' n)
    (hmeas : Measurable fun p : ηType × ZType =>
      X.integrand B C (freezeConfig B base V) choice
        (X.sample B m (freezeConfig B base V) p.1 p.2))
    [SFinite (X.noise n B m)] :
    Measurable fun η => marginal X C base choice a b η V := by
  simp only [marginal_frozen X C base choice a b hg hc hlocal]
  exact measurable_const.mul
    (StronglyMeasurable.integral_prod_right' hmeas.stronglyMeasurable).measurable

end SigmaModel.IntegralBase

