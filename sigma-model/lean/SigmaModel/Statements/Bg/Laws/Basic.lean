module

public import SigmaModel.Defs.Spins
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# b.cond-tower, b.exterior-conditioning, b.maximal-coupling, b.tv, b.wasserstein

Shared notation for the Gibbs updates (L239–L246), coupling (L3836, L8170–L8176),
and the total variation convention (L303).
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel.Bg

/-- The configuration index is countable, including when a period is zero. -/
instance siteCountable (t w : ℕ) : Countable (Site t w) := by
  have zmodCountable (m : ℕ) : Countable (ZMod m) := by
    cases m with
    | zero => exact inferInstanceAs (Countable ℤ)
    | succ m => infer_instance
  have := zmodCountable t
  have := zmodCountable w
  exact inferInstanceAs (Countable (ZMod t × ZMod w))

/-- Restrict a configuration to the sites off `Q`. -/
def exterior {t w n : ℕ} (Q : Finset (Site t w)) (q : Config (Site t w) n) :
    Config {x : Site t w // x ∉ Q} n :=
  fun x => q x

/-- The neighbours outside `Q` that share a bond with `Q`. -/
def exteriorNeighbours {t w : ℕ} (Q : Finset (Site t w)) : Set (Site t w) :=
  {y | y ∉ Q ∧ ∃ x ∈ Q, ∃ i : Fin 2, y = x + step t w i ∨ x = y + step t w i}

/-- Resampling in `Q` by the explicit density, with the exterior held fixed. -/
noncomputable def condUpdate {t w n : ℕ} (β : ℝ) (Q : Finset (Site t w))
    (η : Config (Site t w) n) : Measure (Config (Site t w) n) :=
  (condLaw β Q η).map fun q => glue Q q η

/-- The DLR identity for every finite Gibbs update. -/
def IsGibbsLaw {t w n : ℕ} (β : ℝ) (μ : Measure (Config (Site t w) n)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ Q, μ.bind (condUpdate β Q) = μ

/-- The two coordinate marginals of a joint measure. -/
def IsCoupling {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (π : Measure (X × Y)) : Prop :=
  π.map Prod.fst = μ ∧ π.map Prod.snd = ν

end SigmaModel.Bg
