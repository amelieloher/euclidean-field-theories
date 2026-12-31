module

public import SigmaModel.Proofs.Step.Long.Inputs
public import SigmaModel.Proofs.Step.Long.Region

/-! Restrict the far-prediction comparison to all unmarked angle sites of one term
(L1831–L1835). -/

public section

namespace SigmaModel.Orbit

open OrbitDomination MovedLongAux

theorem far_angle {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
    {n : ℕ} (X : StepOn 𝕜 n G G') (x : G) (Q : Finset G) (V : Config G' n)
    (ρ₀ ρ : ℝ) (hle : ρ₀ ≤ ρ)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (hM : (X.g.side : ℝ) ≤ X.M)
    (hV : ∀ b ∈ X.T'.bondsIn (X.regionOf x Q), ‖X.T'.diff V b‖ < 4 * X.u')
    (hfar : ∀ s o, wide X.g X.T' X.M 1 {o} ⊆ s.B →
      X.IsGood s (wide X.g X.T' X.M 1 {o}) →
      ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)) →
      ∀ y ∈ X.sites {o}, (Summable fun Y => |X.ker.pred y Y|) ∧
        PolynomialJetAt X.T' o 8 X.u'
          (fun V => (X.predicted {s with V := V} y : Amb n) -
            ∑' Y, X.ker.pred y Y • (V Y : Amb n)) s.V ρ₀) :
    ∀ y : angleSites X x Q,
      PolynomialJetAt X.T' (X.T.blockOf X.g X.T' y) 8 X.u'
        (fun U => (X.predicted (meanState X x Q U) y : Amb n) -
          ∑' Y, X.ker.pred y Y • (U Y : Amb n)) V ρ := by
  intro y
  let Y := X.T.blockOf X.g X.T' y
  have hwin := angle_window X x Q hg hc hM y
  have hgood := angle_good X x Q V hg hc hM y hV
  have hy : (y : G) ∈ X.sites {Y} :=
    (Tools.step_mem_sites_iff X hg hc _ _).mpr (Finset.mem_singleton_self _)
  have h := (hfar (meanState X x Q V) Y hwin hgood (near_empty X _ _) y hy).2
  simp only [predicted_meanState_change] at h
  exact ⟨h.1, fun j hj A hA => (h.2.1 j hj A hA).trans hle,
    fun j hj A hA => (h.2.2 j hj A hA).trans hle⟩

theorem angle_turn_margin {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
    {n : ℕ} (X : StepOn 𝕜 n G G') (x : G) (Q : Finset G) (V : Config G' n)
    (Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (h : ∀ Y ∈ wide X.g X.T' X.M 10 (X.placeOf x Q),
      ∀ y ∈ X.sites {Y}, X.turnSq V (movedSample X x Q V Z) y < (X.Kc * X.u / 2) ^ 2) :
    ∀ y : angleSites X x Q, X.turnSq V (movedSample X x Q V Z) y <
      (X.Kc * X.u / 2) ^ 2 := by
  classical
  intro y
  have hY := (Finset.mem_filter.mp y.property).2
  have hy : (y : G) ∈ X.sites {X.T.blockOf X.g X.T' y} :=
    (Tools.step_mem_sites_iff X hg hc _ _).mpr (Finset.mem_singleton_self _)
  exact h _ hY y hy

end SigmaModel.Orbit
