module

public import SigmaModel.Proofs.Loc.Near.ExponentParts
public import SigmaModel.Proofs.Loc.Near.WordAlgebra

/-! Smooth local ambient extensions of the frozen and restored exponents for
`LocDerivativeNear` (L3002–L3008). -/

public section

namespace SigmaModel.LocNear

variable {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ} (T : Periods G)

open Classical in
theorem local_exponent_ambient {L : ℕ} [NeZero L] {φ : ℝ → ℝ} {C : ℝ}
    (K : StepRules) (hv : K.geom.IsValid φ L C) (i : ℕ) (b u rad : ℝ) (restore : Bool)
    (σ : ℕ → ℕ → ℝ) (ha : CoefBound (K.poly i) σ C)
    (M : ℕ) (δ : ℝ) (F : TermFamily ℝ n G) (hF : F.IsRegular T 8 M u 64 δ)
    (hb : 1 ≤ b) (hu : 0 < u) (hu' : u ≤ 1) (base q : Config G n) (S : Finset G)
    (hshort : ∀ e : EdgeOf G, e.1 ∈ S ∨ T.tip e ∈ S → ‖T.diff base e‖ ≤ u)
    (hq : ∀ Y, T.Short u Y base → ∀ e ∈ Y, ‖T.diff q e‖ < 4 * u) :
    ∃ f : (G → Amb n) → ℝ, ∃ c : ℝ, ContDiffAt ℝ 8 f (Bg.ambientConfig q) ∧
      ∀ p, (∀ x ∉ S, p x = q x) →
        locExponent T K i b u F restore rad base p = f (Bg.ambientConfig p) + c := by
  obtain ⟨_, _, _, _, hpoly⟩ := polynomial_local n 8 σ (fun p hp => (ha p hp).1)
  obtain ⟨fP, cP, hfP, hP, _⟩ := hpoly T (K.poly i) C ha b hb K.sym
    (fun p o d => polyShort T K u base p o d ∧ (restore = true → polyWithin T K rad p o d))
    0 le_rfl (fun p _ o d _ => by unfold polyLength; positivity) S q
  obtain ⟨fS, hfS, hS⟩ := frozen_smooth_ambient T F hF hu hu'
    (fun P => restore = true → LocWithin T rad P) base q hq
  let fK := kineticQuadratic T (chordWeight T K.geom u restore base)
    (rootWeight T K.geom u restore base) K.geom i S q
  let cK := longChordTerm T K.geom u restore base q
  have hfK : ContDiff ℝ (⊤ : ℕ∞) fK := kineticQuadratic_smooth T _ _ _ _ _ _
  let f := fun v => -b * fK v - fP v - fS v
  refine ⟨f, -b * cK - cP, ?_, fun p hp => ?_⟩
  · exact ((contDiffAt_const.mul (hfK.contDiffAt.of_le (by simp))).sub hfP.contDiffAt).sub hfS
  · rw [locExponent_parts, kinetic_restrict T hv i u restore base q p S hshort hp,
      hP p hp, ← hS p]
    dsimp [f, fK, cK]
    ring

omit [Fintype G] in
theorem short_under_motion {u : ℝ} (hu : 0 < u)
    (base q : Config G n) (hq : ∀ x, ‖(q x : Amb n) - base x‖ ≤ u) :
    ∀ Y, T.Short u Y base → ∀ e ∈ Y, ‖T.diff q e‖ < 4 * u := by
  intro Y hY e he
  have h : T.diff q e =
      T.diff base e + ((q (T.tip e) : Amb n) - base (T.tip e)) - ((q e.1 : Amb n) - base e.1) := by
    unfold Periods.diff
    abel
  rw [h]
  refine (norm_sub_le _ _).trans_lt ?_
  have h₁ := norm_add_le (T.diff base e) ((q (T.tip e) : Amb n) - base (T.tip e))
  linarith [h₁, hY e he, hq (T.tip e), hq e.1]

end SigmaModel.LocNear
