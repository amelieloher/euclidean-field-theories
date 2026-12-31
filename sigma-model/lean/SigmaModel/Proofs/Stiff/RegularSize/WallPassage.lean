module

public import SigmaModel.Proofs.Stiff.WallLimit.Main
public import SigmaModel.Proofs.Stiff.RegularFreeEnergy.Limit

/-! # Passing the size estimate to the compact integral (P2:L2516–2517, L2564, L2695). -/

public section

namespace SigmaModel.RegularSizeEstimate

open Compact Stiff Filter MeasureTheory
open scoped Topology

/-- All the positive-order wall free-energy jets used in the size estimate
converge to jets of the output multiplied by the trial ratio. -/
theorem wall_output_jet_limit {g : Grid} {d : ℕ} (hd : 2 ≤ d) (D : ConditionalData g d)
    {c B a csp M' p Cc ac Ch ch vh : ℝ} {M Ader : ℕ → ℝ} {j : ℕ}
    (hD : D.Input c B a csp M' p Cc ac Ch ch vh M Ader j)
    (hsupport : ∀ V ∈ chart (2*D.tests.τ), ∀ q : Config g.X (d+1),
      (∀ x, residualChord q (D.centres V) x ≤ 2*D.tests.σ) → q ∈ chart (D.tests.τ/2))
    {V : Config g.Y (d+1)} (hV : V ∈ chart (2*D.tests.τ))
    {E : Frame d g.X} (hE : Stiff.IsFrame (D.pred V) E)
    (hcentre : ∀ x, ‖(D.centres V x : Amb (d+1)) - D.pred V x‖ + 2*D.tests.σ < D.tests.τ/32)
    {θ γ : ℝ} {N₀ m : ℕ} (hb : 0 < D.b) (hτ : 0 < D.tests.τ) (hτ₁ : D.tests.τ < 1)
    (hθ : 0 < θ) (hγ : 0 < γ) (hreg : D.outputRegular θ)
    (hpot : ∀ n ≥ N₀, EuclidPotential (D.WM V E n) γ)
    (hfam : ∀ n ≥ N₀, ∃ U : Set (g.Y × Fin (d+1) → ℝ),
      fieldCoord V ∈ U ∧ EuclidFamily U (D.ambientFamily V E (some n)) γ)
    (hm : m ≠ 0) (hm₈ : m ≤ 8) (I : Fin m → g.Y) (v : Fin m → Amb (d+1)) :
    Tendsto (fun n => jet (D.logIntegral V E (some n)) V I v) atTop
      (𝓝 (jet (fun V' => θ * D.output θ V') V I v)) := by
  obtain ⟨area, harea, hlimit⟩ := ConditionalWallLimit.proof d hd
  have hconst : ContDiffOn ℝ (↑(⊤ : ENat))
      (normalizedExtension (fun _ : Config g.X (d+1) => (1 : ℝ))) (ambientChart Set.univ) := by
    refine (contDiffOn_const (c := (1 : ℝ))).congr ?_
    intro w hw
    rw [normalizedExtension, dite_eq_left hw.1]
  have h := hlimit g D c B a csp M' p Cc ac Ch ch vh M Ader j hD hsupport V hV E hE hcentre
    (RegularFreeEnergy.norm_q D hE hτ hτ₁) ⟨γ, N₀, hγ, hpot⟩
    (fun _ => (1 : ℝ)) hconst
  apply RegularFreeEnergy.tendsto_jet_logIntegral D hE hb hτ hτ₁ hθ
    (pow_pos harea (Fintype.card g.X)) hV hreg hfam hm I v
  intro k hk σ
  have hd := h k (hk.trans hm₈) (I ∘ σ) (v ∘ σ)
  have he : (fun V' =>
      ∫ q in chart D.tests.τ, (1 : ℝ) *
        g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z q V'
          ∂productUnif g.X (d+1)) =
      g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z := by
    funext V'
    simp only [Grid.regularFactor, one_mul]
  rw [he] at hd
  exact hd

/-- A uniform bound for the approximating derivatives passes to the exact
output jet, including after subtraction of any fixed scalar. -/
theorem abs_jet_le_of_wall_limit {g : Grid} {d m : ℕ} (D : ConditionalData g d)
    {V : Config g.Y (d+1)} {E : Frame d g.X} {θ : ℝ}
    (I : Fin m → g.Y) (v : Fin m → Amb (d+1)) {S A : ℝ}
    (hlim : Tendsto (fun n => jet (D.logIntegral V E (some n)) V I v) atTop
      (𝓝 (jet (fun V' => θ * D.output θ V') V I v)))
    (hB : ∃ N₀, ∀ n ≥ N₀, |jet (D.logIntegral V E (some n)) V I v - S| ≤ A) :
    |jet (fun V' => θ * D.output θ V') V I v - S| ≤ A := by
  obtain ⟨N₀, hN₀⟩ := hB
  have h := (hlim.sub_const S).abs
  exact le_of_tendsto h ((eventually_ge_atTop N₀).mono hN₀)

end SigmaModel.RegularSizeEstimate
