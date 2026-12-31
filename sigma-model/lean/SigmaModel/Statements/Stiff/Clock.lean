module

public import SigmaModel.Defs.Stiff.Export

/-!
# t.grad.scales, P2:L2945–3060
The common clock is constructed by the normalizing affine coefficient on the
reference plane, including at the output of the step which could first exit.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff
open scoped ENNReal Matrix

namespace SigmaModel

/-- The compact clock. The order of the constants is: the floor for a₂; the rates, the strip
amplitudes, the precision constants and ε; L; the free tower and the regularity, centre, noise
and penalty constants; τ; the bound for T; σ; the mesh floor and the chord function; the tests,
a₂, the cutoff and S; δ; the margin, the moving radius and the centres; the move constants; the
fixed factor a; H; β; the period R; the chain. P2:L2345–2350, L2383, L2947–2971,
L3044–3058. -/
def CompactStiffness.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ → ∀ a₂Min : ℝ,
  ∃ (F : FormClass) (c B aPred h cK csp η α A E ε : ℝ),
    0 < h ∧ h < F.rate/4 ∧ 0 < cK ∧ 0 < csp ∧ 0 < η ∧ 0 < α ∧
    8*csp < cK ∧ cK < h/4 ∧ α < cK/8 ∧ α < η/100 ∧ α ≤ csp/2 ∧ α ≤ 1/2 ∧
    0 < A ∧ 0 < E ∧ 0 < c ∧ 0 < B ∧ 0 < aPred ∧ 0 < ε ∧
  ∃ L₀ : ℕ, 1000000 < L₀ ∧
  ∀ L : ℕ, L₀ ≤ L → IsDyadic L →
    8 ≤ L*min cK (min csp η) →
  ∃ (κ₀ : ℕ → Lattice → ℝ) (C₀ : ℕ → Lattice → Lattice → ℝ),
    κ₀ 0 = laplaceForm ∧ (∀ i, IsForm F (κ₀ i)) ∧
    IsFreeTower (fun _ => ordinaryGrid φ L) κ₀ C₀ ∧
  ∃ (M : ℕ → ℝ) (M' p CL C₁ cρ ρ Cc ac hNoise kpen ζ τ₀ : ℝ),
    (∀ m, 0 < M m) ∧ 0 < M' ∧ 0 < p ∧ 0 < CL ∧ 0 < C₁ ∧
    0 < cρ ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < Cc ∧ 0 < ac ∧
    0 < hNoise ∧ 0 < kpen ∧ 0 < ζ ∧ ζ ≤ 1 ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
  ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ Tmax : ℝ, 0 < Tmax →
  ∃ σ₀ : ℝ, 0 < σ₀ ∧ σ₀ ≤ τ/100 ∧
  ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ →
  ∀ (meshMin : ℝ → ℕ) (pathChord : ℝ → ℝ),
    (∀ a₂ > 8, 3*a₂ ≤ pathChord a₂) →
  ∃ (t₀ : Tests) (a₂ : ℝ) (cut : PassProfile 1 2) (S : ℝ),
    t₀.Valid ∧ t₀.τ = τ ∧ t₀.σ = σ ∧ t₀.h = hNoise ∧
    t₀.kpen = kpen ∧ t₀.ζ = ζ ∧ t₀.T ≤ Tmax ∧ 8 < a₂ ∧ a₂Min ≤ a₂ ∧
    meshMin a₂ ≤ t₀.mesh ∧ 0 < S ∧
    Real.sqrt t₀.δ ≤ τ^3 ∧ Real.sqrt (kpen*t₀.δ) ≤ σ/8 ∧
  ∀ δ : ℝ, 0 < δ → δ ≤ t₀.δ →
    let t := {t₀ with δ := δ}
    ∃ (j s₀ radius : ℕ) (Ader : ℕ → ℝ),
      (∀ m, 0 < Ader m) ∧ L^2 ≤ s₀ ∧ 1000*(j+L+2) ≤ s₀ ∧
      (s₀ : ℝ) ≤ S*(1+|Real.log δ|) ∧
    ∃ (Cmove : ℝ) (Pmove : ℕ) (cDrop cPath : ℝ),
      1 ≤ Cmove ∧ 0 < cDrop ∧ 0 < cPath ∧
    ∀ a : ℝ, 0 < a →
    let D₀ := C₁+2
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ D₀ ≤ H₀ ∧
    ∀ H ≥ H₀, ∃ β₀ : ℝ, H ≤ β₀ ∧
    ∀ β ≥ β₀, ∀ R : ℕ, a*rBeta n β ≤ R →
      let s : Schedule := ⟨n,L,H,β,D₀,R,t.mesh⟩
      ∃ hs : s.Valid, ∃ D : Chain s hs,
        D.Exports
          { φ := φ, F := F, κ₀ := κ₀, h := h, CL := CL, csp := csp, η := η, α := α, A := A,
            E := E, cK := cK, M := M, M' := M', p := p, c := c, B := B, aPred := aPred,
            Cc := Cc, ac := ac, C₁ := C₁, cρ := cρ, ρ := ρ, ε := ε, t := t, a₂ := a₂,
            a₃ := pathChord a₂, cut := cut, j := j, s₀ := s₀, radius := radius, Ader := Ader,
            Cmove := Cmove, Pmove := Pmove, cDrop := cDrop, cPath := cPath }

end SigmaModel
