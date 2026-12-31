module

public import SigmaModel.Proofs.Stiff.Convexity.Proof
public import SigmaModel.Proofs.Stiff.Inverse.Range

/-!
# ConditionalInverse: uniform estimates for the fixed-field laws and weak inverses
P2:L2500–2509 and P2:L2520–2566.
-/

public section

namespace SigmaModel.ConditionalInverse

open MeasureTheory Compact Stiff
open scoped ENNReal NNReal

/-- The minimizer, the fixed-field laws and the inverse estimates use uniform constants. -/
theorem base_estimates :
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ c B a vh : ℝ,
    0 < c → 0 < B → 0 < a → 0 < vh →
  ∀ (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2)),
  ∃ cstar Cstar : ℝ, 0 < cstar ∧ 2*cstar ≤ a ∧ 0 < Cstar ∧
  ∀ csp : ℝ, 0 < csp → ∃ L₀ : ℕ, 10 ≤ L₀ ∧
  ∀ L : ℕ, L₀ ≤ L → 8 ≤ L*csp →
  ∀ M M' p Cc ac : ℝ, 0 < M → 0 < M' → 0 < p → 0 < Cc → 0 < ac →
  ∃ τ₀ σ₀ CL cL : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧
    0 < CL ∧ 0 < cL ∧
  ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
  ∀ (penCut : PassProfile (2*tests.σ^2) (4*tests.σ^2)) (wallCut : PassProfile 1 2),
  ∀ (j : ℕ) (Ader : ℕ → ℝ) (Ch ch : ℝ),
    0 < Ch → 0 < ch →
  ∃ b₀ : ℝ, 1 ≤ b₀ ∧
  ∃ N₀ : ℕ, 1 ≤ N₀ ∧
  ∀ (g : Grid), g.L = L → ∀ (D : ConditionalData g d), D.φ = φ → D.tests = tests →
    D.trunc = trunc → D.radial = radial → D.wallCut = wallCut →
    HEq D.penCut penCut → b₀ ≤ D.b →
    D.Input c B a csp M' p Cc ac Ch ch vh (fun _ => M) Ader j →
    ∀ V ∈ chart (2*tests.τ),
    (∀ x, 3/4 < ‖g.predict φ D.incoming.K V x‖) ∧
    (∃ E : Frame d g.X, Stiff.IsFrame (D.pred V) E) ∧
    ∀ E : Frame d g.X, Stiff.IsFrame (D.pred V) E →
    ∃ zstar : EuclidCoords g.X d, (∀ z, D.W V E zstar ≤ D.W V E z) ∧
      (∀ z, D.W V E z ≤ D.W V E zstar → z = zstar) ∧
      (∀ x, ‖euclidSite zstar x‖ ≤ CL * tests.τ^3 ∧
        ‖euclidSite zstar x‖ < tests.τ/64) ∧
      ∀ N : Option ℕ, (∀ m, N = some m → N₀ ≤ m) →
        let Wn := match N with | none => D.W V E | some m => D.WM V E m
        EuclidPotential Wn (cstar / (L : ℝ)^2) ∧ ConditionalRange cstar Cstar Wn ∧
        Integrable (fun z => Real.exp (-D.b * Wn z)) ∧ 0 < euclidPartition D.b Wn ∧
        IsProbabilityMeasure (euclidLaw D.b Wn) ∧
        (∀ x u, 0 ≤ u → euclidLaw D.b Wn {z | u < ‖euclidSite (z-zstar) x‖} ≤
          ENNReal.ofReal (CL * Real.exp (-cL * D.b * u^2))) ∧
        ConditionalInverseBound D.b cstar Cstar Wn := by
  intro d hd φ hφ c B a vh hc hB ha hvh trunc radial
  have hconv := ConditionalConvexity.proof d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨c₁, C₁, hc₁, hC₁, hconv⟩ := hconv
  obtain ⟨r, C, hr, hra, hC, hinv⟩ := uniform_inverse_constants ha hc₁ hC₁
  refine ⟨r, C, hr, hra, hC, fun csp hsp => ?_⟩
  obtain ⟨L₀, hL₀, hconv⟩ := hconv csp hsp
  refine ⟨L₀, hL₀, fun L hL hLc M M' p Cc ac hM hM' hp hCc hac => ?_⟩
  have hLp : 0 < L := lt_of_lt_of_le (by decide : 0 < 10) (hL₀.trans hL)
  obtain ⟨τ₀, σ₀, CL, cL, hτ₀, hτ, hσ₀, hσ, hCL, hcL, hconv⟩ :=
    hconv L hL hLc M M' p Cc ac hM hM' hp hCc hac
  refine ⟨τ₀, σ₀, CL, cL, hτ₀, hτ, hσ₀, hσ, hCL, hcL, ?_⟩
  intro tests htests hradii pen wall j Ader Ch ch hCh hch
  obtain ⟨b₀, hb₀, N₀, hN₀, hconv⟩ :=
    hconv tests htests hradii pen wall j Ader Ch ch hCh hch
  refine ⟨b₀, hb₀, N₀, hN₀, ?_⟩
  intro g hg D hφ' ht' htr hrad hw hp' hb hi V hV
  obtain ⟨hpred, hframe, hconv⟩ :=
    hconv g hg D hφ' ht' htr hrad hw hp' hb hi V hV
  refine ⟨hpred, hframe, fun E hE => ?_⟩
  obtain ⟨zstar, hzstar, hunique, hsize, hconv⟩ := hconv E hE
  refine ⟨zstar, hzstar, hunique, hsize, fun N hN => ?_⟩
  obtain ⟨hpot, hrange, hint, hpart, hprob, htail⟩ := hconv N hN
  have hb' : 0 < D.b := lt_of_lt_of_le zero_lt_one (hb₀.trans hb)
  rw [← hg] at hpot ⊢
  obtain ⟨hpot', hrange', hweak⟩ := hinv (hg ▸ hLp) hb' hpot hrange hprob
  exact ⟨hpot', hrange', hint, hpart, hprob, htail, hweak⟩

end SigmaModel.ConditionalInverse
