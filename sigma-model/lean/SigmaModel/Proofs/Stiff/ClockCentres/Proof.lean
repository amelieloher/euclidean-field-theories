module

public import SigmaModel.Statements.Stiff.ClockSupply
public import SigmaModel.Statements.Stiff.ClockParts
public import SigmaModel.Proofs.Compact.LocalCentres.LocalCentres

/-!
# `ClockCentres`: the simultaneous centres at the constants of the rules (P2:L980–988, L1029–1093)

The centres are those of `CompactLocalCentres` with `cstar = min c a`, `Cstar = B`, the margin
rate `η` of the rules, and the constant of `StepRegularEnergy` with the rate `csp`. For both grids,
`Incoming.Valid` follows from `ClockRules.Level`: the symmetry and zero sums of the scalar Hessian
from `ScalarHessianMatrix`, its quadratic bounds and the prediction from `ClockRules.Predictions`.
-/

public section

open SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff SigmaModel.Hist

namespace SigmaModel

namespace ClockCentres

/-- The constant of an increment match may be increased. -/
private theorem match_mono {R R' n : ℕ} [NeZero R] [NeZero R'] {same : Bool} {τ C η : ℝ}
    {s₀ : ℕ} {U : Config (Site R R) n → ℝ} {U' : Config (Site R' R') n → ℝ} (hC : 1 ≤ C)
    (hm : IncrementMatch same τ 1 η s₀ U U') : IncrementMatch same τ C η s₀ U U' := by
  intro A A' s hs m hsame q₀ q₁ v₀ v₁ h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  refine (hm A A' s hs m hsame q₀ q₁ v₀ v₁ h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _))
    (Real.exp_nonneg _)

/-- The bounds of one energy on one grid give `Incoming.Valid`. -/
private theorem valid_of {g : Grid} {n : ℕ} {I : Incoming g n} {φ : ℝ → ℝ}
    {τ C csp c a B η : ℝ} {s₀ : ℕ} (hC : 1 ≤ C) (hB : 0 ≤ B)
    (hreg : IsRegularEnergy τ C csp I.U) (hH : IsScalarHessian I.U I.K)
    (hQ : IsQuadratic c B csp I.K) (hP : g.PredictionBound φ I.K a B)
    (hm : IncrementMatch true τ 1 η s₀ I.U I.U) :
    I.Valid φ τ C csp (min c a) B csp η s₀ := by
  refine ⟨hreg, hH, ⟨hQ.1, hQ.2.1, fun f => ?_, hQ.2.2.2⟩, fun x Y μ => ?_, match_mono hC hm⟩
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_) (hQ.2.2.1 f)
    · exact mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · refine (hP x Y μ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB)
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg _)

end ClockCentres

/-- The simultaneous centres at the constants of the rules, P2:L980–988, L1029–1093. -/
theorem ClockCentres.proof_of (hSH : ScalarHessianMatrix.Stmt) (hSE : StepRegularEnergy.Stmt) :
    ClockCentres.Stmt := by
  intro d hd φ hφ c B a csp η hc hB ha hcsp hη
  have hn : 3 ≤ d+1 := by omega
  obtain ⟨L₀, hL₀, h⟩ := CompactLocalCentres.proof (d+1) hn φ hφ (min c a) B csp η
    (lt_min hc ha) hB hcsp hη
  refine ⟨L₀, hL₀, fun L hL M M' hM hM' => ?_⟩
  obtain ⟨C, hC, hE⟩ := hSE (d+1) hn M M' B csp hM hM' hB hcsp
  obtain ⟨D, ac, τ₀, hD, hac, hτ₀, hτ₁, h⟩ := h L hL C csp (zero_lt_one.trans_le hC) hcsp
  refine ⟨D, ac, τ₀, hD, hac, hτ₀, hτ₁, fun k τ σ hk hτ hττ hσ => ?_⟩
  obtain ⟨δ₀, A, hδ₀, -, hA, h⟩ := h k τ σ hk hτ hττ hσ
  refine ⟨δ₀, A, hδ₀, hA, fun δ hδ hδδ => ?_⟩
  obtain ⟨j, smin, -, hj1, hj2, hj3, hj4, Ader, hAder, h⟩ := h δ hδ hδδ
  refine ⟨j, smin, Ader, hAder, hj1, hj2, hj3, hj4, ?_⟩
  intro r hrφ hrc hrB hra hrcsp hrη hrL hrM hrM' hrCc hrac hrk hrτ hrσ hrδ hrj hrA hs
    hsize _ hpred
  subst hrφ hrc hrB hra hrcsp hrη hrL hrM hrM' hrCc hrac hrk hrτ hrσ hrδ hrj hrA
  obtain ⟨bP, hbP, hpred⟩ := hpred
  refine ⟨max bP (r.t.τ^2)⁻¹, le_max_of_le_left hbP, fun g g' hp b hb k' I I' κ hlev => ?_⟩
  have key : ∀ g : Grid, g.Legal → g.L = r.L → ∀ I : Incoming g (d+1),
      StepRegular r.t.τ r.csp b r.M r.M' r.p I.U I.K →
      IncrementMatch true r.t.τ 1 r.η r.s₀ I.U I.U →
      StripBound r.L r.α r.A r.E r.cK I.K (planeFold g.fine (convKer κ)) →
      I.Valid r.φ r.t.τ C r.csp (min r.c r.aPred) r.B r.csp r.η r.s₀ := by
    intro g hg hgL I hreg hm hstrip
    obtain ⟨hsym, hsum⟩ := hSH (d+1) hn g.fine r.t.τ r.csp b r.M r.M' r.p I.U I.K hτ hreg
    obtain ⟨hQ, -, -, -, -, -, -, hPB, -⟩ := hpred b ((le_max_left _ _).trans hb) g hg hgL
      k' κ I.K hlev.bound hsym hsum hstrip
    have hen := hE g.fine r.t.τ b r.p I.U I.K hτ (hττ.trans hτ₁.le) hreg hsym hsum hQ.2.2.2
    exact ClockCentres.valid_of hC hB.le hen hreg.2.2.1 hQ hPB hm
  have hvalid := key g hp.legal.1 hp.block.1 I hlev.actual.1 hlev.actual.2 hlev.strip
  have hvalid' := key g' hp.legal.2 hp.block.2 I' hlev.reference.1 hlev.reference.2 (by
    intro x y
    rw [hlev.kernel, sub_self, abs_zero]
    have hA' := hsize.strip.1
    have hE' := hsize.strip.2.1
    unfold stripWeight
    positivity)
  have hmargin := hp.margin
  have hroom := hp.room
  obtain ⟨Sstar, S, Sstar', S', h1, h2, h3, h4, h5, h6⟩ := h r.s₀ hs b
    ((le_max_right _ _).trans hb) g g' I I' hp.legal.1 hp.legal.2 hp.block.1 hp.block.2
    (le_min (by omega) (by omega)) (by omega) (by omega) hp.reference hlev.symmetry
    hvalid hvalid' (ClockCentres.match_mono hC hlev.pair)
  exact ⟨S, S', ⟨Sstar, h1⟩, ⟨Sstar', h2⟩, h3, h5, h6, h4⟩

end SigmaModel
