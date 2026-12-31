module

public import SigmaModel.Statements.Stiff.ClockParts
public import SigmaModel.Proofs.Stiff.ClockPasses.Pass
import SigmaModel.Proofs.Stiff.ScalarHessianMatrix.Proof

/-! Assembly on both grids in `ClockPasses`, P2:L1114–1115, L1510–1512. -/

public section

open SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff

namespace SigmaModel.ClockPasses

/-- Pass inputs on one legal grid once its prediction and centre estimates are supplied. -/
@[expose] def GridPassSupply {d : ℕ} (r : ClockRules d) (P : PassConstants r.t.τ) : Prop :=
  ∀ (g : Grid), g.Legal → g.L = r.L →
    100 * (P.M + r.j + r.t.rcut + 1) ≤ g.coarse →
    ∀ b ≥ (1 : ℝ), ∀ (I : Incoming g (d+1)),
      g.PredictionBound r.φ I.K r.aPred r.B → (∀ x, ∑ Y, g.P r.φ I.K x Y = 1) →
    ∀ Sstar S, CompactCentreEstimates g r.φ I b r.t.τ r.t.kpen r.t.δ r.t.σ
      r.Cc r.ac r.Ader r.j Sstar S → r.PassInput P b (r.input P g I S)

/-- The level and centre hypotheses supply the premises on both grids. -/
theorem passes_of {d : ℕ} (hn : 3 ≤ d+1)
    {r : ClockRules d} {P : PassConstants r.t.τ}
    (hτ : 0 < r.t.τ) (hs : r.Sizes) (hpred : r.Predictions) (hG : GridPassSupply r P) :
    r.Passes P := by
  obtain ⟨b₀, hb₀, hpred⟩ := hpred
  let N : ℕ := 100 * (P.M + r.j + r.t.rcut + 1)
  refine ⟨b₀, N, hb₀, ?_⟩
  intro g g' hp hN b hb k I I' κ hlev S S' hcen
  have hsize : N ≤ g.coarse := by exact_mod_cast hN
  have hroom := hp.room.2
  have hsize' : N ≤ g'.coarse := by omega
  have key (G : Grid) (hGlegal : G.Legal) (hGL : G.L = r.L) (hGN : N ≤ G.coarse)
      (J : Incoming G (d+1)) (hreg : StepRegular r.t.τ r.csp b r.M r.M' r.p J.U J.K)
      (hstrip : StripBound r.L r.α r.A r.E r.cK J.K (planeFold G.fine (convKer κ)))
      (T : Config G.Y (d+1) → Config G.X (d+1))
      (hC : ∃ Tstar, CompactCentreEstimates G r.φ J b r.t.τ r.t.kpen r.t.δ r.t.σ
        r.Cc r.ac r.Ader r.j Tstar T) : r.PassInput P b (r.input P G J T) := by
    obtain ⟨hsym, hsum⟩ := ScalarHessianMatrix.proof (d+1) hn G.fine r.t.τ r.csp b
      r.M r.M' r.p J.U J.K hτ hreg
    obtain ⟨_, _, _, _, _, _, _, hP, hrows, _⟩ :=
      hpred b hb G hGlegal hGL k κ J.K hlev.bound hsym hsum hstrip
    obtain ⟨Tstar, hT⟩ := hC
    exact hG G hGlegal hGL hGN b (hb₀.trans hb) J hP hrows Tstar T hT
  refine ⟨key g hp.legal.1 hp.block.1 hsize I hlev.actual.1 hlev.strip S hcen.actual,
    key g' hp.legal.2 hp.block.2 hsize' I' hlev.reference.1 ?_ S' hcen.reference⟩
  intro x y
  rw [hlev.kernel, sub_self, abs_zero]
  have hA := hs.strip.1
  have hE := hs.strip.2.1
  unfold stripWeight
  positivity

end SigmaModel.ClockPasses
