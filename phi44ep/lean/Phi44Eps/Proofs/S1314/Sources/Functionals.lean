module

public import Phi44Eps.Statements.S9.LinearEquation
public import Phi44Eps.Statements.S1314.ResponseSources
import Phi44Eps.Proofs.S1314.Sources.Insertion
import Phi44Eps.Proofs.S1314.Sources.Mass
import Phi44Eps.Proofs.S1314.Sources.MassResponse

/-!
# The two functions of the source in Section 14

Paper `paper/phi44eps.tex`, lines 5158–5169 and 5194–5196: the mean of the insertion and the derivative of `log Z_R` in the bare mass are solutions of (e.therm.linear) with the properties that Lemma 14.3 assumes, and `θ_R` of them is the response and the
derivative of `-log χ_R`. The bounds of the linear equation (`LinearEquation.partLoss.Stmt`) are not used.
-/

public section

open Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

open SourceFlow Transfer

/-- **The two functions of the source in Section 14.** -/
theorem sourceFunctionals_of (_h : Phi44Eps.LinearEquation.partLoss.Stmt) : Phi44Eps.SourceFunctionals.Stmt := by
  filter_upwards [exists_lawBounds] with Cw hCw
  obtain ⟨C, Cl, cl, hK⟩ := hCw
  refine hK.mono fun K _ h => ?_
  obtain ⟨hR1, ε₀, hε₀, h⟩ := h
  refine ⟨min ε₀ (1 / 10), lt_min hε₀ (by norm_num), fun ε hε0 hε g lam hgb r R₁ hr hrR hw => ?_⟩
  obtain ⟨hε', h⟩ := h ε hε0.le (hε.trans_le (min_le_left _ _))
  have H := (h g lam hgb (Set.Ico K.Rstar R₁) hw (fun t ht s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩) fun t ht => ht.1).subset (J := Set.Ico r R₁) fun t ht => ⟨hr.trans ht.1, ht.2⟩
  have hr1 := hR1.trans hr
  have hr0 := one_pos.trans_le hr1
  have hp : IsFlowParam ε g lam := ⟨hε0.le, (hε.trans_le (min_le_right _ _)).le, hgb⟩
  refine ⟨isSourceSolution_insertion hε' hr1 H, isSourceSolution_mass hε' hr1 H, fun R hR => ?_⟩
  have hR0 := hr0.trans_le hR.1
  have hχ := H.chi R hR
  have hθ := response_pos hp hr0 hR0 hχ
  refine ⟨fun l hl k hk q hq => ⟨?_, (hasDerivAt_logZ hε' hgb (hr1.trans hR.1) hχ hk hl hq).differentiableAt⟩, hθ, summable_insertion_two hp hr1 H hR, ?_, summable_massJet_two hp hr1 H hR, hasDerivAt_log_chi hp hr1 H hR⟩
  · exact summable_pairTerm (lawFam_below hε' hr1 H hR.2) (fastFam_flowKernel_const ε hr0 _) (r := R) ⟨hR.1, le_rfl⟩ hl hk hq
  · rw [jetResponse_responseJet, jetResponse_insertionJet hp hr0 hR0 hχ, div_self hθ.ne']

end Phi44Eps.Proofs
