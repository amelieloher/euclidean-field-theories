module

public import Phi44Eps.Statements.S17.GoodRates
public import Phi44Eps.Statements.S17.LowerJunction
public import Phi44Eps.Statements.S17.SharpJunction
import Phi44Eps.Proofs.S17.Sharp.Fast
import Phi44Eps.Proofs.S17.Sharp.Gradient
import Phi44Eps.Proofs.S17.Sharp.Response
import Phi44Eps.Proofs.S17.Sharp.Schur

/-!
# The sharp lower junction

Paper `paper/phi44eps.tex`, Proposition 17.6, lines 7199–7273: the three parts, from the bounds at a good rate (Lemma 17.3), the error terms (Lemma 17.4), the saturation (Proposition 17.5) and the lower junction (Proposition 17.1).
-/

public section

open MeasureTheory Filter
open scoped ENNReal Matrix Topology

namespace Phi44Eps.Proofs

open Sharp

/-- The hypotheses for both rates. -/
private theorem data_of {c₁ D E Rmax T κ : ℝ} {J : JunctionConstants} {M : ObsModel} {h b' : M.Fld} {x₀ : TorusSite M.N} (hc : 0 < c₁) (hc' : c₁ ≤ 1 / 8) (hD : 1 ≤ D) (hH : TestVector.heatConst ≤ D)
    (I : Inputs c₁ D E J M Rmax) (hT : T ≤ Rmax) (hg : M.IsGoodRate J T (κ / 2)) (hsz : M.size (M.farLength J T κ) x₀ h ≤ J.Λ) (hb : 0 ≤ b') :
    ∀ κ₁ ∈ ({κ, κ / 2} : Set ℝ), Data c₁ D E J M Rmax T κ₁ (M.farLength J T κ) (M.midLength J T κ) h b' x₀ :=
  fun _ hκ₁ => ⟨I, hc, hc', hD, hH, rate_of I hT hg hκ₁, hsz, hb⟩

/-- **Proposition 17.6(i)** from Lemmas 17.3 and 17.4 and Propositions 17.5 and 17.1. -/
theorem sharpLowerJunctionResponse_of (h1 : Phi44Eps.GoodRateBounds.Stmt) (h2 : Phi44Eps.ErrorTerms.Stmt) (h3 : Phi44Eps.ResponseSaturation.Stmt) (h4 : Phi44Eps.LowerJunction.Stmt) :
    Phi44Eps.SharpLowerJunction.partResponse.Stmt := by
  intro K
  filter_upwards [exists_inputs h1 h2 h3 h4 K fun _ => TestVector.heatConst] with c₁ ⟨hc, hc', D, hD, hA, E, H⟩
  refine ⟨7 * D, by linarith, H.mono fun J M Rmax I T κ hT hg h b' x₀ hsz hb => ?_⟩
  intro R b κ₁ hκ₁
  have X := data_of hc hc' hD hA I hT hg hsz hb κ₁ hκ₁
  have hℓ : 0 < M.length (.ofReal T) κ₁ := by linarith [X.rate.len_ge, I.adm.s₀_pos]
  have hS : 0 ≤ starNormSq (c₁ / 8) R x₀ b' := starNormSq_nonneg _ _ _ _
  have h5 := (le_max_right _ _).trans (rateNormSq_le I hc hc' hD X.rate hsz hb)
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hℓ _)] at h5
  refine h5.trans ?_
  have h6 : (2 * TestVector.heatConst + 4 * D + 1) * starNormSq (c₁ / 8) R x₀ b' ≤ 7 * D * starNormSq (c₁ / 8) R x₀ b' := mul_le_mul_of_nonneg_right (by linarith) hS
  refine (mul_le_mul_of_nonneg_right h6 (Real.rpow_pos_of_pos hℓ _).le).trans_eq ?_
  ring

/-- **Proposition 17.6(ii)** from Lemmas 17.3 and 17.4 and Propositions 17.5 and 17.1. -/
theorem sharpLowerJunctionGradient_of (h1 : Phi44Eps.GoodRateBounds.Stmt) (h2 : Phi44Eps.ErrorTerms.Stmt) (h3 : Phi44Eps.ResponseSaturation.Stmt) (h4 : Phi44Eps.LowerJunction.Stmt) :
    Phi44Eps.SharpLowerJunction.partGradient.Stmt := by
  intro K
  obtain ⟨A, G⟩ := exists_gradient_le
  filter_upwards [exists_inputs h1 h2 h3 h4 K fun c => max TestVector.heatConst (A c)] with c₁ ⟨hc, hc', D, hD, hA, E, H⟩
  refine ⟨|E| + 51, H.mono fun J M Rmax I T κ hT hg h b' x₀ hsz hb => ?_⟩
  intro R b κ₁ hκ₁ s hs u hu V hV
  exact G (data_of hc hc' hD ((le_max_left _ _).trans hA) I hT hg hsz hb κ₁ hκ₁) ((le_max_right _ _).trans hA) hs.1 hs.2 hu hV

/-- **Proposition 17.6(iii)** from Lemmas 17.3 and 17.4 and Propositions 17.5 and 17.1. -/
theorem sharpLowerJunctionFast_of (h1 : Phi44Eps.GoodRateBounds.Stmt) (h2 : Phi44Eps.ErrorTerms.Stmt) (h3 : Phi44Eps.ResponseSaturation.Stmt) (h4 : Phi44Eps.LowerJunction.Stmt) :
    Phi44Eps.SharpLowerJunction.partFast.Stmt := by
  intro K
  obtain ⟨A, G⟩ := exists_fast_le
  filter_upwards [exists_inputs h1 h2 h3 h4 K fun c => max TestVector.heatConst (A c)] with c₁ ⟨hc, hc', D, hD, hA, E, H⟩
  refine ⟨|E| + 53, H.mono fun J M Rmax I T κ hT hg h b' x₀ hsz hb => ?_⟩
  exact G ((le_max_right _ _).trans hA) hg (data_of hc hc' hD ((le_max_left _ _).trans hA) I hT hg hsz hb)

end Phi44Eps.Proofs
