module

public import KPZ.Statements.Sec07.OrderedMatrix
public import KPZ.Statements.Foundations.MeasurementIntegrals
import KPZ.Proofs.Sec07.Ordered.Scaling

/-! Proposition 7.6. The two endpoint predictions give the
composition at the common end. Instantaneous increments give conjugation, and dilation
identifies the joint laws and the spaces of tests.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ

open OrderedProof

/-- The ordered increment matrices multiply under time addition and transform by
conjugation under a coboundary or the change of radius. -/
public theorem orderedIncrementMatrixIdentities_of (h : Foundations.ConditionalPredictionLp.Stmt) :
    OrderedIncrementMatrixIdentities.Stmt := by
  intro η Ω _ P _ l ξ hξ hl hlt d hd v hv μ hμ
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_one.2 hd.2).trans hl
  constructor
  · intro Θ hΘ hadd hI
    let E (t : ℝ) (ht : 0 ≤ t) := Classical.choice
      (endpoint_entries h hd.1 hv.le hdl hlt hξ hμ ht (hI t ht))
    let U (t : ℝ) : OrderedMatrixSpace μ → OrderedMatrixSpace μ :=
      if ht : 0 ≤ t then (E t ht).action else id
    have hU (t : ℝ) (ht : 0 ≤ t) : U t = (E t ht).action := dite_eq_left ht
    refine ⟨U, ?_, ?_, ?_⟩
    · intro t ht
      rw [hU t ht]
      exact Entries.isOrdered (η := η) (d := d) (v := v) (ξ := ξ) (Θ := Θ) (t := t)
        (E t ht) (hI t ht)
    · intro s t hs ht
      have hst := add_nonneg hs ht
      rw [hU _ hst, hU s hs, hU t ht]
      exact ordered_semigroup hd.1 hv.le hdl hlt hξ hμ hΘ hadd hs ht
        (hI s hs) (hI t ht) (E s hs) (E t ht) (E (s+t) hst)
    · intro g t ht
      rw [hU t ht]
      exact ordered_conjugate h hd.1 hv.le hdl hlt hξ hμ ht (hI t ht) (E t ht) g
  · intro a ha _ t ht
    have ha₀ : 0 < a := zero_lt_one.trans_le ha
    have hL : ENNReal.ofReal (l.toReal / a) = l / ENNReal.ofReal a := by
      rw [ENNReal.ofReal_div_of_pos ha₀, ENNReal.ofReal_toReal hlt.ne]
    dsimp only
    rw [hL]
    intro Ω' _ P' _ ξ' hξ' μ' hμ'
    have hr : 0 ≤ a ^ 2 * t := mul_nonneg (sq_nonneg _) ht
    obtain ⟨g, e, e', hg, hI, hI', he⟩ :=
      ordered_scale_coboundary h hd.1 hv.le hdl hlt ha₀ hξ hμ hr
    obtain ⟨T, hT, hs⟩ := ordered_scaled_action hd.1 hv.le hdl hlt ha₀ hξ hξ' hμ hμ' ht e'
    refine ⟨g, e.action, hg, Entries.isOrdered (ξ := ξ) (Θ := fun H => smoothedHeight 1 H 0)
      e hI, ?_, T, hT, ?_⟩
    · exact he ▸ Entries.isOrdered (ξ := ξ)
        (Θ := fun H => smoothedHeight 1 (rescaleHeight a H) 0) e' hI'
    · simpa only [he, Function.comp_assoc] using hs

end KPZ
