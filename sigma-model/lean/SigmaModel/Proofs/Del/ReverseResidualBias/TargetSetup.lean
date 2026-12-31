module

public import SigmaModel.Proofs.Del.ReverseResidualBias.TargetMean
public import SigmaModel.Proofs.Cal.CancelRecursion.Geometry
public import SigmaModel.Proofs.Del.PairedReverse.Tools

/-!
# Locality inputs for the transported density

P2:L3827–3835. Agreement off the change set controls the log-partition
increment, and agreement on a ball controls its first derivatives.
-/

public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Pred SigmaModel.Del

namespace SigmaModel.DelReverseResidualBias

variable {g : Grid} [LinearOrder g.TestLabel]

omit [LinearOrder g.TestLabel] in
theorem weaken_history_control (D : ConditionalData g 2)
    {C c rate ρ : ℝ} (hρ : ρ ≤ rate) (h : D.HistoryControl C c rate) :
    D.HistoryControl (max C 0) c ρ := by
  obtain ⟨hm,hs,hpos,hrot,hj⟩ := h
  refine ⟨hm,hs,hpos,hrot,?_⟩
  have hb (l : ℕ) :
      C * Real.exp (-c * D.b - rate * l) ≤ max C 0 * Real.exp (-c * D.b - ρ * l) := by
    apply (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_nonneg _)).trans
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg _)) _)) (le_max_right _ _)
  intro r hr m I v hI hv
  obtain ⟨ha,hl⟩ := hj r hr m I v hI hv
  exact ⟨ha.trans (hb _), fun r' hr' i l h => (hl r' hr' i l h).trans (hb _)⟩

theorem agreement_of_transport (D : ConditionalData g 2)
    (p : StepData g.X g.Y g.Y g.TestLabel 3)
    {Sstar : Config g.Y 3 → Config g.X 3} {V V' : Config g.Y 3} {P₀ F A : Finset g.Y}
    {eps v a₀ : ℝ} {χ : PassProfile (1/2) 1} {T : Config g.X 3 ≃ Config g.X 3}
    (htr : DelRestrictedTransport D p Sstar V V' P₀ F eps v χ T a₀)
    (hblock : p.block = g.index) (ho : p.obsBlock = id) (hA : A ⊆ P₀) (hV : agreesOff A V V') :
    ∀ q, p.Agree (Finset.univ \ P₀) (T.symm q,V) (q,V') := by
  obtain ⟨O, hO, hOid⟩ := inverse_is_sitewise D p htr
  intro q z hz
  have hz' := (Finset.mem_sdiff.mp hz).2
  cases z with
  | inl x =>
    change p.block x ∉ P₀ at hz'
    rw [hblock] at hz'
    change T.symm q x = q x
    rw [hO, hOid x hz']
    rfl
  | inr y =>
    change p.obsBlock y ∉ P₀ at hz'
    rw [ho] at hz'
    exact hV y (fun h => hz' (hA h))

theorem log_increment_radius (p : StepData g.X g.Y g.Y g.TestLabel 3)
    {B c : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c) (hb : 0 ≤ p.b)
    (h : ∀ r ∈ p.chart, ∀ r' ∈ p.chart, ∀ P₀ : Finset g.Y,
      p.Agree (Finset.univ \ P₀) r r' →
      |Real.log (p.Z ∅ r') - Real.log (p.Z ∅ r)| ≤ B * P₀.card * Real.exp (-c * p.b))
    {r r' : State g.X g.Y 3} (hr : r ∈ p.chart) (hr' : r' ∈ p.chart)
    {P₀ : Finset g.Y} {o : g.Y} {radius : ℕ} (hP : P₀ ⊆ ball o radius)
    (hAg : p.Agree (Finset.univ \ P₀) r r') :
    |Real.log (p.Z ∅ r') - Real.log (p.Z ∅ r)| ≤ B * ((2*(radius : ℝ)+1)^2) := by
  refine (h r hr r' hr' P₀ hAg).trans ?_
  have hc' : (P₀.card : ℝ) ≤ (2*(radius : ℝ)+1)^2 := by
    exact_mod_cast (Finset.card_le_card hP).trans (DelPairedReverse.card_ball o radius)
  have he : Real.exp (-c * p.b) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) hb)
  exact (mul_le_of_le_one_right (mul_nonneg hB (Nat.cast_nonneg _)) he).trans
    (mul_le_mul_of_nonneg_left hc' hB)

end SigmaModel.DelReverseResidualBias
