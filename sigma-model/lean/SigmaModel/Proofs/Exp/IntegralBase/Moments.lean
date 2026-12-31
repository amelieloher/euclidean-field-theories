module

public import SigmaModel.Proofs.Exp.IntegralBase.FactorJets

/-! Failure envelopes and real moments for SelectionIntegralBase, L1566–L1578 and L1675. -/

public section

namespace SigmaModel.IntegralBase

open MeasureTheory Set

@[expose] def isFailure {G G' : Type} : StepLabel G G' → Prop
  | .chart _ | .prof _ => True
  | _ => False

open Classical in
@[expose] noncomputable def failures {G G' : Type} (C : Finset (StepLabel G G')) :=
  C.filter isFailure

@[expose] noncomputable def bareEnvelope {G G' : Type} (C₀ : ℝ)
    (w : TermKind → G' → Finset G' → ℝ)
    (N : Finset G → Finset (EdgeOf G) → ℝ) (l : StepLabel G G') : ℝ :=
  match l with
  | .term κ o P p => C₀ * w κ o P ^ (p.val+1)
  | .old P J => N P J
  | _ => 1

theorem bareEnvelope_nonneg {G G' : Type} {C₀ : ℝ} (hC : 0 ≤ C₀)
    {w : TermKind → G' → Finset G' → ℝ} (hw : ∀ κ o P, 0 ≤ w κ o P)
    {N : Finset G → Finset (EdgeOf G) → ℝ} (hN : ∀ P J, 0 ≤ N P J)
    (l : StepLabel G G') : 0 ≤ bareEnvelope C₀ w N l := by
  cases l <;> simp [bareEnvelope,hN,mul_nonneg hC (pow_nonneg (hw ..) _)]

open Classical in
theorem envelope_product {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
    (s : StepState n G G') (C : Finset (StepLabel G G')) (C₀ : ℝ)
    (w : TermKind → G' → Finset G' → ℝ) (N : Finset G → Finset (EdgeOf G) → ℝ) :
    (∏ l ∈ C, factorEnvelope X s C₀ w N l) =
      if ∀ l ∈ failures C, X.Fails s l then ∏ l ∈ C, bareEnvelope C₀ w N l else 0 := by
  classical
  split
  · rename_i h
    apply Finset.prod_congr rfl
    intro l hl
    cases l <;> simp [factorEnvelope,bareEnvelope]
    all_goals exact h _ (Finset.mem_filter.mpr ⟨hl,trivial⟩)
  · rename_i h
    push Not at h
    obtain ⟨l,hl,hfail⟩ := h
    obtain ⟨hl',hkind⟩ := Finset.mem_filter.mp hl
    apply Finset.prod_eq_zero hl'
    cases l <;> simp_all [isFailure,factorEnvelope]

theorem event_moment {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Set Ω) (hS : MeasurableSet S) (Y : Ω → ℝ) (hY : Measurable Y)
    (hy : ∀ z, 0 ≤ Y z) (e : ℕ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (h : ∫⁻ z in S, ENNReal.ofReal ((1 + Y z)^e) ∂μ ≤ ENNReal.ofReal B) :
    let F := S.indicator fun z => D * (1+Y z)^e
    Integrable F μ ∧ ∫ z, F z ∂μ ≤ D * B := by
  let G := S.indicator fun z => (1+Y z)^e
  have hm : Measurable G := (measurable_const.add hY |>.pow_const e).indicator hS
  have hn (z : Ω) : 0 ≤ G z := by
    classical
    by_cases hz : z ∈ S <;> simp [G,hz,pow_nonneg (add_nonneg zero_le_one (hy z))]
  have hlin : ∫⁻ z, ENNReal.ofReal (G z) ∂μ ≤ ENNReal.ofReal B := by
    rw [show (fun z => ENNReal.ofReal (G z)) =
      S.indicator (fun z => ENNReal.ofReal ((1+Y z)^e)) from by
        classical
        funext z
        by_cases hz : z ∈ S <;> simp [G,hz], lintegral_indicator hS]
    exact h
  have hi : Integrable G μ := ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hn)).mpr
      (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
  have hG : ∫ z, G z ∂μ ≤ B := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hn)
      hm.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin).trans_eq
      (ENNReal.toReal_ofReal hB)
  have he : S.indicator (fun z => D * (1+Y z)^e) = fun z => D * G z := by
    classical
    funext z
    by_cases hz : z ∈ S <;> simp [G,hz]
  dsimp only
  rw [he]
  exact ⟨hi.const_mul D, by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hG hD⟩

end SigmaModel.IntegralBase

