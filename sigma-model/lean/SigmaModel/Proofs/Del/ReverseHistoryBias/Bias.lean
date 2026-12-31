module

public import SigmaModel.Statements.Del.ReverseBias
import SigmaModel.Proofs.Del.ReverseHistoryBias.Energy
import SigmaModel.Proofs.Del.ReverseHistoryBias.Fibre
import SigmaModel.Proofs.Hist.Normalisation.Proof

/-!
# The integrated history bias of a bounded density (for `DelReverseHistoryBias`),
P2:L3810–3823. A nonnegative bounded density whose deletion differences decay for histories far
from `o` has a history bias which, integrated against the residual law, is bounded by the
residual removal form.
-/

public section

namespace SigmaModel.DelReverseHistoryBias

open MeasureTheory ProbabilityTheory Compact Hist Stiff Grad Del

theorem integral_bias_le : ∀ α : ℝ, 0 < α →
    ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ) (sStar : ℕ), 1 ≤ C → 0 < c₀ → 0 < cPath →
    ∃ B c b₀ : ℝ, 0 < B ∧ 0 < c ∧ 1 ≤ b₀ ∧
    ∀ (g : Grid) [LinearOrder g.TestLabel], 3 ≤ g.coarse →
    ∀ (D : ConditionalData g 2) (p : StepData g.X g.Y g.Y g.TestLabel 3), b₀ ≤ p.b →
      RuleProperties p C P c₀ cPath → RuleSmooth p C P → Incoming p C P α sStar →
    ∀ (U : Config g.Y 3) [IsProbabilityMeasure (compactResidual D U)]
      (f : Config g.X 3 → ℂ), Measurable f → boundedTest f →
    ∀ (ρ : Config g.X 3 × p.Collection → ℝ), Measurable ρ →
    ∀ (o : g.Y) (u : ℝ), 0 ≤ u → u ≤ 1 → u ≤ α / 16 →
    ∀ (M Δ : ℝ) (N m : ℕ), 0 ≤ M →
      (∀ᵐ q ∂compactResidual D U, (q, U) ∈ p.chart ∧
        (∀ᵐ γ ∂p.π ∅ (q, U), 0 ≤ ρ (q, γ) ∧ ρ (q, γ) ≤ M) ∧
        ∀ᵐ γ ∂p.π ∅ (q, U), ∀ j w, γ j = Sum.inr w → N < setDistance {o} w.sites →
          |ρ (q, γ) - ρ (q, Collection.erase γ j)| ≤
            Δ * Real.exp (-α * ((setDistance {o} w.sites : ℝ) - m))) →
      ‖∫ q, DelHistoryBias (g := g) p f ρ U q ∂compactResidual D U‖ ^ 2 ≤
        (Real.exp ((1 + α) * N) * M ^ 2 + Δ ^ 2 * Real.exp (2 * α * m)) * B *
          Real.exp (-c * p.b) * residualRemoval D p u (some o) f U := by
  intro α hα C P c₀ cPath sStar hC hc₀ hcP
  obtain ⟨B, c, b₀, hB, hc, hb₀, hcov⟩ :=
    histCov_le_of_decay 3 le_rfl α hα C P c₀ cPath sStar hC hc₀ hcP
  refine ⟨B, c, b₀, hB, hc, hb₀, ?_⟩
  intro g _ hR D p hb hRules hSmooth hInc U _ f hfm hfb ρ hρ o u hu hu1 huα M Δ N m hM hgood
  obtain ⟨hfin, -, hw, hundo, -, hnormal⟩ := HistoryNormalisation.proof 3 le_rfl C P c₀ cPath
    hC hc₀ hcP g.coarse hR g.X g.Y g.TestLabel p hRules hSmooth ∅ MeasurableSet.empty
  have := hfin
  obtain ⟨K, hKs, hK⟩ := exists_historyKernel p ∅ hw
  have := hKs
  obtain ⟨Mf, hMf0, hMf⟩ := hfb
  obtain ⟨F, hFdef⟩ : ∃ F : Config g.X 3 × p.Collection → ℂ,
      F = fun z => f (Collection.undo z.2 (z.1, U)).1 := ⟨_, rfl⟩
  have hFm : Measurable F := by
    have hm : Measurable (fun z : State g.X g.Y 3 × p.Collection =>
        (Collection.undo z.2 z.1).1) := hundo
    rw [hFdef]
    exact hfm.comp (hm.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
  have hFb : ∀ z, ‖F z‖ ≤ Mf := fun z => by
    rw [hFdef]
    exact hMf _
  set t : p.Word → ℝ := spatialWeight p o u with ht
  have htpos : ∀ w, 0 < t w := fun w => Real.exp_pos _
  have ht1 : ∀ w, t w ≤ 1 := by
    intro w
    refine Real.exp_le_one_iff.2 ?_
    have : (0 : ℝ) ≤ ((w.sites.sup (siteDist o) : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hE0 : ∀ q, 0 ≤ p.form ∅ (q, U) t (fun γ => F (q, γ)) := by
    intro q
    refine integral_nonneg fun γ => Finset.sum_nonneg fun j _ => ?_
    cases γ j with
    | inl _ => exact le_rfl
    | inr w => exact mul_nonneg (htpos w).le (sq_nonneg _)
  have hEi : Integrable (fun q => p.form ∅ (q, U) t (fun γ => F (q, γ)))
      (compactResidual D U) := by
    refine integrable_form (compactResidual D U) p
      (K.comap (fun q => (q, U)) (measurable_id.prodMk measurable_const)) (fun q => (q, U))
      (fun q => ?_) ?_ (measurable_spatialWeight o u) (fun w => (htpos w).le) ht1 hFm hFb
    · rw [Kernel.comap_apply, hK]
    · filter_upwards [hgood] with q hq
      exact (hnormal _ hq.1).2.2.1
  have hrem : residualRemoval D p u (some o) f U =
      ∫ q, p.form ∅ (q, U) t (fun γ => F (q, γ)) ∂compactResidual D U := by
    rw [hFdef]
    rfl
  rw [hrem]
  set Kc : ℝ := Real.exp ((1 + α) * N) * M ^ 2 + Δ ^ 2 * Real.exp (2 * α * m) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  refine sq_norm_integral_le (A := Kc * B * Real.exp (-c * p.b)) (by positivity) hE0 hEi ?_
  filter_upwards [hgood] with q ⟨hq, hbounds, hfar⟩
  have := (hnormal _ hq).2.2.1
  -- the clipped density
  obtain ⟨H, hHdef⟩ : ∃ H : p.Collection → ℂ,
      H = fun γ => ((max 0 (min (ρ (q, γ)) M) : ℝ) : ℂ) := ⟨_, rfl⟩
  have hρq : Measurable fun γ => ρ (q, γ) := hρ.comp measurable_prodMk_left
  have hHm : Measurable H := by
    rw [hHdef]
    exact Complex.continuous_ofReal.measurable.comp
      (measurable_const.max (hρq.min measurable_const))
  have hHb : ∀ γ, ‖H γ‖ ≤ M := by
    intro γ
    rw [hHdef, Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le hM (min_le_right _ _)
  have hclip : ∀ γ, 0 ≤ ρ (q, γ) → ρ (q, γ) ≤ M → H γ = ρ (q, γ) := by
    intro γ h0 h1
    simp only [hHdef]
    rw [min_eq_left h1, max_eq_right h0]
  have hFq : Measurable fun γ => F (q, γ) := hFm.comp measurable_prodMk_left
  have hbias : DelHistoryBias (g := g) p f ρ U q =
      histCov (p.π ∅ (q, U)) H (fun γ => F (q, γ)) := by
    have h := bias_eq_histCov (p.π ∅ (q, U)) (ρ := fun γ => ρ (q, γ)) (H := H)
      (F := fun γ => F (q, γ)) (M := M) (MF := Mf) hHm hFq hHb (fun γ => hFb _)
      (fun γ => by rw [hHdef]; exact Complex.conj_ofReal _)
      (by
        filter_upwards [hbounds] with γ h
        exact (hclip γ h.1 h.2).symm)
    rw [← h, hFdef]
    rfl
  rw [hbias]
  refine hcov g.coarse hR g.X g.Y g.TestLabel p hb hRules hSmooth hInc (q, U) hq H _ hHm hFq
    ⟨M, hM, hHb⟩ ⟨Mf, hMf0, fun _ => hFb _⟩ o u hu huα Kc hKc0 ?_
  have herase := ae_erase (le_refl 3) hC hc₀ hcP hR hRules hSmooth hq hbounds
  filter_upwards [hbounds, herase, hfar] with γ h1 h2 h3 j w hj
  have h2' := h2 j w hj
  have hinv : (spatialWeight p o u w)⁻¹ =
      Real.exp (u * ((w.sites.sup (siteDist o) : ℕ) : ℝ)) := by
    unfold spatialWeight
    rw [← Real.exp_neg, neg_mul, neg_neg]
  rw [← ht] at hinv
  rw [hinv, hclip γ h1.1 h1.2, hclip _ h2'.1 h2'.2, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  exact decay_of_near_far hu hu1 (huα.trans (by linarith)) h1.1 h1.2 h2'.1 h2'.2 (h3 j w hj)

end SigmaModel.DelReverseHistoryBias
