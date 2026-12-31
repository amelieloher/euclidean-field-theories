module

public import SigmaModel.Statements.Del.ReverseBias
import SigmaModel.Proofs.Del.ReverseHistoryBias.Bias
import SigmaModel.Proofs.Del.ReverseHistoryBias.Density
import SigmaModel.Proofs.Del.ReverseHistoryBias.Fibre
import SigmaModel.Proofs.Del.ReverseHistoryBias.Good
import SigmaModel.Proofs.Hist.Normalisation.Proof

/-!
# `DelReverseHistoryBias`: the history part of the bias (u.del.historyBias, P2:L3810–3830)
For each of the two restricted densities the deletion differences are bounded: by the size of the
density for histories near `o`, and, far from `o`, by zero (at `V`) or by the decay of the energy
increment e.clk.inc (at `V'`). The weighted deletion covariance and the history moments give the
bound by the removal term of `DelReverseCost`.
-/

public section

namespace SigmaModel

open MeasureTheory ProbabilityTheory Compact Hist Stiff Grad Del

namespace DelReverseHistoryBias

variable {g : Grid} [LinearOrder g.TestLabel] {D : ConditionalData g 2}
  {p : StepData g.X g.Y g.Y g.TestLabel 3}

private theorem removal_nonneg (u : ℝ) (o : g.Y) (f : Config g.X 3 → ℂ) (V : Config g.Y 3) :
    0 ≤ residualRemoval D p u (some o) f V := by
  refine integral_nonneg fun q => integral_nonneg fun γ => Finset.sum_nonneg fun j _ => ?_
  cases γ j with
  | inl _ => exact le_rfl
  | inr w => exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

/-- The two terms of the cost are nonnegative, so the removal term is bounded by it. -/
private theorem removal_le_cost (u c : ℝ) (o : g.Y) (f : Config g.X 3 → ℂ)
    (V : Config g.Y 3) :
    Real.exp (-c * D.b) * residualRemoval D p u (some o) f V ≤ DelReverseCost D p u c f o V := by
  unfold DelReverseCost
  refine le_add_of_nonneg_left (integral_nonneg fun q => integral_nonneg fun γ => ?_)
  refine Finset.sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le ?_
  unfold complexSiteSq siteDerivativeSq
  positivity

/-- The powers of the strength are absorbed in `exp (eps b)`. -/
private theorem absorb {b eps A M Δ E F : ℝ} {k : ℕ} (hb : 1 ≤ b) (heps : 0 < eps)
    (hA : 0 ≤ A) (hM : M = 2 * Real.exp (b * eps / 16))
    (hΔ : E * M ^ 2 + Δ ^ 2 * F ≤ M ^ 2 * (A * (1 + b ^ k))) :
    E * M ^ 2 + Δ ^ 2 * F ≤
      4 * A * (1 + (k.factorial : ℝ) / (eps / 2) ^ k) * Real.exp (eps * b) := by
  have heps2 : 0 < eps / 2 := by linarith
  have hb0 : 0 ≤ b := by linarith
  set Q : ℝ := (k.factorial : ℝ) / (eps / 2) ^ k with hQdef
  have hQ : 0 ≤ Q := by positivity
  have h1 : b ^ k ≤ Q * Real.exp (eps / 2 * b) := by
    have h := Real.pow_div_factorial_le_exp (eps / 2 * b) (mul_nonneg heps2.le hb0) k
    rw [div_le_iff₀ (by positivity), mul_pow] at h
    rw [hQdef, div_mul_eq_mul_div, le_div_iff₀ (pow_pos heps2 _)]
    linarith
  have h2 : 1 + b ^ k ≤ (1 + Q) * Real.exp (eps / 2 * b) := by
    have h3 : 1 ≤ Real.exp (eps / 2 * b) := Real.one_le_exp (mul_nonneg heps2.le hb0)
    linarith
  have hM2 : M ^ 2 = 4 * Real.exp (b * eps / 8) := by
    rw [hM, mul_pow, sq (Real.exp _), ← Real.exp_add]
    ring_nf
  refine hΔ.trans ?_
  have h4 : Real.exp (b * eps / 8) * Real.exp (eps / 2 * b) ≤ Real.exp (eps * b) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_nonneg hb0 heps.le
    linarith
  calc M ^ 2 * (A * (1 + b ^ k))
      ≤ (4 * Real.exp (b * eps / 8)) * (A * ((1 + Q) * Real.exp (eps / 2 * b))) := by
        rw [hM2]
        gcongr
    _ = 4 * A * (1 + Q) * (Real.exp (b * eps / 8) * Real.exp (eps / 2 * b)) := by ring
    _ ≤ 4 * A * (1 + Q) * Real.exp (eps * b) := by
        gcongr

/-- From the integrated bias bound with the constants of the two densities to the claim. -/
private theorem finish_bound {b eps cm cDel α np Cm Bm M X u : ℝ} {N m Pm : ℕ} {o : g.Y}
    {f : Config g.X 3 → ℂ} {V : Config g.Y 3} (h2 : D.b = b) (hb : 1 ≤ b) (heps : 0 < eps)
    (hcm : cDel ≤ cm) (hBm : 0 < Bm) (hM : M = 2 * Real.exp (b * eps / 16))
    (hX : X ≤ (Real.exp ((1 + α) * N) * M ^ 2 +
        (M * b * (Cm * b ^ Pm * np)) ^ 2 * Real.exp (2 * α * m)) * Bm *
      Real.exp (-cm * b) * residualRemoval D p u (some o) f V) :
    X ≤ 4 * (Real.exp ((1 + α) * N) + (Cm * np) ^ 2 * Real.exp (2 * α * m)) *
        (1 + ((2 * Pm + 2).factorial : ℝ) / (eps / 2) ^ (2 * Pm + 2)) * Bm *
      Real.exp (eps * D.b) * DelReverseCost D p u cDel f o V := by
  have hb0 : 0 ≤ b := by linarith
  set A : ℝ := Real.exp ((1 + α) * N) + (Cm * np) ^ 2 * Real.exp (2 * α * m) with hA
  set k : ℕ := 2 * Pm + 2 with hk
  have hA0 : 0 ≤ A := by positivity
  have hrem := removal_nonneg (D := D) (p := p) u o f V
  have hcost := removal_le_cost (D := D) (p := p) u cDel o f V
  have hconst : Real.exp ((1 + α) * N) * M ^ 2 +
      (M * b * (Cm * b ^ Pm * np)) ^ 2 * Real.exp (2 * α * m) ≤
      4 * A * (1 + (k.factorial : ℝ) / (eps / 2) ^ k) * Real.exp (eps * b) := by
    refine absorb hb heps hA0 hM ?_
    have e : (M * b * (Cm * b ^ Pm * np)) ^ 2 = M ^ 2 * ((Cm * np) ^ 2 * b ^ k) := by
      rw [hk]
      ring
    have hbk : 0 ≤ b ^ k := by positivity
    have h1 : Real.exp ((1 + α) * N) + (Cm * np) ^ 2 * Real.exp (2 * α * m) * b ^ k ≤
        A * (1 + b ^ k) := by
      rw [hA]
      have h2 := mul_nonneg (Real.exp_pos ((1 + α) * N)).le hbk
      have h3 : 0 ≤ (Cm * np) ^ 2 * Real.exp (2 * α * m) := by positivity
      linarith
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h1 (sq_nonneg M))
    rw [e]
    ring
  have hexp : Real.exp (-cm * b) ≤ Real.exp (-cDel * D.b) := by
    rw [h2]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hcm hb0
    linarith
  refine hX.trans ?_
  calc _ ≤ (4 * A * (1 + (k.factorial : ℝ) / (eps / 2) ^ k) * Real.exp (eps * b)) * Bm *
        Real.exp (-cDel * D.b) * residualRemoval D p u (some o) f V := by
        gcongr
    _ = 4 * A * (1 + (k.factorial : ℝ) / (eps / 2) ^ k) * Bm * Real.exp (eps * D.b) *
        (Real.exp (-cDel * D.b) * residualRemoval D p u (some o) f V) := by
        rw [h2]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcost (by positivity)

end DelReverseHistoryBias

open DelReverseHistoryBias

/-- u.del.historyBias, P2:L3810–3830. -/
theorem DelReverseHistoryBias.proof : DelReverseHistoryBias.Stmt := by
  intro L hL tests ht c B a csp M' power Cc ac Ch ch vh Cmove cDrop cPath αHist Ctail ctail
    atail M Ader j s₀ Pmove hc hB ha hcsp hac hch hvh hCm hcD hcP hα hCt hct hat
  obtain ⟨Bm, cm, b₀, hBm, hcm, hb₀, hbias⟩ :=
    integral_bias_le αHist hα Cmove Pmove cDrop cPath s₀ hCm hcD hcP
  refine ⟨min 1 (αHist/16), cm, lt_min one_pos (by positivity), hcm, ?_⟩
  intro u cDel hu huu hcd hcdc χ eps v heps heps1 hv radius
  obtain ⟨hu1, huα⟩ := le_min_iff.mp huu
  obtain ⟨np, hnp⟩ : ∃ x : ℝ, x = (((2 * radius + 1) ^ 2 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hnp0 : 0 ≤ np := hnp ▸ Nat.cast_nonneg _
  have heps2 : 0 < eps / 2 := by linarith
  refine ⟨4 * (Real.exp ((1 + αHist) * ((2 * radius + s₀ + 1 : ℕ) : ℝ)) +
      (Cmove * np) ^ 2 * Real.exp (2 * αHist * ((2 * radius + 1 : ℕ) : ℝ))) *
      (1 + ((2 * Pmove + 2).factorial : ℝ) / (eps / 2) ^ (2 * Pmove + 2)) * Bm, b₀,
    by positivity, hb₀, ?_⟩
  intro g hg _ D p θ alloc h1 h2 hH h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 Sstar h14 h15
    o Aset P₀ F h16 h17 h18 h19 h20 V V' h21 h22 h23 T a₀ h24 ψ₀ ψ₁ Z₀ Z₁ h25 h26 f h27 h28 h29
  have hLeg : g.Legal := h5.1
  have hR : 3 ≤ g.coarse := hLeg.1
  have hσ : 0 < tests.σ := ht.2.2.2.2.2.2.2.2.2.2.1
  have hb1 : 1 ≤ p.b := h2 ▸ hb₀.trans hH
  have hpb : b₀ ≤ p.b := h2 ▸ hH
  have hb0 : 0 ≤ p.b := by linarith
  have hDb : 0 ≤ D.b := h2 ▸ hb0
  -- the history kernel
  obtain ⟨hfin, -, hw, -, -, hnormal⟩ := HistoryNormalisation.proof 3 le_rfl Cmove Pmove cDrop
    cPath hCm hcD hcP g.coarse hR g.X g.Y g.TestLabel p h7 h8 ∅ MeasurableSet.empty
  have := hfin
  obtain ⟨K, hKs, hK⟩ := exists_historyKernel p ∅ hw
  have := hKs
  have hsub : p.output ⊆ p.chart := h7.domains.2.2.2.2.2
  have facts : ∀ U : Config g.Y 3, Ecut tests.rate U < 8*tests.T →
      IsProbabilityMeasure (compactResidual D U) ∧
      (∀ᵐ q ∂compactResidual D U, (q, U) ∈ p.output) ∧
      DelJointDraw D p U = compactResidual D U ⊗ₘ
        K.comap (fun q => (q,U)) (measurable_id.prodMk measurable_const) ∧
      IsProbabilityMeasure (DelJointDraw D p U) ∧
      ∀ᵐ z ∂DelJointDraw D p U, (z.1, U) ∈ p.output ∧ p.active ∅ (z.1, U) z.2 := by
    intro U hU
    have hμ : IsProbabilityMeasure (compactResidual D U) :=
      (h15.2.2 U (by rw [h1]; exact hU)).1
    have hout := residual_output (D := D) (p := p) h10 h1 hσ hU
    have hJ := jointDraw_eq_compProd (D := D) U K hK
    have hact : ∀ᵐ q ∂compactResidual D U, ∀ᵐ γ ∂p.π ∅ (q, U), p.active ∅ (q, U) γ := by
      filter_upwards [hout] with q hq
      exact (hnormal _ (hsub hq)).2.2.2
    refine ⟨hμ, hout, hJ, ⟨?_⟩, jointDraw_support U K hK h7.domains.2.2.1 hw hout hact⟩
    rw [hJ, Measure.compProd_apply MeasurableSet.univ]
    have : ∀ᵐ q ∂compactResidual D U,
        (K.comap (fun q => (q,U)) (measurable_id.prodMk measurable_const)) q
          (Prod.mk q ⁻¹' Set.univ) = 1 := by
      filter_upwards [hout] with q hq
      have := (hnormal _ (hsub hq)).2.2.1
      rw [Kernel.comap_apply, hK, Set.preimage_univ, measure_univ]
    rw [lintegral_congr_ae this, lintegral_one, measure_univ]
  obtain ⟨hμ, hout, -, hP, hsupp⟩ := facts V h21
  obtain ⟨hμ', hout', hJ', hP', hsupp'⟩ := facts V' h22
  have htarget := target_facts hDb h24 hsupp h25 h26
  have hP₀ : (P₀.card : ℝ) ≤ np := by
    have h := Finset.card_le_card (h18.trans h19)
    have h' : (ball o radius).card ≤ (2 * radius + 1) ^ 2 := by
      unfold ball square
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_range, sq]
    rw [hnp]
    exact_mod_cast h.trans h'
  -- the two densities
  obtain ⟨M₁, hM₁⟩ : ∃ x : ℝ, x = 2 * Real.exp (p.b * eps / 16) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M₁ := by rw [hM₁]; positivity
  have h2M : 2 ≤ M₁ := by
    have : 1 ≤ Real.exp (p.b * eps / 16) := Real.one_le_exp (by
      have := mul_nonneg hb0 heps.le
      linarith)
    linarith
  have hΔ0 : 0 ≤ M₁ * p.b * (Cmove * p.b ^ Pmove * np) := by
    have : 0 ≤ Cmove := by linarith
    positivity
  obtain ⟨-, hTs, hψm, hincm, -⟩ := id h24
  refine ⟨finish_bound (D := D) (p := p) (α := αHist) (np := np) (Cm := Cmove) (Bm := Bm)
      (M := M₁) (N := 2 * radius + s₀ + 1) (m := 2 * radius + 1) (Pm := Pmove) h2 hb1 heps hcdc
      hBm hM₁ ?_,
    finish_bound (D := D) (p := p) (α := αHist) (np := np) (Cm := Cmove) (Bm := Bm)
      (M := M₁) (N := 2 * radius + s₀ + 1) (m := 2 * radius + 1) (Pm := Pmove) h2 hb1 heps hcdc
      hBm hM₁ ?_⟩
  · exact hbias g hR D p hpb h7 h8 h9 V f h27 h28 (DelSourceDensity D p V F (Sstar V) χ v)
      (hψm.div_const _) o u hu.le hu1 huα M₁ _ _ _ hM0
      (source_good h19 hout hsub h25 h2M hΔ0)
  · have hum : Measurable fun z : Config g.X 3 × p.Collection => (T.symm z.1, z.2) :=
      (hTs.comp measurable_fst).prodMk measurable_snd
    have hρm : Measurable (DelTargetDensity D p V V' F (Sstar V) χ v T a₀) :=
      ((hψm.comp hum).mul (((hincm.comp hum).const_mul D.b).const_add a₀).exp).div_const _
    refine hbias g hR D p hpb h7 h8 h9 V' f h27 h28 _ hρm o u hu.le hu1 huα M₁ _ _ _ hM0 ?_
    exact target_good hLeg h1 h10 hCm hcD hcP h7 h8 h9 h2 h24 h18 h19 h25
      (K.comap (fun q => (q,V')) (measurable_id.prodMk measurable_const))
      (fun q => by rw [Kernel.comap_apply, hK]) hJ' hout' hsub hsupp' htarget hP₀ hM₁

end SigmaModel
