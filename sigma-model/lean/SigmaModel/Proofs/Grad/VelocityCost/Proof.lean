module

public import SigmaModel.Proofs.Grad.VelocityCost.Estimates
public import SigmaModel.Proofs.Grad.VelocityCost.Integrable
public import SigmaModel.Proofs.Euclid.Gibbs.Normalize

/-!
# `GradVelocityCost.proof_of`: the cost of the lifted velocity
Target: `GradVelocityCost.Stmt` (p.grad.velocity, P2:L3314–3318 and L3457–3464), from
`GradVelocityMassPair` (Steps 2–3), `GradVelocityPositiveForms` (Steps 4–5) and
`GradPathEstimates` (Step 1). The side `L` is taken with `8 C_* ≤ L²`, then `K_vel`, then `τ`
and the strength absorb the remaining errors. The pair term multiplying `1 - λ` is bounded by
the coarse edge averages and then by their third powers, plus `b^(-3)`.
-/

public section

open MeasureTheory SigmaModel.Grad SigmaModel.Compact SigmaModel.Stiff

namespace SigmaModel

namespace GradVelocityCost

/-- The square integrability of a response, the integrability of the two parts of the metric,
and the splitting of the integral of the metric. -/
private theorem integral_metric {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (E : Frame d g.X) (w : g.Y → Amb (d+1))
    (u : EuclidCoords g.X d → EuclidCoords g.X d) (hum : Measurable u)
    (hresp : IsResponse D V E w u) {M : ℕ → ℝ} {M' p a B γ csp : ℝ}
    (hreg : GradRegularInput D M M' p a B γ csp V E)
    (hb : 0 < D.b) (hτ : 0 < D.tests.τ) (hτ1 : D.tests.τ ≤ 1)
    (W : Matrix g.X g.X ℝ) (Kvel : ℝ) :
    let μ := euclidLaw D.b (D.W V E)
    let v := Grad.liftVelocity D V E w u
    Integrable (fun z => normalizedExtension (fun q => Grad.metric Kvel W q (v z))
      (D.q V E z)) μ ∧
    ∫ z, normalizedExtension (fun q => Grad.metric Kvel W q (v z)) (D.q V E z) ∂μ =
      (∫ z, (∑ x, rowMass W x * ‖v z x‖ ^ 2) +
        normalizedExtension (fun q => pairForm W q (v z)) (D.q V E z) ∂μ) +
      ∫ z, normalizedExtension (fun q => Kvel * edgeForm q (v z) + chordForm q (v z))
        (D.q V E z) ∂μ := by
  intro μ v
  obtain ⟨_, _, _, _, _, _, _, _, hchart, _, hframe, _, hpot, _⟩ := hreg
  have hprob : IsProbabilityMeasure μ :=
    EuclidGibbs.law_probability (EuclidGibbs.density_integrable hb hpot)
  have hu (c : EuclidCoord g.X d) : MemLp (fun z => u z c) 2 μ := by
    obtain ⟨dr, h⟩ := hresp
    exact h.1.1 (fun _ => c)
  obtain ⟨hI₁, hI₂⟩ := integrable_parts D V E w u μ hum hu hτ hτ1 hframe
    (fun z => (hchart z).1) W Kvel
  have hsplit : (fun z => normalizedExtension (fun q => Grad.metric Kvel W q (v z))
        (D.q V E z)) =
      fun z => ((∑ x, rowMass W x * ‖v z x‖ ^ 2) +
          normalizedExtension (fun q => pairForm W q (v z)) (D.q V E z)) +
        normalizedExtension (fun q => Kvel * edgeForm q (v z) + chordForm q (v z))
          (D.q V E z) := by
    funext z
    let Q : Config g.X (d+1) :=
      fun x => ⟨D.q V E z x, mem_sphere_zero_iff_norm.mpr ((hchart z).1 x)⟩
    have hext (F : Config g.X (d+1) → ℝ) : normalizedExtension F (D.q V E z) = F Q :=
      CompactLocalCentres.normalizedExtension_coe F Q
    rw [hext, hext, hext, Grad.metric]
    ring
  rw [hsplit]
  exact ⟨hI₁.add hI₂, integral_add hI₁ hI₂⟩

/-- `b^(-1/2) ≤ 1/2` for `b ≥ 4`. -/
private theorem rpow_neg_half_le {b : ℝ} (hb : 4 ≤ b) : b ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
  rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow, one_div]
  refine inv_anti₀ two_pos (Real.le_sqrt_of_sq_le ?_)
  linarith

end GradVelocityCost

open GradVelocityCost in
/-- p.grad.velocity (P2:L3314–3318), from the mass and pair bound, the positive forms and the
path estimates. -/
theorem GradVelocityCost.proof_of (mp : GradVelocityMassPair.Stmt)
    (pf : GradVelocityPositiveForms.Stmt) (pe : GradPathEstimates.Stmt) :
    GradVelocityCost.Stmt := by
  intro d hd trunc a B γ aW BW ha hB hγ haW hBW
  obtain ⟨Cs, hCs, pf₁⟩ := pf d hd trunc a B γ ha hB hγ
  refine ⟨max 2 ⌈8 * Cs⌉₊, le_max_left _ _, fun L hL M M' p csp Ctrace hcsp hCt => ?_⟩
  have hL2 : 2 ≤ L := (le_max_left _ _).trans hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hℓ0 : (0 : ℝ) < (L : ℝ) ^ 2 := pow_pos (by linarith) 2
  have hCsℓ : Cs ≤ (L : ℝ) ^ 2 / 8 := by
    have h1 : 8 * Cs ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hL)
    have h2 : (L : ℝ) ≤ (L : ℝ) ^ 2 := le_self_pow₀ hL1 two_ne_zero
    linarith
  have hL' : Cs * (L : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (L : ℝ) ^ 2 / 8 :=
    (mul_le_of_le_one_right hCs.le
      (Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num))).trans hCsℓ
  obtain ⟨α, τ₁, C₁, hα, hτ₁, hC₁, mp₁⟩ :=
    mp d L hd hL2 trunc M M' p a B γ csp aW BW ha hB hγ hcsp haW hBW
  obtain ⟨τ₂, C₂, hτ₂, hC₂, pf₂⟩ := pf₁ L hL2 M M' p csp hcsp
  -- path estimates at the rate of the mass bound and at half the weight rate
  have hα' : 0 < aW / 2 := half_pos haW
  have hαa : 2 * (aW / 2) ≤ aW := by linarith
  obtain ⟨CA, hCA, peA⟩ := path_cube pe hα
  obtain ⟨CB, hCB, peB⟩ := path_cube pe hα'
  obtain ⟨SA, hSA, hSAle⟩ := exists_edgeAverage_le hα
  obtain ⟨SB, hSB, hSBle⟩ := exists_edgeAverage_le hα'
  -- the constants of the absorption
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = ((d : ℝ) - 1) * Ctrace := ⟨_, rfl⟩
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hΔ0 : 0 ≤ Δ := hΔ ▸ mul_nonneg hd1 hCt.le
  refine ⟨max 1 (8 * (C₁ * (CA * (L : ℝ) ^ 2)) / (L : ℝ) ^ 2), le_max_left _ _,
    fun Kvel hK => ?_⟩
  have hK1 : 1 ≤ Kvel := (le_max_left _ _).trans hK
  have hK0 : 0 < Kvel := by linarith
  have hAe : C₁ * (CA * (L : ℝ) ^ 2) ≤ (L : ℝ) ^ 2 * Kvel / 8 := by
    have := (div_le_iff₀ hℓ0).mp ((le_max_right _ _).trans hK)
    linarith
  obtain ⟨Ab, hAb⟩ : ∃ Ab : ℝ, Ab =
      (4 * C₁ + (L : ℝ) ^ 2 * Δ * (BW / 2)) * ((L : ℝ) + 1) ^ 2 + C₂ * Kvel := ⟨_, rfl⟩
  have hAb0 : 0 < Ab := by
    rw [hAb]
    positivity
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 * Ab / (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hE0 : 0 < E := by
    rw [hE]
    positivity
  have hEb : Ab ≤ (L : ℝ) ^ 2 * E / 2 := by
    refine le_of_eq ?_
    rw [hE]
    field_simp
  obtain ⟨As, hAs⟩ : ∃ As : ℝ, As = 4 * C₁ * (CA * (L : ℝ) ^ 2) +
      (L : ℝ) ^ 2 * Δ * (BW / 2) * (CB * (L : ℝ) ^ 2) + C₂ * Kvel := ⟨_, rfl⟩
  have hAs0 : 0 < As := by
    rw [hAs]
    positivity
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = (L : ℝ) ^ 2 / (8 * As) := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by
    rw [hσ]
    positivity
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀ : ℝ, τ₀ = min τ₁ (min τ₂ (min 1 (min (α / 16) (min (aW / 32)
    (min (1 / (2 * SA)) (min (1 / (SB * (1 + 2 * BW))) (σ ^ 2))))))) := ⟨_, rfl⟩
  have hτ₀0 : 0 < τ₀ := by
    rw [hτ₀]
    simp only [lt_min_iff]
    exact ⟨hτ₁, hτ₂, one_pos, by positivity, by positivity, by positivity, by positivity,
      by positivity⟩
  refine ⟨τ₀, E, hτ₀0, hE0, fun τ hτ hττ => ?_⟩
  simp only [hτ₀, le_min_iff] at hττ
  obtain ⟨hτ1, hτ2, hτone, hτα, hτaW, hτSA, hτSB, hτσ⟩ := hττ
  obtain ⟨b₁, hb₁, mp₂⟩ := mp₁ τ hτ hτ1
  obtain ⟨b₂, hb₂, pf₃⟩ := pf₂ Kvel τ hK1 hτ hτ2
  refine ⟨max b₁ (max b₂ (max 4 (2 * Δ))), le_max_of_le_left hb₁, ?_⟩
  intro g D hgL hDτ htr hb V hV E' hreg w hw u hum hresp W W' c hc0 hcC htrans hW hW'
  dsimp only
  simp only [max_le_iff] at hb
  obtain ⟨hbb₁, hbb₂, hb4, hbΔ⟩ := hb
  have hb0 : 0 < D.b := by linarith
  have hb1 : 1 ≤ D.b := by linarith
  have hleg : g.Legal := hreg.1
  have hint := integral_metric D V E' w u hum hresp hreg hb0 (hDτ ▸ hτ) (hDτ ▸ hτone) W Kvel
  dsimp only at hint
  refine ⟨hint.1, ?_⟩
  rw [hint.2]
  have hmp := mp₂ g D hgL hDτ htr hbb₁ V hV E' hreg w hw u hum hresp W W' c htrans hW
  have hpf := pf₃ g D hgL hDτ htr hbb₂ V hV E' hreg w hw u hum hresp
  dsimp only at hmp hpf
  -- the two applications of the path estimates
  have htA (x : g.X) : D.b ^ (-(1 / 2 : ℝ)) +
      edgeAverage α (Bg.ambientConfig V) (g.index x) ≤ 1 := by
    have h1 : SA * τ ≤ 1 / 2 := by
      refine (mul_le_mul_of_nonneg_left hτSA hSA.le).trans_eq ?_
      field_simp
    have h2 := hSAle _ _ τ hτ.le V hV (g.index x)
    have h3 := rpow_neg_half_le hb4
    linarith
  have hrτ (Y : g.Y) : edgeAverage (aW / 2) (Bg.ambientConfig V) Y ≤ 1 / (1 + 2 * BW) := by
    refine (hSBle _ _ τ hτ.le V hV Y).trans ?_
    refine (mul_le_mul_of_nonneg_left hτSB hSB.le).trans_eq ?_
    field_simp
  have htB (x : g.X) : 0 + edgeAverage (aW / 2) (Bg.ambientConfig V) (g.index x) ≤ 1 := by
    rw [zero_add]
    refine (hrτ _).trans ?_
    rw [div_le_one (by positivity)]
    linarith
  obtain ⟨hBs, hT⟩ := peA g d τ (D.b ^ (-(1 / 2 : ℝ))) hleg hτ hτone (by linarith)
    (Real.rpow_nonneg hb0.le _) V hV w hw htA
  obtain ⟨_, hT'⟩ := peB g d τ 0 hleg hτ hτone (by linarith) le_rfl V hV w hw htB
  rw [hgL] at hBs hT hT'
  -- norms of the velocity
  have hN : ∑ x, ‖w (g.index x)‖ ^ 2 ≤ ((L : ℝ) + 1) ^ 2 * countSq w := by
    have := sum_index_le g hleg (fun Y => ‖w Y‖ ^ 2) (fun _ => sq_nonneg _)
    rwa [hgL] at this
  have hcount : 0 ≤ countSq w := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hedge : 0 ≤ edgeForm V w := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
    split_ifs <;> positivity
  have hchord : 0 ≤ chordForm V w := Finset.sum_nonneg fun x _ =>
    mul_nonneg (Real.rpow_nonneg (edgeVariation_nonneg _ _) _) (sq_nonneg _)
  -- the multiplier
  have hlam : 1 - Grad.lambda (d+1) D.b c = ((d : ℝ) - 1) * c * D.b⁻¹ := by
    unfold Grad.lambda
    push_cast
    ring
  have hgap0 : 0 ≤ 1 - Grad.lambda (d+1) D.b c := by
    rw [hlam]
    exact mul_nonneg (mul_nonneg hd1 hc0) (inv_nonneg.mpr hb0.le)
  have hgap : 1 - Grad.lambda (d+1) D.b c ≤ Δ * D.b⁻¹ := by
    rw [hlam, hΔ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcC hd1)
      (inv_nonneg.mpr hb0.le)
  have hlam2 : 1 / 2 ≤ Grad.lambda (d+1) D.b c := by
    have h1 : Δ * D.b⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hb0]
      linarith
    linarith
  -- the pair term
  have hrow : ∀ Y, 3 / 4 ≤ rowMass W' Y := fun Y => (htrans.2.2.2.1 Y).1
  have hpair : (1 - Grad.lambda (d+1) D.b c) * pairForm W' V w ≤ Δ * (BW / 2) *
      ((∑ x, edgeAverage (aW / 2) (Bg.ambientConfig V) (g.index x) ^ 3 *
          ‖w (g.index x)‖ ^ 2) +
        D.b ^ (-(5/4 : ℝ)) * ∑ x, ‖w (g.index x)‖ ^ 2) := by
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) hgap0).trans ?_
    refine (mul_le_mul_of_nonneg_right hgap (abs_nonneg _)).trans ?_
    rw [mul_assoc, mul_assoc Δ]
    exact mul_le_mul_of_nonneg_left
      (inv_mul_abs_pairForm_le g hleg hα'.le hαa hBW.le hb1 W' hW' V w) hΔ0
  have hmet := half_countSq_le_metric hα'.le hαa hBW.le hK0.le W' hW' hrow V w hrτ
  -- absorption
  have hsσ : As * Real.sqrt τ ≤ (L : ℝ) ^ 2 / 8 := by
    have h1 : Real.sqrt τ ≤ σ := by
      rw [← Real.sqrt_sq hσ0.le]
      exact Real.sqrt_le_sqrt hτσ
    refine (mul_le_mul_of_nonneg_left h1 hAs0.le).trans_eq ?_
    rw [hσ]
    field_simp
  rw [hAs] at hsσ
  rw [hAb] at hEb
  exact absorb hℓ0.le hC₁.le hBW.le hΔ0 hK1
    (Real.rpow_nonneg hb0.le _) hE0.le hlam2 hedge hchord hcount hCsℓ hL' hAe hsσ hEb
    hmp hpf (sum_gradError_le D hb1 α V w) hBs hT hT' hN hpair hmet

end SigmaModel
