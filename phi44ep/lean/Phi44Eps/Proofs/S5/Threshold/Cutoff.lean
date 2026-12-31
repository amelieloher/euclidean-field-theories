module

public import Phi44Eps.Statements.S5.CriticalStatements
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S5.FreeLaws.Increase
import Phi44Eps.Proofs.S5.FreeState.Bounds
import Phi44Eps.Proofs.S5.Infrared.Threshold
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.Limits.Rows
import Phi44Eps.Proofs.S5.Signs.Normalisation
import Phi44Eps.Proofs.S5.Threshold.Divergence
import Phi44Eps.Proofs.S5.Threshold.Finite
import Phi44Eps.Proofs.S5.Threshold.Isolated
import Phi44Eps.Proofs.S5.Threshold.Ratio

/-!
# The cutoff susceptibility near the critical mass (Proposition 5.10(iii))

Paper `paper/phi44eps.tex`, lines 1105 and 1121–1123.

* For `g < ∞` the matrix `J_R` at the mass `λ` is at most `J_∞` at the mass `λ + D_R(0)`, so `χ_R(λ) ≤ χ(λ + D_R(0))`.
* For `g = ∞` one has `J_R ≤ θ J_∞` off the diagonal with `θ < 1`, and `E_{b,θJ}` is the law of `θ^{-1/2} φ` under `E_{θb,J}`. So `χ_R(b) ≤ χ(θb)/θ`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace Threshold

variable {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}

/-- Free states are equal if the free laws in all finite sets are. -/
private theorem freeState_congr {b b' : ℝ} {J J' : Site → ℝ} (h : ∀ Λ, boxLaw g b J Λ 0 = boxLaw g b' J' Λ 0) : freeState g b J 0 = freeState g b' J' 0 := by
  have h1 : boxLawFinite g b J 0 = boxLawFinite g b' J' 0 := funext fun n => Subtype.ext (h (box n))
  rw [freeState, freeState, h1]

private theorem freeState_congr_param (hg : g ≠ ⊤) (b b' : ℝ) (J : Site → ℝ) : freeState g b J 0 = freeState g b' J 0 :=
  freeState_congr fun Λ => by rw [boxLaw, boxLaw, finiteLaw, finiteLaw, ferroLaw_congr_param hg b b']

/-- In the Ising model the diagonal does not matter. -/
private theorem freeState_congr_diagonal {b : ℝ} (hb : 0 < b) {J J' : Site → ℝ} (h : ∀ x, x ≠ 0 → J x = J' x) : freeState ⊤ b J 0 = freeState ⊤ b J' 0 :=
  freeState_congr fun Λ => by
    rw [boxLaw, boxLaw, finiteLaw, finiteLaw]
    exact congrArg _ ((isingNormalisation Λ b hb (kernelMatrix J' Λ) _).1 _ fun x y hxy => h _ fun h0 => hxy (Subtype.ext (sub_eq_zero.1 h0)))

/-- Free laws of the Ising model in terms of signs. -/
private theorem pairMoment_boxLaw_ising {b : ℝ} (hb : 0 < b) (J : Site → ℝ) (Λ : Finset Site) (x y : Site) :
    pairMoment (boxLaw ⊤ b J Λ 0) x y = b * ∫ σ, extendZero Λ σ x * extendZero Λ σ y ∂ferroLaw ⊤ 1 (b • kernelMatrix J Λ) 0 := by
  have hm := measurable_extendZero Λ
  have hc (z : Site) : Measurable fun φ : Λ → ℝ => extendZero Λ φ z := (measurable_pi_apply z).comp hm
  have h0 : (√b • fun u : Λ => (0 : Field) u) = 0 := by
    funext u
    simp
  have hs (σ : Λ → ℝ) (z : Site) : extendZero Λ (fun u => √b * σ u) z = √b * extendZero Λ σ z := by
    by_cases hz : z ∈ Λ <;> simp [extendZero, hz]
  have hsm : Measurable fun (σ : Λ → ℝ) u => √b * σ u := by fun_prop
  have hF : Measurable fun φ : Field => φ x * φ y := by fun_prop
  have hF' : Measurable fun φ : Λ → ℝ => extendZero Λ φ x * extendZero Λ φ y := (hc x).mul (hc y)
  rw [pairMoment, boxLaw, integral_map hm.aemeasurable hF.aestronglyMeasurable, finiteLaw, (isingNormalisation Λ b hb (kernelMatrix J Λ) _).2, h0,
    integral_map hsm.aemeasurable hF'.aestronglyMeasurable, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [hs]
  linear_combination (extendZero Λ σ x * extendZero Λ σ y) * Real.mul_self_sqrt hb.le

/-- `E_{b,θJ}` is the law of `θ^{-1/2} φ` under `E_{θb,J}` (line 1123), for the two-point function. -/
private theorem twoPoint_scale {b θ : ℝ} (hb : 0 < b) (hθ : 0 < θ) {J : Site → ℝ} (hJ : IsInteractionKernel J) (hJ' : IsInteractionKernel fun x => θ * J x) (x : Site) :
    twoPoint (freeState ⊤ b (fun x => θ * J x) 0) x = θ⁻¹ * twoPoint (freeState ⊤ (θ * b) J 0) x := by
  have h1 := FreeInequalities.tendsto_pairMoment ⟨ENNReal.zero_lt_top, fun _ => hb⟩ hJ' 0 x
  have h2 := (FreeInequalities.tendsto_pairMoment ⟨ENNReal.zero_lt_top, fun _ => mul_pos hθ hb⟩ hJ 0 x).const_mul θ⁻¹
  refine tendsto_nhds_unique (h1.congr fun Λ => ?_) h2
  have hM : b • kernelMatrix (fun x => θ * J x) Λ = (θ * b) • kernelMatrix J Λ := by
    ext u v
    simp only [kernelMatrix, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [pairMoment_boxLaw_ising hb, pairMoment_boxLaw_ising (mul_pos hθ hb), hM, ← mul_assoc, inv_mul_cancel_left₀ hθ.ne']

/-- The comparison of free states for the two-point function. -/
private theorem twoPoint_mono {b : ℝ} (hgb : IsFerroParam g b) {J J' : Site → ℝ} (hJ : IsInteractionKernel J) (hJ' : IsInteractionKernel J') (h : ∀ x, J x ≤ J' x) (x : Site) :
    twoPoint (freeState g b J 0) x ≤ twoPoint (freeState g b J' 0) x := by
  have h1 := ((freeLawsIncrease g b b J J' hgb hJ hJ' le_rfl h).1 2 ![0, x]).2.2
  rw [spinMoment_pair, spinMoment_pair] at h1
  exact h1

/-- `χ_R(λ) ≤ χ(λ + D_R(0))` for `g < ∞` (line 1121). -/
private theorem chiTop_le_shift (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) (ht : g < ⊤) (lam : ℝ) {R : ℝ≥0∞} (hR : 0 < R) (hRt : R < ⊤) :
    chiTop ε g lam R ≤ susceptibility ε g (lam + cutKernelTop ε R 0) 0 := by
  rw [← chiTop_top]
  refine ENNReal.tsum_le_tsum fun x => ENNReal.ofReal_le_ofReal ?_
  have hgb : IsFerroParam g (-(lam + cutKernelTop ε R 0)) := ⟨hg, fun h => absurd h ht.ne⟩
  rw [latticeLaw, latticeLaw, freeState_congr_param ht.ne (-lam) (-(lam + cutKernelTop ε R 0))]
  refine twoPoint_mono hgb (Limits.isInteractionKernel_cutInteraction hε _ hR) (Limits.isInteractionKernel_cutInteraction hε _ ENNReal.zero_lt_top) (fun z => ?_) x
  by_cases hz : z = 0
  · subst hz
    rw [cutInteraction_top_zero]
    simp only [cutInteraction, interactionKernel, ite_true]
    linarith
  · rw [cutInteraction_of_ne ε _ R hz, cutInteraction_of_ne ε _ ⊤ hz]
    exact (Interaction.cutInteraction_lt hε 0 hR hRt z).le

/-- `χ_R(b) ≤ χ(θb)/θ` for `g = ∞` (line 1123). -/
private theorem chiTop_le_scale (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {R : ℝ≥0∞} (hR : 0 < R) {θ : ℝ} (hθ : 0 < θ)
    (h : ∀ x : Site, x ≠ 0 → cutInteraction ε 0 R x ≤ θ * cutInteraction ε 0 ⊤ x) (hlam : lam < 0) :
    chiTop ε ⊤ lam R ≤ ENNReal.ofReal θ⁻¹ * susceptibility ε ⊤ (θ * lam) 0 := by
  rw [← chiTop_top, chiTop, chiTop, susceptibility, susceptibility, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  rw [← ENNReal.ofReal_mul (inv_pos.2 hθ).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hb : 0 < -lam := neg_pos.2 hlam
  have hJ := Limits.isInteractionKernel_cutInteraction hε (θ * lam) ENNReal.zero_lt_top
  have hJ' : IsInteractionKernel fun x => θ * cutInteraction ε (θ * lam) ⊤ x :=
    ⟨fun x => congrArg (θ * ·) (hJ.1 x), fun x hx => mul_nonneg hθ.le (hJ.2.1 x hx), hJ.2.2.mul_left θ⟩
  -- a mass so large that the diagonal of `J_R` is below that of `θ J_∞`
  let m : ℝ := -(kineticKernel ε 0 + cutKernelTop ε R 0) - θ * cutInteraction ε (θ * lam) ⊤ 0
  have hdiag : freeState ⊤ (-lam) (cutInteraction ε lam R) 0 = freeState ⊤ (-lam) (cutInteraction ε m R) 0 :=
    freeState_congr_diagonal hb fun z hz => by rw [cutInteraction_of_ne ε lam R hz, cutInteraction_of_ne ε m R hz]
  have h1 := twoPoint_mono ⟨ENNReal.zero_lt_top, fun _ => hb⟩ (Limits.isInteractionKernel_cutInteraction hε m hR) hJ' (fun z => ?_) x
  · rw [twoPoint_scale hb hθ hJ hJ', mul_neg, ← hdiag] at h1
    exact h1
  · by_cases hz : z = 0
    · subst hz
      refine le_of_eq ?_
      rw [cutInteraction]
      simp only [interactionKernel, ite_true, m]
      ring
    · rw [cutInteraction_of_ne ε m R hz, cutInteraction_of_ne ε (θ * lam) ⊤ hz]
      exact h z hz

end Threshold

open Threshold

/-- **Proposition 5.10(iii)** (`p.ferro.crit`, line 1105). -/
theorem susceptibilityThresholdCutoff : Phi44Eps.SusceptibilityThreshold.partCutoff.Stmt := by
  intro ε hε g hg R hR
  have hR' : 0 < ENNReal.ofReal R := ENNReal.ofReal_pos.2 hR
  suffices h : ∀ᶠ lam in 𝓝 (criticalMass ε g), cutSusceptibility ε g lam R < ⊤ from ⟨h.self_of_nhds, h⟩
  by_cases ht : g = ⊤
  · subst ht
    obtain ⟨θ, hθ, hθ1, h⟩ := exists_ratio hε hR
    have hc : criticalMass ε ⊤ < 0 := neg_pos.1 ((susceptibilityThresholdFinite ε hε ⊤ hg).2.2.2 rfl).1
    have hlim : Tendsto (fun lam : ℝ => θ * lam) (𝓝 (criticalMass ε ⊤)) (𝓝 (θ * criticalMass ε ⊤)) := tendsto_id.const_mul θ
    have hlt : criticalMass ε ⊤ < θ * criticalMass ε ⊤ := by nlinarith
    filter_upwards [eventually_lt_nhds hc, hlim.eventually_const_lt hlt] with lam h0 h1
    rw [← chiTop_ofReal ε ⊤ lam hR]
    refine (chiTop_le_scale hε hR' hθ h h0).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    exact Infrared.susceptibility_lt_top_of_criticalMass_lt hε ⟨hg, fun _ => neg_pos.2 (mul_neg_of_pos_of_neg hθ h0)⟩ h1
  · have hD : 0 < cutKernelTop ε (ENNReal.ofReal R) 0 := by
      have h := Interaction.cutInteraction_lt hε 0 hR' ENNReal.ofReal_lt_top 0
      rw [cutInteraction_top_zero] at h
      simp only [cutInteraction, interactionKernel, ite_true] at h
      linarith
    filter_upwards [eventually_gt_nhds (sub_lt_self (criticalMass ε g) hD)] with lam h1
    rw [← chiTop_ofReal ε g lam hR]
    exact (chiTop_le_shift hε hg (lt_top_iff_ne_top.2 ht) lam hR' ENNReal.ofReal_lt_top).trans_lt
      (Infrared.susceptibility_lt_top_of_criticalMass_lt hε ⟨hg, fun h => absurd h ht⟩ (sub_lt_iff_lt_add.1 h1))

end Phi44Eps.Proofs
