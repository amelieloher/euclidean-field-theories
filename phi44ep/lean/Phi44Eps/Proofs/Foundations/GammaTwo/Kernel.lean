module

public import Phi44Eps.Statements.Foundations.FndB.GammaTwo
public import Phi44Eps.Proofs.Foundations.GammaTwo.Bipolar
import Phi44Eps.Proofs.Foundations.GammaTwo.Homogeneous
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# `γ₂` from a kernel of the three lengths

Paper `paper/phi44eps.tex`, lines 8058–8090. For a function `K` of `(|q₁|,|q₂|,|q₃|)`, homogeneous of degree `-6`, the number `⟨K⟩` of `homogeneousIntegral` is `8π² ∬ t₁t₂ K(1,t₁,t₂)`
over the range of bipolar coordinates (`lintegral_kernel`, with `f = |q₁|`). If the three functions that arise from `K` by cyclic permutations add up to
`Q' = 1/(|q₁|^{3/2}|q₂|^{3/2}|q₃|^{3/2}Σ)`, then `9γ₂ = ∬ t₁t₂ K(1,t₁,t₂)` (`gammaTwo_eq_kernel`). The cyclic permutation is a linear map of determinant one, and with
`f = Σ^{2/3}` it changes neither `f` nor the Lebesgue measure.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.GammaTwo

/-- The three lengths `(|q₁|, |q₂|, |q₁ + q₂|)`. -/
@[expose] noncomputable def lengths (q : Space × Space) : ℝ × ℝ × ℝ := (‖q.1‖, ‖q.2‖, ‖q.1 + q.2‖)

/-- The cyclic permutation of three numbers. -/
@[expose] def rot (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.2.1, p.2.2, p.1)

/-- `Σ = a^{3/2} + b^{3/2} + d^{3/2}`. -/
@[expose] noncomputable def sig (p : ℝ × ℝ × ℝ) : ℝ := p.1 ^ (3 / 2 : ℝ) + p.2.1 ^ (3 / 2 : ℝ) + p.2.2 ^ (3 / 2 : ℝ)

/-- The kernel `Q' = 1/((abd)^{3/2} Σ)`. -/
@[expose] noncomputable def symKernel (p : ℝ × ℝ × ℝ) : ℝ := 1 / (p.1 ^ (3 / 2 : ℝ) * p.2.1 ^ (3 / 2 : ℝ) * p.2.2 ^ (3 / 2 : ℝ) * sig p)

/-- Homogeneity of degree `-6` on the positive octant's closure. -/
@[expose] def HomKernel (K : ℝ × ℝ × ℝ → ℝ≥0∞) : Prop :=
  ∀ (c : ℝ) (p : ℝ × ℝ × ℝ), 0 < c → 0 ≤ p.1 → 0 ≤ p.2.1 → 0 ≤ p.2.2 → K (c • p) = .ofReal (c ^ (-6 : ℝ)) * K p

theorem measurable_lengths : Measurable lengths := by unfold lengths; fun_prop

theorem measurable_sig : Measurable sig := by unfold sig; fun_prop

theorem lengths_smul {c : ℝ} (hc : 0 < c) (q : Space × Space) : lengths (c • q) = c • lengths q := by
  simp only [lengths, Prod.smul_fst, Prod.smul_snd, ← smul_add, norm_smul, Real.norm_of_nonneg hc.le, Prod.smul_mk, smul_eq_mul]

theorem sig_smul {c : ℝ} (hc : 0 < c) {p : ℝ × ℝ × ℝ} (h1 : 0 ≤ p.1) (h2 : 0 ≤ p.2.1) (h3 : 0 ≤ p.2.2) : sig (c • p) = c ^ (3 / 2 : ℝ) * sig p := by
  simp only [sig, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [Real.mul_rpow hc.le h1, Real.mul_rpow hc.le h2, Real.mul_rpow hc.le h3]
  ring

theorem ae_pos : ∀ᵐ q : Space × Space, 0 < ‖q.1‖ ∧ 0 < ‖q.2‖ ∧ 0 < ‖q.1 + q.2‖ := by
  have h1 : ∀ᵐ q : Space × Space, q.1 ≠ 0 :=
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Space)) (ν := (volume : Measure Space))).ae (Measure.ae_ne volume (0 : Space))
  have h2 : ∀ᵐ q : Space × Space, q.2 ≠ 0 :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Space)) (ν := (volume : Measure Space))).ae (Measure.ae_ne volume (0 : Space))
  have h3 : ∀ᵐ q : Space × Space, q.1 + q.2 ≠ 0 :=
    ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Space)) (ν := (volume : Measure Space))).comp
      (measurePreserving_prod_add volume volume).quasiMeasurePreserving).ae (Measure.ae_ne volume (0 : Space))
  filter_upwards [h1, h2, h3] with q h1 h2 h3
  exact ⟨norm_pos_iff.2 h1, norm_pos_iff.2 h2, norm_pos_iff.2 h3⟩

/-- Integrals of radial functions. -/
private theorem lintegral_radial {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q : Space, F ‖q‖ = .ofReal (4 * Real.pi) * ∫⁻ t in Ioi (0 : ℝ), .ofReal (t ^ 2) * F t := by
  have h := bipolarCoordinates (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (by simp) (fun t => F t.1) (by fun_prop)
  change _ = ∫⁻ t in bipolarSet, _ at h
  rw [h, setLIntegral_bipolarSet (by fun_prop), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  have h1 (s : ℝ) : ENNReal.ofReal (2 * Real.pi * t * s) * F t = ENNReal.ofReal (2 * Real.pi * t) * F t * ENNReal.ofReal s := by
    rw [ENNReal.ofReal_mul (p := 2 * Real.pi * t) (by positivity)]; ring
  simp only [h1]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_slice ht, mul_right_comm, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc (ENNReal.ofReal (4 * Real.pi)),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

/-- The inner integral over `q₂`. -/
private theorem lintegral_inner {K : ℝ × ℝ × ℝ → ℝ≥0∞} (hK : Measurable K) (hom : HomKernel K) {x : Space} (hx : x ≠ 0) :
    ∫⁻ y : Space, K (lengths (x, y)) = .ofReal (‖x‖ ^ (-3 : ℝ)) * ∫⁻ t in bipolarSet, .ofReal (2 * Real.pi * t.1 * t.2) * K (1, t) := by
  have hc : 0 < ‖x‖ := norm_pos_iff.2 hx
  have he : ‖‖x‖⁻¹ • x‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc.ne']
  have hm : Measurable fun y : Space => K (lengths (x, y)) := hK.comp (measurable_lengths.comp measurable_prodMk_left)
  have hb := bipolarCoordinates _ he (fun t => K (1, t)) (hK.comp measurable_prodMk_left)
  change _ = ∫⁻ t in bipolarSet, _ at hb
  rw [← hb, lintegral_eq_smul volume hc hm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  have h1 : lengths (x, ‖x‖ • y) = ‖x‖ • (1, ‖y‖, ‖‖x‖⁻¹ • x + y‖) := by
    have h2 : x + ‖x‖ • y = ‖x‖ • (‖x‖⁻¹ • x + y) := by rw [smul_add, smul_inv_smul₀ hc.ne']
    simp only [lengths, h2, norm_smul, norm_norm, Prod.smul_mk, smul_eq_mul, mul_one]
  rw [h1, hom _ _ hc zero_le_one (norm_nonneg _) (norm_nonneg _), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), finrank_euclideanSpace_fin, ← Real.rpow_natCast,
    ← Real.rpow_add hc]
  norm_num

/-- **The number `⟨K⟩`.** -/
theorem lintegral_kernel {K : ℝ × ℝ × ℝ → ℝ≥0∞} (hK : Measurable K) (hom : HomKernel K) {f : Space × Space → ℝ} (hf : Measurable f)
    (hfh : ∀ (c : ℝ) (q : Space × Space), 0 < c → f (c • q) = c * f q) (hpos : ∀ᵐ q, 0 < f q) {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ q, K (lengths q) * G (f q) = .ofReal (8 * Real.pi ^ 2) * (∫⁻ t in bipolarSet, .ofReal (t.1 * t.2) * K (1, t)) * ∫⁻ t in Ioi (0 : ℝ), G t * .ofReal t⁻¹ := by
  obtain ⟨I, hI⟩ := homogeneousIntegral (fun q => K (lengths q)) (hK.comp measurable_lengths) fun c q hc => by
    rw [lengths_smul hc]; exact hom _ _ hc (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
  rw [hI f hf hfh hpos G hG]
  congr 1
  let H : ℝ → ℝ≥0∞ := (Ioc 1 (Real.exp 1)).indicator 1
  have hH : Measurable H := measurable_one.indicator measurableSet_Ioc
  have hH1 : ∫⁻ t in Ioi (0 : ℝ), H t * .ofReal t⁻¹ = 1 := by
    rw [lintegral_inv_eq_exp]
    have : (fun u => H (Real.exp u)) = (Ioc (0 : ℝ) 1).indicator 1 := by
      funext u
      simp only [H, indicator, mem_Ioc, Real.exp_le_exp, Real.one_lt_exp_iff, Pi.one_apply]
    rw [this, lintegral_indicator_one measurableSet_Ioc]
    simp
  have h1 := hI (fun q => ‖q.1‖) (by fun_prop) (fun c q hc => by simp [norm_smul, abs_of_pos hc]) (ae_pos.mono fun q hq => hq.1) H hH
  rw [hH1, mul_one] at h1
  have hm : Measurable fun q : Space × Space => K (lengths q) * H ‖q.1‖ := (hK.comp measurable_lengths).mul (hH.comp (by fun_prop))
  set J := ∫⁻ t in bipolarSet, .ofReal (2 * Real.pi * t.1 * t.2) * K (1, t) with hJ
  have h2 : ∫⁻ x : Space, ∫⁻ y : Space, K (lengths (x, y)) * H ‖x‖ = ∫⁻ x : Space, .ofReal (‖x‖ ^ (-3 : ℝ)) * H ‖x‖ * J := by
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0 : Space)] with x hx
    have hKx : Measurable fun y : Space => K (lengths (x, y)) := hK.comp (measurable_lengths.comp measurable_prodMk_left)
    rw [lintegral_mul_const _ hKx, lintegral_inner hK hom hx]
    ring
  have hR : Measurable fun t : ℝ => ENNReal.ofReal (t ^ (-3 : ℝ)) * H t := (by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal (t ^ (-3 : ℝ))).mul hH
  have h3 : ∫⁻ x : Space, .ofReal (‖x‖ ^ (-3 : ℝ)) * H ‖x‖ = .ofReal (4 * Real.pi) := by
    rw [lintegral_radial hR]
    have h4 : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) * (ENNReal.ofReal (t ^ (-3 : ℝ)) * H t) = ∫⁻ t in Ioi (0 : ℝ), H t * .ofReal t⁻¹ := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_comm, ← Real.rpow_natCast, ← Real.rpow_add ht, ← Real.rpow_neg_one]
      norm_num
    rw [h4, hH1, mul_one]
  have hJ' : J = .ofReal (2 * Real.pi) * ∫⁻ t in bipolarSet, .ofReal (t.1 * t.2) * K (1, t) := by
    rw [hJ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun t => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc (2 * Real.pi)]
  have hRn : Measurable fun x : Space => ENNReal.ofReal (‖x‖ ^ (-3 : ℝ)) * H ‖x‖ := hR.comp measurable_norm
  rw [← h1, Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable, h2, lintegral_mul_const _ hRn, h3, hJ', ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

/-! ### The cyclic permutation -/

/-- The map `(q₁, q₂) ↦ (q₂, q₃)` with `q₃ = -q₁ - q₂` preserves the Lebesgue measure. -/
theorem measurePreserving_cycle : MeasurePreserving (fun q : Space × Space => (q.2, -(q.1 + q.2))) := by
  have h1 : MeasurePreserving (fun q : Space × Space => (q.2, q.1 + q.2)) := measurePreserving_prod_add_swap_right volume volume
  have h2 : MeasurePreserving (Prod.map id Neg.neg : Space × Space → Space × Space) := (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  exact h2.comp h1

theorem lengths_cycle (q : Space × Space) : lengths (q.2, -(q.1 + q.2)) = rot (lengths q) := by
  simp only [lengths, rot, norm_neg]
  rw [show q.2 + -(q.1 + q.2) = -q.1 by abel, norm_neg]

theorem sig_rot (p : ℝ × ℝ × ℝ) : sig (rot p) = sig p := by
  simp only [sig, rot]; ring

theorem lintegral_rot {F : ℝ × ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) : ∫⁻ q, F (rot (lengths q)) = ∫⁻ q, F (lengths q) := by
  simp_rw [← lengths_cycle]
  exact measurePreserving_cycle.lintegral_comp (hF.comp measurable_lengths)

/-! ### The number `γ₂` -/

private theorem lintegral_profile : ∫⁻ t in Ioi (0 : ℝ), .ofReal (t ^ (3 / 2 : ℝ) * Real.exp (-t ^ (3 / 2 : ℝ))) * .ofReal t⁻¹ = .ofReal (2 / 3) := by
  have h1 : ∫⁻ t in Ioi (0 : ℝ), .ofReal (t ^ (3 / 2 : ℝ) * Real.exp (-t ^ (3 / 2 : ℝ))) * .ofReal t⁻¹ =
      ∫⁻ t in Ioi (0 : ℝ), .ofReal (t ^ (1 / 2 : ℝ) * Real.exp (-t ^ (3 / 2 : ℝ))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_right_comm, ← Real.rpow_neg_one, ← Real.rpow_add ht]
    norm_num
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_rpow_mul_exp_neg_rpow (by norm_num) (by norm_num))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => by positivity), integral_rpow_mul_exp_neg_rpow (by norm_num) (by norm_num)]
  norm_num

theorem gammaTwoIntegrand_nonneg (q : Space × Space) : 0 ≤ gammaTwoIntegrand q := by unfold gammaTwoIntegrand; positivity

theorem measurable_gammaTwoIntegrand : Measurable gammaTwoIntegrand := by unfold gammaTwoIntegrand; fun_prop

/-- The integral in the definition of `γ₂`. -/
theorem lintegral_gammaTwoIntegrand {K : ℝ × ℝ × ℝ → ℝ≥0∞} (hK : Measurable K) (hom : HomKernel K)
    (hsum : ∀ᵐ q, K (lengths q) + K (rot (lengths q)) + K (rot (rot (lengths q))) = .ofReal (symKernel (lengths q))) :
    ∫⁻ q, .ofReal (gammaTwoIntegrand q) = .ofReal (16 * Real.pi ^ 2) * ∫⁻ t in bipolarSet, .ofReal (t.1 * t.2) * K (1, t) := by
  let G : ℝ → ℝ≥0∞ := fun t => .ofReal (t ^ (3 / 2 : ℝ) * Real.exp (-t ^ (3 / 2 : ℝ)))
  let g : ℝ × ℝ × ℝ → ℝ≥0∞ := fun p => G (sig p ^ (2 / 3 : ℝ))
  have hG : Measurable G := by fun_prop
  have hg : Measurable g := hG.comp (measurable_sig.pow_const _)
  have hrot : Measurable rot := by unfold rot; fun_prop
  have hsig (q : Space × Space) : 0 ≤ sig (lengths q) := by unfold sig lengths; positivity
  have h1 : ∫⁻ q, .ofReal (gammaTwoIntegrand q) = ∫⁻ q, (K (lengths q) + K (rot (lengths q)) + K (rot (rot (lengths q)))) * g (lengths q) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hsum, ae_pos] with q hq hp
    obtain ⟨ha, hb, hd⟩ := hp
    have hs : 0 < sig (lengths q) := by unfold sig lengths; positivity
    have hn : ‖-q.1 - q.2‖ = ‖q.1 + q.2‖ := by rw [← norm_neg]; congr 1; abel
    rw [hq]
    simp only [g, G]
    rw [← ENNReal.ofReal_mul (by unfold symKernel lengths; positivity), ← Real.rpow_mul hs.le, show (2 / 3 * (3 / 2) : ℝ) = 1 by norm_num, Real.rpow_one]
    congr 1
    unfold gammaTwoIntegrand symKernel
    have he : -‖q.1‖ ^ (3 / 2 : ℝ) - ‖q.2‖ ^ (3 / 2 : ℝ) - ‖-q.1 - q.2‖ ^ (3 / 2 : ℝ) = -sig (lengths q) := by rw [hn]; simp only [sig, lengths]; ring
    rw [he, hn]
    generalize sig (lengths q) = S at hs
    simp only [lengths]
    field_simp
  have h2 : ∫⁻ q, K (lengths q) * g (lengths q) = .ofReal (8 * Real.pi ^ 2) * (∫⁻ t in bipolarSet, .ofReal (t.1 * t.2) * K (1, t)) * .ofReal (2 / 3) := by
    rw [← lintegral_profile]
    refine lintegral_kernel hK hom (f := fun q => sig (lengths q) ^ (2 / 3 : ℝ)) ((measurable_sig.comp measurable_lengths).pow_const _) (fun c q hc => ?_) ?_ hG
    · rw [lengths_smul hc, sig_smul hc (norm_nonneg _) (norm_nonneg _) (norm_nonneg _), Real.mul_rpow (by positivity) (hsig q), ← Real.rpow_mul hc.le]
      norm_num
    · filter_upwards [ae_pos] with q ⟨ha, hb, hd⟩
      unfold sig lengths
      positivity
  have hKg : Measurable fun p => K p * g p := hK.mul hg
  have hKr : Measurable fun p => K (rot p) * g p := (hK.comp hrot).mul hg
  have hgr (p : ℝ × ℝ × ℝ) : g (rot p) = g p := by simp only [g, sig_rot]
  have h3 : ∫⁻ q, K (rot (lengths q)) * g (lengths q) = ∫⁻ q, K (lengths q) * g (lengths q) := by
    rw [← lintegral_rot hKg]; simp only [hgr]
  have h4 : ∫⁻ q, K (rot (rot (lengths q))) * g (lengths q) = ∫⁻ q, K (lengths q) * g (lengths q) := by
    rw [← h3, ← lintegral_rot hKr]; simp only [hgr]
  have m1 : Measurable fun q => K (lengths q) * g (lengths q) := hKg.comp measurable_lengths
  have m2 : Measurable fun q => K (rot (lengths q)) * g (lengths q) := hKr.comp measurable_lengths
  rw [h1]
  simp only [add_mul]
  have m3 : Measurable fun q => K (lengths q) * g (lengths q) + K (rot (lengths q)) * g (lengths q) := m1.add m2
  rw [lintegral_add_left m3, lintegral_add_left m1, h3, h4, h2]
  generalize ∫⁻ t in bipolarSet, .ofReal (t.1 * t.2) * K (1, t) = J
  rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity), ← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  ring

/-- `9 γ₂ = ∬ t₁ t₂ K(1,t₁,t₂) dt₁ dt₂`. -/
theorem gammaTwo_eq_kernel {K : ℝ × ℝ × ℝ → ℝ≥0∞} (hK : Measurable K) (hom : HomKernel K)
    (hsum : ∀ᵐ q, K (lengths q) + K (rot (lengths q)) + K (rot (rot (lengths q))) = .ofReal (symKernel (lengths q))) :
    gammaTwo = 1 / 9 * (∫⁻ t in bipolarSet, .ofReal (t.1 * t.2) * K (1, t)).toReal := by
  rw [gammaTwo, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall gammaTwoIntegrand_nonneg) measurable_gammaTwoIntegrand.aestronglyMeasurable,
    lintegral_gammaTwoIntegrand hK hom hsum, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have := Real.pi_ne_zero
  field_simp
  ring

end Phi44Eps.Proofs.GammaTwo
