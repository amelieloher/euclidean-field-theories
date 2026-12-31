module

public import Phi44.Statements.P1.GaussianCouplingBound
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! Extending the real test estimate of Theorem C to complex tests (paper line 3385). -/

public noncomputable section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.W2

local notation "Space" => Fin 4 → ℝ

private theorem momentumDot_neg_left (p : Space) (x : Site) :
    momentumDot (-p) x = -momentumDot p x := by
  simp only [momentumDot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

private theorem latticeFourier_neg_conj (v : Site →₀ ℝ) (p : Space) :
    latticeFourier v (-p) = conj (latticeFourier v p) := by
  simp only [latticeFourier, Finsupp.sum, momentumDot_neg_left, map_sum, map_mul, Complex.conj_ofReal,
    ← Complex.exp_conj, map_neg, Complex.conj_I]
  simp only [Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]

private theorem continuous_latticeFourier (v : Site →₀ ℝ) : Continuous (latticeFourier v) := by
  unfold latticeFourier Finsupp.sum momentumDot
  fun_prop

private theorem zone_neg_preimage : (fun p : Space => -p) ⁻¹' brillouinZone = brillouinZone := by
  ext p
  change ((∀ i, -Real.pi ≤ -p i) ∧ (∀ i, -p i ≤ Real.pi)) ↔
    ((∀ i, -Real.pi ≤ p i) ∧ (∀ i, p i ≤ Real.pi))
  constructor
  · exact fun h => ⟨fun i => neg_le.mp (h.2 i), fun i => le_of_neg_le_neg (h.1 i)⟩
  · exact fun h => ⟨fun i => neg_le_neg (h.2 i), fun i => neg_le.mpr (h.1 i)⟩

private theorem neg_preserves_zone :
    MeasurePreserving (fun p : Space => -p) (volume.restrict brillouinZone)
      (volume.restrict brillouinZone) := by
  have hm : MeasurableSet brillouinZone := isClosed_Icc.measurableSet
  simpa only [zone_neg_preimage] using (Measure.measurePreserving_neg (volume : Measure Space)).restrict_preimage hm

private theorem weightedFourier_split {W : Space → ℝ≥0∞}
    (hmW : Measurable W) (heW : ∀ p, W (-p) = W p) (v w : Site →₀ ℝ) :
    (∫⁻ p in brillouinZone, ENNReal.ofReal (‖latticeFourier v p‖ ^ 2) * W p) +
    (∫⁻ p in brillouinZone, ENNReal.ofReal (‖latticeFourier w p‖ ^ 2) * W p) =
    ∫⁻ p in brillouinZone, ENNReal.ofReal (‖latticeFourier v p + Complex.I * latticeFourier w p‖ ^ 2) * W p := by
  let A (p : Space) := latticeFourier v p
  let B (p : Space) := latticeFourier w p
  let F (p : Space) := ENNReal.ofReal (‖A p + Complex.I * B p‖ ^ 2) * W p
  have hf : Measurable F :=
    (((continuous_latticeFourier v).add ((continuous_latticeFourier w).const_mul _)).norm.pow 2
      |>.measurable.ennreal_ofReal).mul hmW
  have ha : Measurable (fun p => ENNReal.ofReal (‖A p‖ ^ 2) * W p) :=
    ((continuous_latticeFourier v).norm.pow 2 |>.measurable.ennreal_ofReal).mul hmW
  have hs (p : Space) :
      ENNReal.ofReal (‖A p‖ ^ 2) * W p + ENNReal.ofReal (‖B p‖ ^ 2) * W p =
        ENNReal.ofReal (1 / 2) * (F p + F (-p)) := by
    have hc : ‖A (-p) + Complex.I * B (-p)‖ = ‖A p - Complex.I * B p‖ := by
      change ‖latticeFourier v (-p) + Complex.I * latticeFourier w (-p)‖ = _
      rw [latticeFourier_neg_conj, latticeFourier_neg_conj, ← Complex.norm_conj (A p - _),
        map_sub, map_mul, Complex.conj_I, neg_mul, sub_neg_eq_add]
    have h := parallelogram_law_with_norm ℂ (A p) (Complex.I * B p)
    rw [norm_mul, Complex.norm_I, one_mul] at h
    dsimp only [F]
    rw [hc, heW, ← add_mul, ← add_mul, ← mul_assoc,
      ← ENNReal.ofReal_add (sq_nonneg ‖A p + Complex.I * B p‖) (sq_nonneg ‖A p - Complex.I * B p‖),
      ← ENNReal.ofReal_add (sq_nonneg ‖A p‖) (sq_nonneg ‖B p‖),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), h]
    congr 1
    congr 1
    ring
  have hneg : (∫⁻ p in brillouinZone, F (-p)) = ∫⁻ p in brillouinZone, F p :=
    neg_preserves_zone.lintegral_comp_emb (Homeomorph.neg Space).measurableEmbedding F
  calc
    _ = ∫⁻ p in brillouinZone, ENNReal.ofReal (‖A p‖ ^ 2) * W p +
        ENNReal.ofReal (‖B p‖ ^ 2) * W p := (lintegral_add_left ha _).symm
    _ = ∫⁻ p in brillouinZone, ENNReal.ofReal (1 / 2) * (F p + F (-p)) :=
      lintegral_congr hs
    _ = _ := by
      have hm : Measurable (fun p => F p + F (-p)) := hf.add (hf.comp neg_preserves_zone.measurable)
      change _ = ∫⁻ p in brillouinZone, F p
      have hhalf : ENNReal.ofReal (1 / 2) * 2 = 1 := by
        rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        norm_num
      rw [lintegral_const_mul _ hm, lintegral_add_left hf,
        hneg, ← two_mul, ← mul_assoc, hhalf, one_mul]

private theorem couplingWeight_even (g : ℝ) (p : Space) :
    (latticeSymbol (-p))⁻¹ * ((g⁻¹ + Real.log (2 + (euclidNorm (-p))⁻¹)) ^ 2)⁻¹ =
    (latticeSymbol p)⁻¹ * ((g⁻¹ + Real.log (2 + (euclidNorm p)⁻¹)) ^ 2)⁻¹ := by
  simp only [latticeSymbol, euclidNorm, Pi.neg_apply, Real.cos_neg, neg_sq]

/-- Apply the first marginal-pair estimate of Theorem C to real and imaginary
parts. Reflection of the Brillouin zone removes the Fourier cross term. -/
theorem gaussianCoupling_complex (h : GaussianCouplingBound.Stmt) :
    ∃ g₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ g : ℝ, 0 < g → g ≤ g₀ →
      CriticalObjectsWellDefined g ∧ ∃ P : Measure (Field × Field × Field),
        IsProbabilityMeasure P ∧ IsShiftInvariant P ∧ P.map Prod.fst = criticalLaw g ∧
        IsCenteredGaussianField (P.map fun t => t.2.1)
          (fun x y => (stiffness g)⁻¹ * latticeGreen (x - y)) ∧
        ∀ v w : Site →₀ ℝ,
          (∫⁻ t, ENNReal.ofReal
            (‖(finsuppPairing v (t.1 - t.2.1) : ℂ) +
              Complex.I * (finsuppPairing w (t.1 - t.2.1) : ℂ)‖ ^ 2) ∂P) ≤
          ENNReal.ofReal C * ∫⁻ p in brillouinZone, ENNReal.ofReal
            (‖latticeFourier v p + Complex.I * latticeFourier w p‖ ^ 2 / latticeSymbol p *
              ((g⁻¹ + Real.log (2 + (euclidNorm p)⁻¹)) ^ 2)⁻¹) := by
  obtain ⟨g₀, hg₀, C, hC, h⟩ := h
  refine ⟨g₀, hg₀, C, hC, fun g hg hg' => ?_⟩
  obtain ⟨hd, P, hP, hshift, hfirst, hfree, _, hb⟩ := h g hg hg'
  refine ⟨hd, P, hP, hshift, hfirst, hfree, fun v w => ?_⟩
  let L (v : Site →₀ ℝ) (t : Field × Field × Field) := finsuppPairing v (t.1 - t.2.1)
  have hm (v : Site →₀ ℝ) : Measurable (L v) := by
    change Measurable fun t : Field × Field × Field => ∑ y ∈ v.support, v y * (t.1 y - t.2.1 y)
    exact Finset.measurable_sum _ fun y _ =>
      (((measurable_pi_apply y).comp measurable_fst).sub
        ((measurable_pi_apply y).comp (measurable_fst.comp measurable_snd))).const_mul _
  have hn (a b : ℝ) : ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.mul_re, Complex.mul_im, pow_two]
  let W (p : Space) := ENNReal.ofReal
    ((latticeSymbol p)⁻¹ * ((g⁻¹ + Real.log (2 + (euclidNorm p)⁻¹)) ^ 2)⁻¹)
  have hmW : Measurable W := by
    unfold W latticeSymbol euclidNorm
    fun_prop
  have hh (a : ℝ) (p : Space) (ha : 0 ≤ a) :
      ENNReal.ofReal (a / latticeSymbol p * ((g⁻¹ + Real.log (2 + (euclidNorm p)⁻¹)) ^ 2)⁻¹) =
        ENNReal.ofReal a * W p := by
    rw [← ENNReal.ofReal_mul ha, div_eq_mul_inv, mul_assoc]
  simp_rw [hn, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  rw [lintegral_add_left (((hm v).pow_const 2).ennreal_ofReal)]
  refine (add_le_add (hb v).1 (hb w).1).trans_eq ?_
  simp_rw [hh _ _ (sq_nonneg _)]
  rw [← mul_add, weightedFourier_split hmW (fun p => congrArg ENNReal.ofReal (couplingWeight_even g p))]

end Phi44.Proofs.W2
