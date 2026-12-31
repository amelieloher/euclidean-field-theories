module

public import SigmaModel.Proofs.Euclid.Heat.Equation
public import SigmaModel.Proofs.Euclid.Gibbs.Normalize
public import SigmaModel.Proofs.Euclid.Gibbs.IBP
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Jets
public import SigmaModel.Proofs.Euclid.Heat.IntegralDerivative
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Gibbs invariance of the scalar heat flow
EuclidFlowInvariant, P2:L2570, L2616.
-/

public section

open MeasureTheory Finset Set
open scoped ENNReal NNReal

namespace SigmaModel
namespace EuclidHeatTools

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

private theorem grad_le (f : EuclidCoords ι d → ℝ) (z : EuclidCoords ι d)
    (c : EuclidCoord ι d) :
    ‖euclidGrad f z c‖ ≤ ‖iteratedFDeriv ℝ 1 f z‖ := by
  rw [euclidGrad, Bg.coordDeriv, norm_iteratedFDeriv_one]
  simpa [Pi.norm_single] using
    (fderiv ℝ f z).le_opNorm (Pi.single c (1 : ℝ))

private theorem second_le {f : EuclidCoords ι d → ℝ}
    (hf : Bg.HasPolynomialJets f) (z : EuclidCoords ι d) (c : EuclidCoord ι d) :
    ‖Bg.coordDeriv c (Bg.coordDeriv c f) z‖ ≤ ‖iteratedFDeriv ℝ 2 f z‖ := by
  let e : EuclidCoords ι d := Pi.single c 1
  have hd : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) (fderiv ℝ f) :=
    hf.1.fderiv_right (by simp)
  have he : ‖e‖ = 1 := by simp [e, Pi.norm_single]
  have h1 := grad_le (Bg.coordDeriv c f) z c
  have h2 := norm_iteratedFDeriv_clm_apply_const (c := e) (n := 1)
    (x := z) hd.contDiffAt (by simp)
  rw [he, one_mul, norm_iteratedFDeriv_fderiv] at h2
  exact h1.trans h2

private theorem integral_generator_zero (hibp : EuclidIBP.Stmt)
    {γ b : ℝ} {W f : EuclidCoords ι d → ℝ} (hb : 0 < b)
    (hW : EuclidPotential W γ) (hf : Bg.HasPolynomialJets f) :
    (∫ z, euclidGenerator b W f z ∂euclidLaw b W) = 0 := by
  have hi c := hibp d γ b W (Bg.coordDeriv c f) hb hW
    (Bg.Homotopy.jets_coordDeriv hf c) c
  simp only [euclidGenerator]
  rw [integral_finsetSum]
  · apply sum_eq_zero
    intro c _
    rw [integral_sub, integral_const_mul, (hi c).2.2]
    · simp_rw [mul_comm (euclidGrad W _ c), euclidGrad]
      field_simp
      ring
    · simpa only [euclidGrad, mul_comm] using (hi c).2.1
    · exact (hi c).1.const_mul _
  · intro c _
    exact (by simpa only [euclidGrad, mul_comm] using (hi c).2.1 :
      Integrable (fun z => euclidGrad W z c * euclidGrad f z c) (euclidLaw b W)).sub
        ((hi c).1.const_mul _)

omit [DecidableEq ι] in
private theorem norm_pow_integrable {μ : Measure (EuclidCoords ι d)}
    [IsFiniteMeasure μ] (k : ℕ)
    (hm : MemLp (fun z : EuclidCoords ι d => z) (k : ℝ≥0∞) μ) :
    Integrable (fun z : EuclidCoords ι d => (1 + ‖z‖)^k) μ := by
  have hc : MemLp (fun _ : EuclidCoords ι d => (1 : ℝ)) (k : ℝ≥0∞) μ := memLp_const 1
  have hm' := hc.add hm.norm
  have he (z : EuclidCoords ι d) : ‖1 + ‖z‖‖ = 1 + ‖z‖ :=
    Real.norm_of_nonneg (by positivity)
  have hi := hm'.integrable_norm_pow'
  simpa only [Pi.add_apply, he] using hi

private theorem gibbs_norm_pow (hn : EuclidNormalize.Stmt)
    {γ b : ℝ} {W : EuclidCoords ι d → ℝ} (hb : 0 < b)
    (hW : EuclidPotential W γ) (k : ℕ) :
    Integrable (fun z : EuclidCoords ι d => (1 + ‖z‖)^k) (euclidLaw b W) := by
  obtain ⟨_, _, hprob, hmom⟩ := hn d γ b W hb hW
  let _ := hprob
  apply norm_pow_integrable
  apply MemLp.of_eval
  intro c
  have h := hmom (fun z => z c) (Bg.Homotopy.jets_proj c) (k : ℝ≥0)
  rw [ENNReal.coe_natCast] at h
  exact h

private theorem generator_domination {γ b : ℝ} {W : EuclidCoords ι d → ℝ}
    (hn : EuclidNormalize.Stmt) (hb : 0 < b) (hW : EuclidPotential W γ)
    {P : ℝ → EuclidCoords ι d → ℝ} {T : ℝ}
    (hP : ∀ t, 0 ≤ t → Bg.HasPolynomialJets (P t))
    (hjet : ∀ r : ℕ, ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
      ∀ z t, t ∈ Icc 0 T → ‖iteratedFDeriv ℝ r (P t) z‖ ≤ C * (1 + ‖z‖)^k) :
    ∃ B : EuclidCoords ι d → ℝ, Integrable B (euclidLaw b W) ∧
      ∀ z t, t ∈ Icc 0 T → ‖euclidGenerator b W (P t) z‖ ≤ B z := by
  obtain ⟨CW, kW, hCW, hw⟩ := hW.2.1.2 1
  obtain ⟨C1, k1, hC1, h1⟩ := hjet 1
  obtain ⟨C2, k2, hC2, h2⟩ := hjet 2
  let k := kW + k1 + k2
  let C := CW * C1 + ‖b⁻¹‖ * C2
  have hi := gibbs_norm_pow hn hb hW k
  refine ⟨fun z => (Fintype.card (EuclidCoord ι d) : ℝ) * C * (1 + ‖z‖)^k,
    hi.const_mul _, fun z t ht => ?_⟩
  have hz : 1 ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg _)
  unfold euclidGenerator
  calc
    _ ≤ ∑ c, ‖euclidGrad W z c * euclidGrad (P t) z c -
      b⁻¹ * Bg.coordDeriv c (Bg.coordDeriv c (P t)) z‖ := norm_sum_le _ _
    _ ≤ ∑ _c : EuclidCoord ι d, C * (1 + ‖z‖)^k := by
      apply sum_le_sum
      intro c _
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have ha := (grad_le W z c).trans (hw z)
      have hb' := (grad_le (P t) z c).trans (h1 z t ht)
      have hc := (second_le (hP t ht.1) z c).trans (h2 z t ht)
      calc
        _ ≤ (CW * (1 + ‖z‖)^kW) * (C1 * (1 + ‖z‖)^k1) +
          ‖b⁻¹‖ * (C2 * (1 + ‖z‖)^k2) := by gcongr
        _ = CW * C1 * (1 + ‖z‖)^(kW+k1) +
          (‖b⁻¹‖ * C2) * (1 + ‖z‖)^k2 := by rw [pow_add]; ring
        _ ≤ C * (1 + ‖z‖)^k := by
          dsimp [C]
          rw [add_mul]
          gcongr
          · exact Nat.le_add_right _ _
          · exact Nat.le_add_left _ _
    _ = _ := by simp [mul_assoc]

private theorem integral_heat_constant (hn : EuclidNormalize.Stmt) (hi : EuclidIBP.Stmt)
    (he : EuclidHeatEquation.Stmt) {γ b : ℝ} {W f : EuclidCoords ι d → ℝ}
    {N : EuclidNoise ι d} {X : EuclidFlow N} (hb : 0 < b)
    (hN : N.IsBrownian b) (hW : EuclidPotential W γ) (hX : X.IsSolution N W)
    (hf : Bg.HasPolynomialJets f) (T : ℝ) (hT : 0 ≤ T) :
    (∫ z, euclidHeat N X f T z ∂euclidLaw b W) = ∫ z, f z ∂euclidLaw b W := by
  let P := euclidHeat N X f
  let μ := euclidLaw b W
  have _ := (hn d γ b W hb hW).2.2.1
  obtain ⟨hP, hderiv, hjet⟩ := he d γ b W f N X hb hN hW hX hf
  obtain ⟨B, hB, hbound⟩ := generator_domination hn hb hW hP
    (fun r => hjet r T hT)
  have hF u (hu : u ∈ Icc 0 T) : Integrable (P u) μ :=
    ((hn d γ b W hb hW).2.2.2 _ (hP u hu.1) 1).integrable (by simp)
  have hD u (hu : u ∈ Icc 0 T) :
      HasDerivWithinAt (fun t => ∫ z, P t z ∂μ) 0 (Icc 0 T) u := by
    have h := hasDerivWithinAt_integral (convex_Icc 0 T) hu hF
      (fun z t ht => (hderiv z t ht.1).mono (fun _ h => h.1))
      hB (fun z t ht => by rw [norm_neg]; exact hbound z t ht)
    rw [integral_neg, integral_generator_zero hi hb hW (hP u hu.1), neg_zero] at h
    exact h
  have hconst : (∫ z, P T z ∂μ) = ∫ z, P 0 z ∂μ := by
    apply eq_of_norm_sub_le_zero
    simpa using (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
      hD (fun _ _ => norm_zero.le) (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT)
  have hzero : P 0 = f := by
    let _ := N.space
    have _ := hN.1
    funext z
    have hx (ξ : N.Ω) : X ξ z 0 = z := by
      rw [(hX.2 ξ z).2 0 le_rfl, (hN.2.2.1 ξ).2]
      simp
    simp [P, euclidHeat, hx]
  change (∫ z, P T z ∂μ) = _
  rw [hconst, hzero]

omit [DecidableEq ι] in
private theorem jets_of_temperate {f : EuclidCoords ι d → ℝ}
    (hf : Function.HasTemperateGrowth f) : Bg.HasPolynomialJets f := by
  refine ⟨hf.1, fun r => ?_⟩
  obtain ⟨k, C, hb⟩ := hf.2 r
  exact ⟨max C 0, k, le_max_right _ _, fun z =>
    (hb z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩

omit [DecidableEq ι] in
private theorem measure_ext_polynomial_jets {μ ν : Measure (EuclidCoords ι d)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : EuclidCoords ι d → ℝ, Bg.HasPolynomialJets f →
      (∀ z, ‖f z‖ ≤ 1) → (∫ z, f z ∂μ) = ∫ z, f z ∂ν) :
    μ = ν := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_apply, charFunDual_apply]
  let g : EuclidCoords ι d → ℂ := fun z => Complex.exp ((L z : ℂ) * Complex.I)
  have hmeas : Measurable g := by fun_prop
  have hnorm (z : EuclidCoords ι d) : ‖g z‖ = 1 := by
    simp [g, Complex.norm_exp]
  have hm : Integrable g μ :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun z => (hnorm z).le)
  have hn : Integrable g ν :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun z => (hnorm z).le)
  change (∫ z, g z ∂μ) = ∫ z, g z ∂ν
  apply Complex.ext
  · change RCLike.re (∫ z, g z ∂μ) = RCLike.re (∫ z, g z ∂ν)
    rw [← integral_re hm, ← integral_re hn]
    simpa only [g, RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re] using
      h (fun z => Real.cos (L z))
        (jets_of_temperate (Real.hasTemperateGrowth_cos.comp L.hasTemperateGrowth))
        (fun z => Real.abs_cos_le_one _)
  · change RCLike.im (∫ z, g z ∂μ) = RCLike.im (∫ z, g z ∂ν)
    rw [← integral_im hm, ← integral_im hn]
    simpa only [g, RCLike.im_to_complex, Complex.exp_ofReal_mul_I_im] using
      h (fun z => Real.sin (L z))
        (jets_of_temperate (Real.hasTemperateGrowth_sin.comp L.hasTemperateGrowth))
        (fun z => Real.abs_sin_le_one _)

private theorem invariant_core (hn : EuclidNormalize.Stmt) (hi : EuclidIBP.Stmt)
    (he : EuclidHeatEquation.Stmt) : EuclidFlowInvariant.Stmt := by
  intro ι _ _ d γ b W N X hb hN hW hX
  let _ := N.space
  have _ := hN.1
  have _ := (hn d γ b W hb hW).2.2.1
  intro t ht
  let μ := euclidLaw b W
  let g : EuclidCoords ι d × N.Ω → EuclidCoords ι d := fun p => X p.2 p.1 t
  have hg : Measurable g := hX.1.comp ((measurable_snd).prodMk
    (measurable_fst.prodMk measurable_const))
  have _ := Measure.isFiniteMeasure_map (μ.prod N.law) g
  change (μ.prod N.law).map g = μ
  apply measure_ext_polynomial_jets
  intro f hf hbound
  rw [integral_map hg.aemeasurable hf.1.continuous.aestronglyMeasurable]
  have hmeas : Measurable (f ∘ g) := hf.1.continuous.measurable.comp hg
  have hInt : Integrable (f ∘ g) (μ.prod N.law) :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun z => hbound (g z))
  change (∫ x, (f ∘ g) x ∂μ.prod N.law) = _
  rw [integral_prod _ hInt]
  exact integral_heat_constant hn hi he hb hN hW hX hf t ht

end EuclidHeatTools

theorem EuclidFlowInvariant.proof : EuclidFlowInvariant.Stmt :=
  EuclidHeatTools.invariant_core EuclidNormalize.proof EuclidIBP.proof EuclidHeatEquation.proof

end SigmaModel
