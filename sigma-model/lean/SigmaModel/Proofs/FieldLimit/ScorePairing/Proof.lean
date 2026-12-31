module

public import SigmaModel.Proofs.FieldLimit.ScorePairing.Fibre
public import SigmaModel.Proofs.Point.ConditionalWave.Restrictions
public import SigmaModel.Proofs.Bg.Laws.Tower.Tower

/-! # FieldScorePairing (L8051–L8059).

Pair the normalized difference of fields against each conditional unit-energy test.
The weak identity accounts for the transport error, and the exterior Lᵖ norm gives
the stated estimate.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldScorePairingAux

open FormCalc

variable {n R : ℕ} [NeZero R] {β r c : ℝ} {Q : Finset (Site R R)}
local notation "Ω" => Config (Site R R) n

private theorem gradient_memLp (hn : 0 < n) (η : Ω)
    (F : (Site R R → Amb n) → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    MemLp (fun q => arr (boxArr Q (fieldGradient F) η q)) 2 (condLaw β Q η) := by
  let := isProbabilityMeasure_condLaw hn β Q η
  apply MemLp.of_eval_piLp
  intro I
  have hc : Continuous (fun q : Ω => fieldGradient F q
      (fun k => ((I k).1.val, (I k).2))) := by
    exact Bg.Codifferential.continuous_frameDeriv hF ((I 0).1.val, (I 0).2)
  simpa [arr, boxArr, Function.comp_def] using
    (hc.comp (continuous_glue Q η)).memLp_of_hasCompactSupport
      (p := 2) (μ := condLaw β Q η) (HasCompactSupport.of_compactSpace _)

private theorem array_memLp (η : Ω) (U : Ω → Site R R → Amb n)
    (hU : MemLp (fun q => U (glue Q q η)) 2 (condLaw β Q η)) :
    MemLp (fun q => arr (boxArr Q (fun q => oneArr (fun x j => U q x j)) η q))
      2 (condLaw β Q η) := by
  apply MemLp.of_eval_piLp
  intro I
  simpa [arr, boxArr, oneArr] using
    (memLp_piLp_iff.mp ((memLp_pi_iff.mp hU) (I 0).1.val)) (I 0).2

private theorem test_energy_bounds {ι : Type} [Fintype ι] {ν : Measure (Config ι n)}
    (hT : 0 < pointTime β r) (G : Fin 1 → LocalFun ι n)
    (hG : pointTestEnergy ν β r G ≤ 1) :
    (∫ q, ‖(G 0).val q‖ ^ 2 ∂ν) ≤ 1 ∧
      (pointTime β r).sqrt * (∫ q, ∑ x, ‖(G 0).grad q x‖ ^ 2 ∂ν).sqrt ≤ 1 := by
  let a := ∫ q, ‖(G 0).val q‖ ^ 2 ∂ν
  let b := ∫ q, ∑ x, ‖(G 0).grad q x‖ ^ 2 ∂ν
  have ha : 0 ≤ a := integral_nonneg fun _ => sq_nonneg _
  have hb : 0 ≤ b := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hab : a + pointTime β r * b ≤ 1 := by
    simpa [pointTestEnergy, pointTime, a, b] using hG
  constructor
  · linarith [mul_nonneg hT.le hb]
  · change (pointTime β r).sqrt * b.sqrt ≤ 1
    rw [← Real.sqrt_mul hT.le]
    exact Real.sqrt_le_one.mpr (by linarith)

private theorem fibre_test (hn : 0 < n) (hT : 0 < pointTime β r)
    (hc : 0 ≤ c) (η : Ω) (F : (Site R R → Amb n) → ℝ)
    (AF S E : Ω → ℝ) (U : Ω → Site R R → Amb n)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hAF : MemLp (fun q => AF (glue Q q η)) 2 (condLaw β Q η))
    (hS : MemLp (fun q => S (glue Q q η)) 2 (condLaw β Q η))
    (hE : MemLp (fun q => E (glue Q q η)) 2 (condLaw β Q η))
    (hU : MemLp (fun q => U (glue Q q η)) 2 (condLaw β Q η))
    (G : Fin 1 → LocalFun Q n) (hG : pointTestEnergy (condLaw β Q η) β r G ≤ 1)
    (hw : let ν := condLaw β Q η
      (∫ q, (S (glue Q q η) : ℂ) * (G 0).val q ∂ν) =
        (∫ q, ∑ x : Q, ∑ j, (U (glue Q q η) x j : ℂ) * (G 0).grad q x j ∂ν) -
        ∫ q, (E (glue Q q η) : ℂ) * (G 0).val q ∂ν)
    (hf : let ν := condLaw β Q η
      (∫ q, (AF (glue Q q η) : ℂ) * (G 0).val q ∂ν) =
        (pointTime β r : ℂ) * ∫ q, ∑ x : Q, ∑ j,
          (fieldGradient F (glue Q q η) (fun _ => (x, j)) : ℂ) * (G 0).grad q x j ∂ν) :
    pointTestPairing (condLaw β Q η)
      (fun q => WithLp.toLp 2 (fun _ : Fin 1 =>
        ((AF (glue Q q η) - (pointTime β r).sqrt * c * S (glue Q q η) : ℝ) : ℂ))) G ≤
      ENNReal.ofReal (‖(pointTime β r).sqrt • boxCls β Q (fieldGradient F) η -
        c • pointProjection β Q (fun q => oneArr (fun x j => U q x j)) η‖ +
        (pointTime β r).sqrt * c *
          (eLpNorm (fun q => E (glue Q q η)) 2 (condLaw β Q η)).toReal) := by
  let ν := condLaw β Q η
  let : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw hn β Q η
  let a := (pointTime β r).sqrt
  let A := boxArr Q (fieldGradient F) η
  let B := boxArr Q (fun q => oneArr (fun x j => U q x j)) η
  let J (W : Config Q n → Idx Q n 1 → ℝ) :=
    ∫ q, ∑ x : Q, ∑ j, (W q (fun _ => (x,j)) : ℂ) * (G 0).grad q x j ∂ν
  let d := ‖a • boxCls β Q (fieldGradient F) η -
    c • pointProjection β Q (fun q => oneArr (fun x j => U q x j)) η‖
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = pointTime β r := Real.sq_sqrt hT.le
  obtain ⟨hval, hgrad⟩ := test_energy_bounds hT G hG
  have hp : ‖(a : ℂ) * J A - (c : ℂ) * J B‖ ≤
      d * (∫ q, ∑ x, ‖(G 0).grad q x‖ ^ 2 ∂ν).sqrt :=
    scaled_gradient_pairing A B (gradient_memLp hn η F hF) (array_memLp η U hU) a c (G 0)
  have hd : ‖(a : ℂ) * ((a : ℂ) * J A - (c : ℂ) * J B)‖ ≤ d := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha]
    calc
      _ ≤ a * (d * (∫ q, ∑ x, ‖(G 0).grad q x‖ ^ 2 ∂ν).sqrt) :=
        mul_le_mul_of_nonneg_left hp ha
      _ = d * (a * (∫ q, ∑ x, ‖(G 0).grad q x‖ ^ 2 ∂ν).sqrt) := by ring
      _ ≤ d := mul_le_of_le_one_right (norm_nonneg _) hgrad
  have herr := scalar_pairing _ hE (G 0) hval
  have hGm : MemLp (G 0).val 2 ν :=
    (PointDual.continuous_val (G 0)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hAFi := hAF.ofReal (K := ℂ) |>.integrable_mul hGm
  have hSi := hS.ofReal (K := ℂ) |>.integrable_mul hGm
  change (∫ q, (AF (glue Q q η) : ℂ) * (G 0).val q ∂ν) =
    (pointTime β r : ℂ) * J A at hf
  change (∫ q, (S (glue Q q η) : ℂ) * (G 0).val q ∂ν) =
    J B - ∫ q, (E (glue Q q η) : ℂ) * (G 0).val q ∂ν at hw
  unfold pointTestPairing
  simp only [Fin.sum_univ_one, Complex.star_def, Complex.conj_ofReal]
  change ENNReal.ofReal ‖∫ q, ((AF (glue Q q η) - a * c * S (glue Q q η) : ℝ) : ℂ) *
      (G 0).val q ∂ν‖ ≤ _
  have heq : (∫ q, ((AF (glue Q q η) - a * c * S (glue Q q η) : ℝ) : ℂ) *
      (G 0).val q ∂ν) =
      (a : ℂ) * ((a : ℂ) * J A - (c : ℂ) * J B) +
        ((a * c : ℝ) : ℂ) * ∫ q, (E (glue Q q η) : ℂ) * (G 0).val q ∂ν := by
    have he : (fun q : Config Q n =>
        ((AF (glue Q q η) - a * c * S (glue Q q η) : ℝ) : ℂ) * (G 0).val q) =
        fun q => (AF (glue Q q η) : ℂ) * (G 0).val q -
          ((a * c : ℝ) : ℂ) * ((S (glue Q q η) : ℂ) * (G 0).val q) := by
      funext q
      push_cast
      ring
    rw [he]
    calc
      _ = (∫ q, (AF (glue Q q η) : ℂ) * (G 0).val q ∂ν) -
          ∫ q, ((a * c : ℝ) : ℂ) * ((S (glue Q q η) : ℂ) * (G 0).val q) ∂ν :=
        integral_sub hAFi (hSi.const_mul _)
      _ = _ := by
        rw [integral_const_mul, hf, hw, ← ha2, Complex.ofReal_pow, Complex.ofReal_mul]
        ring
  rw [heq]
  apply ENNReal.ofReal_le_ofReal
  refine (norm_add_le _ _).trans (add_le_add hd ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg ha hc)]
  exact mul_le_mul_of_nonneg_left herr (mul_nonneg ha hc)

end SigmaModel.FieldScorePairingAux

namespace SigmaModel

open FormCalc FieldScorePairingAux

theorem FieldScorePairing.proof : FieldScorePairing.Stmt := by
  intro n R _ hn _ β r p c hβ hr hp hc μ T Q F AF S E U hF hAF hS hE hU
    hAFL hSL hEL hUL hw hf D d e hd he hD hErr
  have hn' : 0 < n := by omega
  have hT : 0 < pointTime β r := by unfold pointTime; positivity
  have hinv := (Bg.TorusDisintegration.proof n hn' β R R).2 Q
  have hAF' := ConditionalWave.ae_memLp_glue hn' Q hinv AF hAF hAFL
  have hS' := ConditionalWave.ae_memLp_glue hn' Q hinv S hS hSL
  have hE' := ConditionalWave.ae_memLp_glue hn' Q hinv E hE hEL
  have hU' := ConditionalWave.ae_memLp_glue hn' Q hinv U hU hUL
  let v (q : Config (Site R R) n) : EuclideanSpace ℂ (Fin 1) :=
    WithLp.toLp 2 fun _ => ((AF q - T.sqrt * c * S q : ℝ) : ℂ)
  let E₂ := fun η => (eLpNorm (fun q => E (glue Q q η)) 2 (condLaw β Q η)).toReal
  have hpoint : ∀ᵐ η ∂μ, pointDual β r Q v η ≤
      ENNReal.ofReal (D η + T.sqrt * c * E₂ η) := by
    filter_upwards [hAF', hS', hE', hU', hw, hf] with η hAFη hSη hEη hUη hwη hfη
    classical
    unfold pointDual
    dsimp only
    split_ifs
    · apply iSup_le
      intro G
      apply iSup_le
      intro hG
      exact fibre_test hn' hT hc η F AF S E U hF hAFη hSη hEη hUη G hG
        (hwη (G 0)) (hfη (G 0))
    · exact zero_le
  have hv : Measurable v := (PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun _ => Complex.continuous_ofReal.measurable.comp
      (hAF.sub (measurable_const.mul hS)))
  obtain ⟨_, _, hdual⟩ := PointDual.proof n R R hn' (Fin 1) β r hβ hr Q
  have hm := (hdual v hv).1.aestronglyMeasurable (μ := μ)
  have ha : 0 ≤ T.sqrt * c := mul_nonneg (Real.sqrt_nonneg _) hc
  have hp' : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr (by linarith)
  change eLpNorm (pointDual β r Q v) (ENNReal.ofReal p) μ ≤ _
  calc
    _ ≤ eLpNorm (D + (T.sqrt * c) • E₂) (ENNReal.ofReal p) μ := by
      apply eLpNorm_mono_enorm_ae hm
      filter_upwards [hpoint] with η hη
      change pointDual β r Q v η ≤ ‖D η + T.sqrt * c * E₂ η‖ₑ
      rw [Real.enorm_eq_ofReal (add_nonneg (norm_nonneg _) (mul_nonneg ha
        ENNReal.toReal_nonneg))]
      exact hη
    _ ≤ eLpNorm D (ENNReal.ofReal p) μ +
        eLpNorm ((T.sqrt * c) • E₂) (ENNReal.ofReal p) μ := eLpNorm_add_le hp'
    _ ≤ ENNReal.ofReal d + ENNReal.ofReal (T.sqrt * c) * ENNReal.ofReal e := by
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal ha]
      gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_add hd (mul_nonneg ha he)]

end SigmaModel
