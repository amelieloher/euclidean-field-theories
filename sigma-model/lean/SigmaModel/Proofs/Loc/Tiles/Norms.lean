module

public import SigmaModel.Proofs.Loc.Tiles.Torus
import Mathlib.Analysis.MeanInequalities

/-! The four-copy estimate and the tile norms in `LocTileMoment` (L3235–L3239). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LocTileProof

variable {W n : ℕ} [NeZero W]

/-- The tile (L^4) norm on the reference square. -/
@[expose] noncomputable def tileNorm (β : ℝ) (F : LocTileTest W n) : ℝ :=
  (eLpNorm (fun q => F (locTileView W 0 false false q)) 4 (torusLaw β (2 * W) (2 * W) n)).toReal

private theorem norm_fourth (β : ℝ) {F : LocTileTest W n} (hF : F.IsAdmissible) :
    (tileNorm β F) ^ 4 = ∫ q, (F (locTileView W 0 false false q)) ^ 4
      ∂torusLaw β (2 * W) (2 * W) n := by
  let μ := torusLaw β (2 * W) (2 * W) n
  let f (q : Config (Site (2 * W) (2 * W)) n) := F (locTileView W 0 false false q)
  have hm : Measurable f := hF.1.comp (measurable_tileView 0 false false)
  have h₀ (q) : 0 ≤ f q := (hF.2.choose_spec _).1
  have hp := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (p := 4)
    (by norm_num) hm.aestronglyMeasurable
  have he4 (x : ℝ≥0∞) : x ^ (4 : ℝ) = x ^ (4 : ℕ) := ENNReal.rpow_natCast x 4
  have hp' : eLpNorm f 4 μ ^ (4 : ℕ) = ∫⁻ q, ‖f q‖ₑ ^ (4 : ℕ) ∂μ := by
    simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, he4] using hp
  have he (q) : ‖f q‖ₑ ^ (4 : ℕ) = ENNReal.ofReal (f q ^ 4) := by
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (h₀ q), ENNReal.ofReal_pow (h₀ q)]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun q => pow_nonneg (h₀ q) 4)
    (hm.pow_const 4).aestronglyMeasurable]
  unfold tileNorm
  rw [← ENNReal.toReal_pow]
  exact congrArg ENNReal.toReal (by simpa only [he] using hp')

theorem tileNorm_flip (hn : 0 < n) (β : ℝ) {F : LocTileTest W n} (hF : F.IsAdmissible)
    (s r : Bool) : tileNorm β (F ∘ tileFlip s r) = tileNorm β F := by
  have hG : LocTileTest.IsAdmissible (F ∘ tileFlip s r) := by
    refine ⟨hF.1.comp (measurable_tileFlip s r), ?_⟩
    obtain ⟨C, hC⟩ := hF.2
    exact ⟨C, fun q => hC _⟩
  apply (pow_left_inj₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg (by decide : 4 ≠ 0)).mp
  change tileNorm β (F ∘ tileFlip s r) ^ 4 = tileNorm β F ^ 4
  rw [norm_fourth β hG, norm_fourth β hF]
  let g (q : Config (Fin W × Fin W) n) := ENNReal.ofReal (F q ^ 4)
  have hg : Measurable g := (hF.1.pow_const 4).ennreal_ofReal
  simp only [Function.comp_apply, tileFlip_view]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun q => pow_nonneg (hF.2.choose_spec _).1 4)
      ((hF.1.comp (measurable_tileView 0 s r)).pow_const 4).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun q => pow_nonneg (hF.2.choose_spec _).1 4)
      ((hF.1.comp (measurable_tileView 0 false false)).pow_const 4).aestronglyMeasurable]
  exact congrArg ENNReal.toReal (lintegral_tileView hn β 0 s r g hg)

private theorem four_product_le_average (f : Site 2 2 → ℝ) (hf : ∀ z, 0 ≤ f z) :
    (∏ z, f z) ≤ (∑ z, f z ^ 4) / 4 := by
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Site 2 2 => 1 / 4)
    (fun z => f z ^ 4) (fun _ _ => by norm_num) (by norm_num [Fintype.card_prod]) (fun z _ =>
      pow_nonneg (hf z) 4)
  have hp (z) : (f z ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = f z := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hf z)]
    norm_num
  simp_rw [hp, one_div, mul_comm (4 : ℝ)⁻¹] at h
  simpa only [div_eq_mul_inv, Finset.sum_mul] using h

theorem four_mirror_bound (hn : 0 < n) (β : ℝ) {F : LocTileTest W n} (hF : F.IsAdmissible) :
    (∫ q, ∏ z : Site 2 2, F (locMirrorTile (a := 1) (b := 1) W 0 z q)
      ∂torusLaw β (2 * W) (2 * W) n) ≤
      (tileNorm β F) ^ 4 := by
  let μ := torusLaw β (2 * W) (2 * W) n
  let f (z : Site 2 2) (q : Config (Site (2 * W) (2 * W)) n) :=
    F (locMirrorTile (a := 1) (b := 1) W 0 z q)
  let g (q : Config (Fin W × Fin W) n) := ENNReal.ofReal (F q ^ 4)
  obtain ⟨C, hC⟩ := hF.2
  have hm (z) : Measurable (f z) := hF.1.comp (measurable_mirrorTile (a := 1) (b := 1) 0 z)
  have h₀ (z q) : 0 ≤ f z q := (hC _).1
  have hpow (z : Site 2 2) : Integrable (fun q => f z q ^ 4) μ :=
    Integrable.of_bound ((hm z).pow_const 4).aestronglyMeasurable (C ^ 4)
      (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (h₀ z q) 4)]
        exact pow_le_pow_left₀ (h₀ z q) (hC _).2 4)
  have hs (z : Site 2 2) : (∫ q, f z q ^ 4 ∂μ) = (tileNorm β F) ^ 4 := by
    rw [norm_fourth β hF,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun q => pow_nonneg (h₀ z q) 4)
        ((hm z).pow_const 4).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun q => pow_nonneg (hC _).1 4)
        ((hF.1.comp (measurable_tileView 0 false false)).pow_const 4).aestronglyMeasurable]
    exact congrArg ENNReal.toReal
      (lintegral_tileView hn β _ _ _ g (hF.1.pow_const 4).ennreal_ofReal)
  calc
    _ ≤ ∫ q, (∑ z, f z q ^ 4) / 4 ∂μ := by
      apply integral_mono_of_nonneg
      · exact ae_of_all _ fun q => Finset.prod_nonneg fun z _ => h₀ z q
      · exact (integrable_finsetSum _ fun z _ => hpow z).div_const 4
      · exact ae_of_all _ fun q => four_product_le_average (fun z => f z q) (fun z => h₀ z q)
    _ = _ := by
      rw [integral_div, integral_finsetSum _ (fun z _ => hpow z)]
      simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card,
        Nat.reduceMul, nsmul_eq_mul, Nat.cast_ofNat]
      ring

end SigmaModel.LocTileProof
