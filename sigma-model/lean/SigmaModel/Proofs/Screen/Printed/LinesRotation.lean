module

public import SigmaModel.Proofs.Screen.Printed.LinesScore
public import SigmaModel.Proofs.Screen.GridRotation.Proof
import all SigmaModel.Proofs.Screen.GridRotation.Proof

/-!
# Grid rotations for grid lines in a square (l.scr.grid, L6083-L6093, L6114-L6120)

The argument of `ScreenGridRotation.proof_of`, which uses the grid only as a subset of the square.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.ScreenPrintedLines

open Bg FormCalc ScreenGridRotation

noncomputable section

variable {n t w : ℕ}

private theorem lines_continuous_restrict (G : Finset (Site t w)) :
    Continuous (G.restrict : Config (Site t w) n → Config G n) :=
  continuous_pi fun x => continuous_apply x.val

private theorem lines_continuous_test {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem lines_profile_bound (S : ℕ) (Kmot : ℝ) (hKmot : 0 ≤ Kmot)
    (X : Finset (Site t w)) (V : Site t w → SpinMap n)
    (hboundary : ∀ x ∈ screenInnerBoundary X, V x = 0)
    (hinc : ∀ x ∈ X, ∀ y ∈ X, siteDist x y = 1 → ‖V x - V y‖ ≤ Kmot / S)
    (p : Fin n × Fin n) :
    let f := fun x => spinMatrix (V x) p.1 p.2 / (Kmot + 1)
    (∀ x ∈ screenInnerBoundary X, f x = 0) ∧
    (∀ x ∈ X, ∀ y ∈ X, siteDist x y = 1 → |f x - f y| ≤ (S : ℝ)⁻¹) := by
  intro f
  have hκ : 0 < Kmot + 1 := by linarith
  constructor
  · intro x hx
    simp [f, hboundary x hx, spinMatrix]
  · intro x hx y hy hxy
    change |spinMatrix (V x) p.1 p.2 / (Kmot + 1) -
      spinMatrix (V y) p.1 p.2 / (Kmot + 1)| ≤ _
    rw [← sub_div, abs_div, abs_of_pos hκ, ← spinMatrix_sub]
    calc
      _ ≤ ‖V x - V y‖ / (Kmot + 1) :=
        div_le_div_of_nonneg_right (spinMatrix_entry_le _ _ _) hκ.le
      _ ≤ (Kmot / S) / (Kmot + 1) :=
        div_le_div_of_nonneg_right (hinc x hx y hy hxy) hκ.le
      _ ≤ (S : ℝ)⁻¹ := by
        rw [div_le_iff₀ hκ, div_eq_mul_inv, mul_comm ((S : ℝ)⁻¹)]
        exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (by positivity))

private theorem lines_scoreSlope_energy (hn : 3 ≤ n) (β : ℝ) {X G : Finset (Site t w)}
    (hG : G ⊆ X) (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hμ : μ.bind (condUpdate β X) = μ) (R : ℝ → G → Amb n ≃ₗᵢ[ℝ] Amb n)
    (A : X → SpinMap n) (τ : ℝ) (B : ℝ)
    (hB : ∀ p ∈ planes n, (∫ q, meanScore β X G (exteriorField X q)
      (ambientConfig (G.restrict q)) (planeGen p.1 p.2)
      (fun x => spinMatrix (A x) p.1 p.2) ^ 2 ∂μ) ≤ B) :
    (∫ z, scoreSlope β X G R A τ z ^ 2 ∂μ.prod (productUnif G n)) ≤
      ((planes n).card : ℝ) ^ 2 * B := by
  classical
  have hn' : 0 < n := by omega
  let := isProbabilityMeasure_sphUnif hn'
  let : IsProbabilityMeasure (productUnif G n) := by unfold productUnif; infer_instance
  let J (p : Fin n × Fin n) (z : (X → Amb n) × (G → Amb n)) :=
    meanScore β X G z.1 z.2 (planeGen p.1 p.2) (fun x => spinMatrix (A x) p.1 p.2)
  let H (z : (X → Amb n) × (G → Amb n)) := (∑ p ∈ planes n, J p z) ^ 2 / 4
  have hJ (p : Fin n × Fin n) : Continuous (J p) := continuous_meanScore hn' β X G _ _
  have hH : Continuous H :=
    ((continuous_finsetSum _ fun p _ => hJ p).pow 2).div_const 4
  have he (z : GridSample n t w G) :
      scoreSlope β X G R A τ z ^ 2 =
        density β X G (exteriorField X z.1) (fun x => R τ x (z.2 x : Amb n)) *
          H (exteriorField X z.1, fun x => R τ x (z.2 x : Amb n)) := by
    unfold scoreSlope rootPath H J
    rw [mul_pow, div_pow, neg_sq, Real.sq_sqrt (density_pos hn' β X G _ _).le]
    ring
  simp_rw [he]
  rw [averaged_grid_rotated hn β hG μ hμ (R τ) H hH]
  let g (q : Config (Site t w) n) := (exteriorField X q, ambientConfig (G.restrict q))
  have hg : Continuous g := (continuous_exteriorField X).prodMk
    (continuous_ambient.comp (lines_continuous_restrict G))
  have hj (p : Fin n × Fin n) : Continuous (fun q => J p (g q) ^ 2) :=
    ((hJ p).comp hg).pow 2
  change (∫ q, H (g q) ∂μ) ≤ _
  calc
    _ ≤ ∫ q, ((planes n).card : ℝ) * ∑ p ∈ planes n, J p (g q) ^ 2 ∂μ := by
      apply integral_mono (lines_continuous_test μ (hH.comp hg))
        (lines_continuous_test μ (continuous_const.mul (continuous_finsetSum _ fun p _ => hj p)))
      intro q
      unfold H
      exact (div_le_self (sq_nonneg _) (by norm_num)).trans sq_sum_le_card_mul_sum_sq
    _ = ((planes n).card : ℝ) * ∑ p ∈ planes n, ∫ q, J p (g q) ^ 2 ∂μ := by
      rw [integral_const_mul, integral_finsetSum _ (fun p _ => lines_continuous_test μ (hj p))]
    _ ≤ ((planes n).card : ℝ) * ∑ _p ∈ planes n, B :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p hp => hB p hp)) (by positivity)
    _ = _ := by simp; ring

private theorem lines_logRatio_hellinger {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε)
    (h : ε < |Real.log b - Real.log a|) :
    (1 - Real.exp (-ε / 2)) ^ 2 * a ≤ (Real.sqrt b - Real.sqrt a) ^ 2 := by
  let δ := 1 - Real.exp (-ε / 2)
  have hδ : 0 < δ := by
    have := Real.exp_lt_one_iff.mpr (show -ε / 2 < 0 by linarith)
    dsimp [δ]; linarith
  have hA := Real.sqrt_pos.2 ha
  have hB := Real.sqrt_pos.2 hb
  have hexp := Real.exp_pos (-ε / 2)
  have hsmall : Real.exp (-ε / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have he : δ * Real.sqrt a ≤ |Real.sqrt b - Real.sqrt a| := by
    by_cases hsign : 0 ≤ Real.log b - Real.log a
    · rw [abs_of_nonneg hsign] at h
      have hl : Real.log (Real.sqrt a) < -ε / 2 + Real.log (Real.sqrt b) := by
        rw [Real.log_sqrt ha.le, Real.log_sqrt hb.le]
        linarith
      have hh := Real.exp_lt_exp.mpr hl
      rw [Real.exp_log hA, Real.exp_add, Real.exp_log hB] at hh
      have hab : Real.sqrt a ≤ Real.sqrt b :=
        hh.le.trans (mul_le_of_le_one_left hB.le hsmall.le)
      calc
        _ ≤ δ * Real.sqrt b := mul_le_mul_of_nonneg_left hab hδ.le
        _ ≤ _ := by
          rw [abs_of_nonneg (sub_nonneg.mpr hab)]
          unfold δ
          linarith
    · rw [abs_of_neg (lt_of_not_ge hsign)] at h
      have hl : Real.log (Real.sqrt b) < -ε / 2 + Real.log (Real.sqrt a) := by
        rw [Real.log_sqrt ha.le, Real.log_sqrt hb.le]
        linarith
      have hh := Real.exp_lt_exp.mpr hl
      rw [Real.exp_log hB, Real.exp_add, Real.exp_log hA] at hh
      have hba : Real.sqrt b ≤ Real.sqrt a :=
        hh.le.trans (mul_le_of_le_one_left hA.le hsmall.le)
      rw [abs_of_nonpos (sub_nonpos.mpr hba)]
      unfold δ
      linarith
  have hh := (sq_le_sq₀ (mul_nonneg hδ.le hA.le) (abs_nonneg _)).mpr he
  rw [mul_pow, Real.sq_sqrt ha.le, sq_abs] at hh
  exact hh

private theorem lines_probability_bound (hn : 3 ≤ n) (β ε : ℝ) (hε : 0 < ε)
    {X G : Finset (Site t w)} (hG : G ⊆ X)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hμ : μ.bind (condUpdate β X) = μ) (R : ℝ → G → Amb n ≃ₗᵢ[ℝ] Amb n)
    (hR0 : ∀ x, R 0 x = LinearIsometryEquiv.refl ℝ _)
    (D : ℝ)
    (hD : (∫ z, (rootPath β X G R 1 z - rootPath β X G R 0 z) ^ 2
      ∂μ.prod (productUnif G n)) ≤ D) :
    let A := {q : Config (Site t w) n |
      ε < |Real.log (screenGridDensity β X G q (siteRot (R 1) (G.restrict q))) -
        Real.log (screenGridDensity β X G q (G.restrict q))|}
    MeasurableSet A ∧ μ A ≤ ENNReal.ofReal (D / (1 - Real.exp (-ε / 2)) ^ 2) := by
  intro A
  have hn' : 0 < n := by omega
  let P (z : (X → Amb n) × (G → Amb n)) := density β X G z.1 z.2
  let Q (z : (X → Amb n) × (G → Amb n)) :=
    density β X G z.1 (fun x => R 1 x (z.2 x))
  let H (z : (X → Amb n) × (G → Amb n)) := (Real.sqrt (Q z) - Real.sqrt (P z)) ^ 2 / P z
  have hP : Continuous P := (density_smooth hn' β X G).continuous
  have hPpos (z : (X → Amb n) × (G → Amb n)) : 0 < P z := density_pos hn' β X G _ _
  have hQpos (z : (X → Amb n) × (G → Amb n)) : 0 < Q z := density_pos hn' β X G _ _
  have hQ : Continuous Q := hP.comp
    (continuous_fst.prodMk (continuous_pi fun x =>
      (R 1 x).continuous.comp ((continuous_apply x).comp continuous_snd)))
  have hH : Continuous H := (((Real.continuous_sqrt.comp hQ).sub
    (Real.continuous_sqrt.comp hP)).pow 2).div hP (fun z => (hPpos z).ne')
  let g (q : Config (Site t w) n) := (exteriorField X q, ambientConfig (G.restrict q))
  have hg : Continuous g := (continuous_exteriorField X).prodMk
    (continuous_ambient.comp (lines_continuous_restrict G))
  have hAeq : A = {q | ε < |Real.log (Q (g q)) - Real.log (P (g q))|} := by
    ext q
    change (ε < |Real.log (screenGridDensity β X G q (siteRot (R 1) (G.restrict q))) -
      Real.log (screenGridDensity β X G q (G.restrict q))|) ↔ _
    rw [density_eq hn' β hG, density_eq hn' β hG]
    rfl
  have hA : MeasurableSet A := by
    rw [hAeq]
    have hlogQ := hQ.log (fun z => (hQpos z).ne')
    have hlogP := hP.log (fun z => (hPpos z).ne')
    exact measurableSet_lt measurable_const
      (((hlogQ.comp hg).sub (hlogP.comp hg)).abs.measurable)
  have hη : (∫ q, H (g q) ∂μ) ≤ D := by
    rw [← averaged_grid hn β hG μ hμ H hH]
    apply le_trans _ hD
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [] with z
    have hp := hPpos (exteriorField X z.1, ambientConfig z.2)
    change P (exteriorField X z.1, ambientConfig z.2) *
      H (exteriorField X z.1, ambientConfig z.2) = _
    unfold H
    rw [mul_div_cancel₀ _ hp.ne']
    have he : (fun x : G => R 0 x (z.2 x : Amb n)) = ambientConfig z.2 := by
      funext x
      rw [hR0 x]
      rfl
    unfold rootPath
    rw [he]
    rfl
  let c := (1 - Real.exp (-ε / 2)) ^ 2
  have hc : 0 < c := by
    have h := Real.exp_lt_one_iff.mpr (show -ε / 2 < 0 by linarith)
    unfold c
    positivity
  have hpt (q : Config (Site t w) n) :
      A.indicator (fun _ => (1 : ℝ)) q ≤ H (g q) / c := by
    by_cases hq : q ∈ A
    · rw [Set.indicator_of_mem hq]
      rw [hAeq] at hq
      have h := lines_logRatio_hellinger (hPpos (g q)) (hQpos (g q)) hε hq
      rw [le_div_iff₀ hc, one_mul]
      unfold H
      exact (le_div_iff₀ (hPpos (g q))).mpr h
    · rw [Set.indicator_of_notMem hq]
      exact div_nonneg (div_nonneg (sq_nonneg _) (hPpos (g q)).le) hc.le
  have hi : Integrable (fun q => H (g q) / c) μ :=
    lines_continuous_test μ ((hH.comp hg).div_const c)
  have hi' : Integrable (A.indicator (fun _ : Config (Site t w) n => (1 : ℝ))) μ :=
    (integrable_const 1).indicator hA
  have h := integral_mono hi' hi hpt
  change (∫ q, A.indicator (fun _ => (1 : ℝ)) q ∂μ) ≤ _ at h
  rw [show (fun q => A.indicator (fun _ => (1 : ℝ)) q) = A.indicator 1 from rfl,
    integral_indicator_one hA, integral_div] at h
  refine ⟨hA, ?_⟩
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ A)]
  exact ENNReal.ofReal_le_ofReal (h.trans (div_le_div_of_nonneg_right hη hc.le))

end

end SigmaModel.ScreenPrintedLines

namespace SigmaModel

open Bg ScreenGridRotation ScreenPrintedLines

theorem ScreenGridTorusRotation.proof : ScreenGridTorusRotation.Stmt := by
  intro n L hn hL K Kmot ε hK hKmot hε
  obtain ⟨C, hC, hScore⟩ := ScreenGridTorusScore.proof n L hn hL K hK
  let κ := Kmot + 1
  let c := (1 - Real.exp (-ε / 2)) ^ 2
  have hκ : 0 < κ := by dsimp [κ]; linarith
  have hc : 0 < c := by
    have h := Real.exp_lt_one_iff.mpr (show -ε / 2 < 0 by linarith)
    unfold c
    positivity
  let C' := ((planes n).card : ℝ) ^ 2 * κ ^ 2 * C / c + 1
  refine ⟨C', by unfold C'; positivity, ?_⟩
  intro β B J hData t w k r₀ S hBox a gr gs X G R V hR0 hcont hderiv hskew hboundary hinc
    μ _ hμ M hM
  have hn' : 0 < n := by omega
  have hr₀ : 0 < r₀ := Nat.pow_pos (by omega)
  have hS : 0 < S := Nat.mul_pos (Nat.pow_pos (by omega)) hr₀
  have hratio : 1 ≤ (S : ℝ) / r₀ := by
    rw [le_div_iff₀ (by exact_mod_cast hr₀), one_mul]
    have h : r₀ ≤ S := by
      change r₀ ≤ L ^ k * r₀
      have hp : 1 ≤ L ^ k := Nat.pow_pos (by omega)
      simpa only [one_mul] using Nat.mul_le_mul_right r₀ hp
    exact_mod_cast h
  let d := 1 + Real.log ((S : ℝ) / r₀)
  have hd : 0 < d := by dsimp [d]; linarith [Real.log_nonneg hratio]
  have hG : G ⊆ X := Finset.filter_subset _ _
  let R' (τ : ℝ) (x : G) := R τ x
  let V' (τ : ℝ) (x : X) := V τ x
  let D := ((planes n).card : ℝ) ^ 2 * (κ ^ 2 * C * M.toReal / d)
  have hD : 0 ≤ D := by unfold D; positivity
  let := isProbabilityMeasure_sphUnif hn'
  let : IsProbabilityMeasure (productUnif G n) := by unfold productUnif; infer_instance
  obtain ⟨breaks, hderiv⟩ := hderiv
  have hSlope (τ : ℝ) (hτ : τ ∈ Set.Ioo 0 1) :
      (∫ z, scoreSlope β X G R' (V' τ) τ z ^ 2 ∂μ.prod (productUnif G n)) ≤ D := by
    apply lines_scoreSlope_energy hn β hG μ hμ R' (V' τ) τ (κ ^ 2 * C * M.toReal / d)
    intro p hp
    let f (x : Site t w) := spinMatrix (V τ x) p.1 p.2 / κ
    obtain ⟨hfbd, hfinc⟩ := lines_profile_bound S Kmot hKmot X (V τ)
      (hboundary τ hτ) (hinc τ hτ) p
    have hb := hScore β B J hData t w k hBox a gr gs f hfbd hfinc p hp μ hμ hM
    have hfEq : (fun x : X => κ * f x) = fun x : X => spinMatrix (V' τ x) p.1 p.2 := by
      funext x
      dsimp [f, V']
      field_simp [hκ.ne']
    have he (q : Config (Site t w) n) :
        meanScore β X G (exteriorField X q) (ambientConfig (G.restrict q)) (planeGen p.1 p.2)
          (fun x => spinMatrix (V' τ x) p.1 p.2) ^ 2 =
        κ ^ 2 * (∫ r, screenBoxScore β X (planeGen p.1 p.2) f (glue (X \ G) r q)
          ∂condLaw β (X \ G) q) ^ 2 := by
      rw [← hfEq, meanScore_scale_at hn' β κ hG q (planeGen p.1 p.2) f, mul_pow]
    simp_rw [he, integral_const_mul]
    calc
      _ ≤ κ ^ 2 * (C * M.toReal / d) := mul_le_mul_of_nonneg_left hb.2 (sq_nonneg κ)
      _ = _ := by ring
  have hHell := hellinger_path hn' β hG (μ.prod (productUnif G n)) R' V' breaks
    (fun x => hcont x x.property)
    (fun τ hτ x => hskew τ hτ x x.property)
    (fun τ hτ hb x => hderiv τ hτ hb x x.property)
    hD (fun τ hτ _ => hSlope τ hτ)
  obtain ⟨hA, hprob⟩ := lines_probability_bound hn β ε hε hG μ hμ R'
    (fun x => hR0 x x.property) D hHell
  refine ⟨hA, hprob.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  change D / c ≤ C' * M.toReal / d
  unfold D C'
  have hh : 0 ≤ M.toReal / d := div_nonneg ENNReal.toReal_nonneg hd.le
  calc
    _ = (((planes n).card : ℝ) ^ 2 * κ ^ 2 * C / c) * (M.toReal / d) := by ring
    _ ≤ (((planes n).card : ℝ) ^ 2 * κ ^ 2 * C / c + 1) * (M.toReal / d) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hh
    _ = _ := by ring

end SigmaModel
