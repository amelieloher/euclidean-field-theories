module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Continuously differentiable tilted integrals, for the transported
entry at paper line 1547 and its differentiated mean as at line 1604. -/

open Filter MeasureTheory
open scoped ContDiff Topology

namespace Phi44.Proofs.SmoothCont

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X}

omit [NormedSpace ℝ X] in
private theorem raw_integral {F : E → X → ℝ} {D : E → X → E →L[ℝ] ℝ}
    (hF : ∀ s, Continuous (F s)) (hD : Continuous (fun p : E × X => D p.1 p.2))
    (hf : ∀ s x, HasFDerivAt (fun t => F t x) (D s x) s)
    (hb : ∀ s : E, ∃ G : X → ℝ, Integrable G μ ∧ ∀ t ∈ Metric.ball s 1, ∀ x,
      ‖F t x‖ + ‖D t x‖ ≤ G x) :
    (∀ s, Integrable (F s) μ ∧ Integrable (D s) μ) ∧
    (∀ s, HasFDerivAt (fun t => ∫ x, F t x ∂μ) (∫ x, D s x ∂μ) s) ∧
    ContDiff ℝ 1 (fun t => ∫ x, F t x ∂μ) := by
  have hd (s : E) : Continuous (D s) := hD.comp (continuous_const.prodMk continuous_id)
  have hi (s : E) : Integrable (F s) μ ∧ Integrable (D s) μ := by
    obtain ⟨G, hG, hbG⟩ := hb s
    have hh := hbG _ (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1))
    exact ⟨hG.mono' (hF s).aestronglyMeasurable (ae_of_all _ fun x =>
      (le_add_of_nonneg_right (norm_nonneg _)).trans (hh x)),
      hG.mono' (hd s).aestronglyMeasurable (ae_of_all _ fun x =>
        (le_add_of_nonneg_left (norm_nonneg _)).trans (hh x))⟩
  have hdiff (s : E) : HasFDerivAt (fun t => ∫ x, F t x ∂μ) (∫ x, D s x ∂μ) s := by
    obtain ⟨G, hG, hbG⟩ := hb s
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds s zero_lt_one)
      (Eventually.of_forall fun t => (hi t).1.aestronglyMeasurable) (hi s).1 (hi s).2.aestronglyMeasurable
      (ae_of_all _ fun x t ht => (le_add_of_nonneg_left (norm_nonneg _)).trans (hbG t ht x))
      hG (ae_of_all _ fun x t _ => hf t x)
  refine ⟨hi, hdiff, ?_⟩
  apply contDiff_one_iff_fderiv.mpr
  refine ⟨fun s => (hdiff s).differentiableAt, ?_⟩
  rw [show fderiv ℝ (fun t => ∫ x, F t x ∂μ) = fun t => ∫ x, D t x ∂μ from
    funext fun s => (hdiff s).fderiv]
  apply continuous_iff_continuousAt.mpr
  intro s
  obtain ⟨G, hG, hbG⟩ := hb s
  apply tendsto_integral_filter_of_dominated_convergence G
  · exact Eventually.of_forall fun t => (hi t).2.aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds s zero_lt_one] with t ht
    exact ae_of_all _ fun x => (le_add_of_nonneg_left (norm_nonneg _)).trans (hbG t ht x)
  · exact hG
  · exact ae_of_all _ fun x => (hD.comp (continuous_id.prodMk continuous_const)).continuousAt

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem exp_weight_bound (L : X →L[ℝ] E →L[ℝ] ℝ) (s : E) (x : X) :
    Real.exp (L x s) ≤ Real.exp (‖L‖ * ‖s‖ * ‖x‖) := by
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ ‖L x s‖ := le_abs_self _
    _ ≤ ‖L x‖ * ‖s‖ := (L x).le_opNorm s
    _ ≤ (‖L‖ * ‖x‖) * ‖s‖ := mul_le_mul_of_nonneg_right (L.le_opNorm x) (norm_nonneg _)
    _ = _ := by ring

/-- Differentiate the unnormalised integral with the exponential of a
bilinear form as the weight. -/
public theorem weighted_integral (L : X →L[ℝ] E →L[ℝ] ℝ)
    (hexp : ∀ a : ℝ, Integrable (fun x : X => Real.exp (a * ‖x‖)) μ)
    {F : E → X → ℝ} {D : E → X → E →L[ℝ] ℝ} (hF : Continuous (fun p : E × X => F p.1 p.2))
    (hD : Continuous (fun p : E × X => D p.1 p.2))
    (hf : ∀ s x, HasFDerivAt (fun t => F t x) (D s x) s)
    {K a : ℝ} (hK : 0 ≤ K) (hb : ∀ s x, ‖F s x‖ + ‖D s x‖ ≤ K * Real.exp (a * ‖x‖)) :
    let A (s : E) := ∫ x, Real.exp (L x s) * F s x ∂μ
    let B (s : E) (x : X) := D s x + F s x • L x
    (∀ s, Integrable (fun x => Real.exp (L x s) * F s x) μ ∧
      Integrable (fun x => Real.exp (L x s) • B s x) μ) ∧
    (∀ s, HasFDerivAt A (∫ x, Real.exp (L x s) • B s x ∂μ) s) ∧ ContDiff ℝ 1 A := by
  let G (s : E) (x : X) := Real.exp (L x s) * F s x
  let DG (s : E) (x : X) := Real.exp (L x s) • (D s x + F s x • L x)
  have hcontL : Continuous (fun p : E × X => L p.2 p.1) :=
    (L.continuous.comp continuous_snd).clm_apply continuous_fst
  have hcont : Continuous (fun p : E × X => G p.1 p.2) :=
    (Real.continuous_exp.comp hcontL).mul hF
  have hdcont : Continuous (fun p : E × X => DG p.1 p.2) :=
    (Real.continuous_exp.comp hcontL).smul (hD.add (hF.smul (L.continuous.comp continuous_snd)))
  have hd (s : E) (x : X) : HasFDerivAt (fun t => G t x) (DG s x) s := by
    have h := (hf s x).mul (L x).hasFDerivAt.exp
    convert h using 1
    · funext t
      exact mul_comm _ _
    · change Real.exp (L x s) • (D s x + F s x • L x) = _
      rw [smul_add, smul_comm (Real.exp (L x s)) (F s x), add_comm]
  apply raw_integral (F := G) (D := DG)
    (fun s => hcont.comp (continuous_const.prodMk continuous_id)) hdcont hd
  intro s
  let b := ‖L‖ * (‖s‖ + 1) + a + 1
  refine ⟨fun x => (K * (1 + ‖L‖)) * Real.exp (b * ‖x‖),
    (hexp b).const_mul _, fun t ht x => ?_⟩
  have hts : ‖t‖ ≤ ‖s‖ + 1 := by
    have ht' : ‖t - s‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using ht
    have he := norm_add_le (t - s) s
    rw [sub_add_cancel] at he
    linarith only [he, ht']
  have hbL : Real.exp (L x t) ≤ Real.exp (‖L‖ * (‖s‖ + 1) * ‖x‖) :=
    (exp_weight_bound L t x).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hts (norm_nonneg L)) (norm_nonneg _)))
  have hx : ‖x‖ ≤ Real.exp ‖x‖ :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have ho : 1 ≤ Real.exp ‖x‖ := Real.one_le_exp (norm_nonneg _)
  have hj : ‖D t x + F t x • L x‖ ≤ ‖D t x‖ + ‖F t x‖ * (‖L‖ * ‖x‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (L.le_opNorm x) (norm_nonneg (F t x)))
  have hsum : ‖F t x‖ + ‖D t x + F t x • L x‖ ≤
      (K * Real.exp (a * ‖x‖)) * ((1 + ‖L‖) * Real.exp ‖x‖) := by
    have hFle := (le_add_of_nonneg_right (norm_nonneg (D t x))).trans (hb t x)
    calc
      _ ≤ (‖F t x‖ + ‖D t x‖) + ‖F t x‖ * (‖L‖ * ‖x‖) := by linarith only [hj]
      _ ≤ K * Real.exp (a * ‖x‖) + (K * Real.exp (a * ‖x‖)) * (‖L‖ * ‖x‖) :=
        add_le_add (hb t x) (mul_le_mul_of_nonneg_right hFle (by positivity))
      _ = (K * Real.exp (a * ‖x‖)) * (1 + ‖L‖ * ‖x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        rw [add_mul, one_mul]
        exact add_le_add ho (mul_le_mul_of_nonneg_left hx (norm_nonneg L))) (by positivity)
  change ‖Real.exp (L x t) * F t x‖ + ‖Real.exp (L x t) • (D t x + F t x • L x)‖ ≤ _
  rw [norm_mul, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), ← mul_add]
  calc
    _ ≤ Real.exp (‖L‖ * (‖s‖ + 1) * ‖x‖) *
        ((K * Real.exp (a * ‖x‖)) * ((1 + ‖L‖) * Real.exp ‖x‖)) :=
      mul_le_mul hbL hsum (by positivity) (Real.exp_nonneg _)
    _ = _ := by
      have he : Real.exp (b * ‖x‖) =
          Real.exp (‖L‖ * (‖s‖ + 1) * ‖x‖) * Real.exp (a * ‖x‖) * Real.exp ‖x‖ := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        dsimp only [b]
        ring
      change _ = (K * (1 + ‖L‖)) * Real.exp (b * ‖x‖)
      rw [he]
      ring

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X] in
private theorem scaled_tilt_integral {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (l : X → ℝ) (g : X → G) :
    (∫ x, g x ∂(μ.tilted l)) = (∫ x, Real.exp (l x) ∂μ)⁻¹ • ∫ x, Real.exp (l x) • g x ∂μ := by
  rw [integral_tilted, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_smul, div_eq_mul_inv, mul_comm]

/-- The tilted mean and its first derivative inherit exponential growth
from a uniform exponential moment bound for the tilted laws. -/
public theorem tilted_mean_regular [NeZero μ] (L : X →L[ℝ] E →L[ℝ] ℝ)
    (hexp : ∀ a : ℝ, Integrable (fun x : X => Real.exp (a * ‖x‖)) μ)
    (hmom : ∀ a : ℝ, 0 ≤ a → ∃ M b : ℝ, 0 ≤ M ∧ 0 ≤ b ∧ ∀ s,
      Integrable (fun x : X => Real.exp (a * ‖x‖)) (μ.tilted fun x => L x s) ∧
        (∫ x, Real.exp (a * ‖x‖) ∂(μ.tilted fun x => L x s)) ≤ M * Real.exp (b * ‖s‖))
    {F : E → X → ℝ} {D : E → X → E →L[ℝ] ℝ}
    (hF : Continuous (fun p : E × X => F p.1 p.2))
    (hD : Continuous (fun p : E × X => D p.1 p.2))
    (hf : ∀ s x, HasFDerivAt (fun t => F t x) (D s x) s)
    {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a) (hb : ∀ s x, ‖F s x‖ + ‖D s x‖ ≤ K * Real.exp (a * ‖x‖)) :
    let f (s : E) := ∫ x, F s x ∂(μ.tilted fun x => L x s)
    (∀ s, Integrable (F s) (μ.tilted fun x => L x s)) ∧ ContDiff ℝ 1 f ∧
      ∃ M b : ℝ, 0 ≤ M ∧ 0 ≤ b ∧ ∀ s, ‖f s‖ + ‖fderiv ℝ f s‖ ≤ M * Real.exp (b * ‖s‖) := by
  dsimp only
  let μs (s : E) := μ.tilted fun x => L x s
  let Z (s : E) := ∫ x, Real.exp (L x s) ∂μ
  let N (s : E) := ∫ x, Real.exp (L x s) * F s x ∂μ
  let G (s : E) (x : X) := D s x + F s x • L x
  let Z' (s : E) := ∫ x, Real.exp (L x s) • L x ∂μ
  let N' (s : E) := ∫ x, Real.exp (L x s) • G s x ∂μ
  let f (s : E) := ∫ x, F s x ∂μs s
  obtain ⟨hI, hN', hN⟩ := weighted_integral L hexp hF hD hf hK hb
  obtain ⟨hIZ, hZ', hZ⟩ := weighted_integral L hexp
    (F := fun _ _ => 1) (D := fun _ _ => 0)
    continuous_const continuous_const (fun s _ => hasFDerivAt_const _ s)
    (K := 1) (a := 0) zero_le_one (by simp)
  have hZi (s : E) : Integrable (fun x => Real.exp (L x s)) μ := by
    simpa only [mul_one] using (hIZ s).1
  have hZpos (s : E) : 0 < Z s := integral_exp_pos (hZi s)
  have hcv (s : E) : f s = (Z s)⁻¹ * N s := by
    simpa only [μs, f, Z, N, smul_eq_mul] using scaled_tilt_integral (fun x => L x s) (F s)
  have hcvN (s : E) : (∫ x, G s x ∂μs s) = (Z s)⁻¹ • N' s :=
    scaled_tilt_integral (fun x => L x s) (G s)
  have hcvZ (s : E) : (∫ x, L x ∂μs s) = (Z s)⁻¹ • Z' s :=
    scaled_tilt_integral (fun x => L x s) L
  have hfd (s : E) : fderiv ℝ f s =
      (∫ x, G s x ∂μs s) - f s • ∫ x, L x ∂μs s := by
    have hz : HasFDerivAt Z (Z' s) s := by
      simpa only [Z, Z', mul_one, one_smul, zero_add] using hZ' s
    have hn : HasFDerivAt N (N' s) s := hN' s
    have hi := (hasDerivAt_inv (hZpos s).ne').comp_hasFDerivAt s hz
    have hh := hi.mul hn
    rw [hcvN, hcvZ, hcv]
    rw [show f = fun t => (Z t)⁻¹ * N t from funext hcv]
    change fderiv ℝ (fun t => (Z t)⁻¹ * N t) s = _
    change fderiv ℝ (((fun y : ℝ => y⁻¹) ∘ Z) * N) s = _
    rw [hh.fderiv]
    ext v
    simp only [add_apply, sub_apply,
      smul_apply, smul_eq_mul, Function.comp_apply]
    rw [← inv_pow]
    ring
  have hfi (s : E) : Integrable (F s) (μs s) :=
    (integrable_tilted_iff (hZi s) _).mpr (by simpa only [smul_eq_mul] using (hI s).1)
  have hg (s : E) : Integrable (G s) (μs s) :=
    (integrable_tilted_iff (hZi s) _).mpr (hI s).2
  have hl (s : E) : Integrable (fun x => L x) (μs s) :=
    (integrable_tilted_iff (hZi s) _).mpr (by simpa only [one_smul, zero_add] using (hIZ s).2)
  refine ⟨hfi, ?_, ?_⟩
  · change ContDiff ℝ 1 f
    rw [show f = fun t => (Z t)⁻¹ * N t from funext hcv]
    have hz : ContDiff ℝ 1 Z := by simpa only [Z, mul_one] using hZ
    exact (hz.inv fun s => (hZpos s).ne').mul hN
  obtain ⟨M, b, hM, hB, hMb⟩ := hmom (a + 1) (by positivity)
  have hpt (s : E) (x : X) :
      ‖F s x‖ + ‖G s x‖ ≤ (K * (1 + ‖L‖)) * Real.exp ((a + 1) * ‖x‖) := by
    have hx : ‖x‖ ≤ Real.exp ‖x‖ :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have hG : ‖D s x + F s x • L x‖ ≤ ‖D s x‖ + ‖F s x‖ * (‖L‖ * ‖x‖) :=
      (norm_add_le (D s x) (F s x • L x)).trans (by
      rw [norm_smul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (L.le_opNorm x) (norm_nonneg (F s x))))
    have hFle := (le_add_of_nonneg_right (norm_nonneg (D s x))).trans (hb s x)
    rw [add_mul, one_mul, Real.exp_add]
    calc
      _ ≤ (‖F s x‖ + ‖D s x‖) + ‖F s x‖ * (‖L‖ * ‖x‖) := by
        dsimp only [G]; linarith only [hG]
      _ ≤ K * Real.exp (a * ‖x‖) + (K * Real.exp (a * ‖x‖)) * (‖L‖ * ‖x‖) :=
        add_le_add (hb s x) (mul_le_mul_of_nonneg_right hFle (by positivity))
      _ = (K * Real.exp (a * ‖x‖)) * (1 + ‖L‖ * ‖x‖) := by ring
      _ ≤ (K * Real.exp (a * ‖x‖)) * (Real.exp ‖x‖ + ‖L‖ * Real.exp ‖x‖) :=
        mul_le_mul_of_nonneg_left (add_le_add (Real.one_le_exp (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hx (norm_nonneg L))) (by positivity)
      _ = _ := by ring
  let C := K * (1 + ‖L‖)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C * M + C * M * (‖L‖ * M), 2 * b, by positivity, by positivity, fun s => ?_⟩
  let m := Real.exp (b * ‖s‖)
  have hm : 1 ≤ m := Real.one_le_exp (by positivity)
  have hval : ‖f s‖ + ‖∫ x, G s x ∂μs s‖ ≤ C * (M * m) := by
    refine (add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _)).trans ?_
    have hp := integral_mono ((hfi s).norm.add (hg s).norm) ((hMb s).1.const_mul C) (hpt s)
    change (∫ x, ‖F s x‖ + ‖G s x‖ ∂μs s) ≤ _ at hp
    rw [integral_add (hfi s).norm (hg s).norm, integral_const_mul] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left (hMb s).2 hC)
  have hlin : ‖∫ x, L x ∂μs s‖ ≤ ‖L‖ * (M * m) := by
    refine (norm_integral_le_integral_norm _).trans ((integral_mono (hl s).norm
      ((hMb s).1.const_mul ‖L‖) fun x => (L.le_opNorm x).trans
        (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans
          ((Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr (by nlinarith [norm_nonneg x]))))
          (norm_nonneg L))).trans ?_)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hMb s).2 (norm_nonneg L)
  have hprod := mul_le_mul ((le_add_of_nonneg_right (norm_nonneg _)).trans hval)
    hlin (norm_nonneg _) (mul_nonneg hC (mul_nonneg hM (Real.exp_nonneg _)))
  calc
    ‖f s‖ + ‖fderiv ℝ f s‖ ≤
        (‖f s‖ + ‖∫ x, G s x ∂μs s‖) + ‖f s‖ * ‖∫ x, L x ∂μs s‖ := by
      rw [hfd]
      have h := norm_sub_le (∫ x, G s x ∂μs s) (f s • ∫ x, L x ∂μs s)
      rw [norm_smul] at h
      linarith only [h]
    _ ≤ C * (M * m) + (C * (M * m)) * (‖L‖ * (M * m)) := add_le_add hval hprod
    _ ≤ (C * M + C * M * (‖L‖ * M)) * (m * m) := by
      rw [add_mul]
      have hh := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (show 0 ≤ m from Real.exp_nonneg _) hm)
        (mul_nonneg hC hM)
      calc
        _ = (C * M) * m + (C * M * (‖L‖ * M)) * (m * m) := by ring
        _ ≤ _ := add_le_add hh le_rfl
    _ = _ := by
      have hh : m * m = Real.exp (2 * b * ‖s‖) := by rw [← Real.exp_add]; congr 1; ring
      rw [hh]

end Phi44.Proofs.SmoothCont
