module

public import Phi44.Statements.Foundations.Fnd.Cumulants
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Differentiation of a tilted mean along a convex parameter set, as used at paper line 1604. -/

open Filter MeasureTheory Metric
open scoped Topology

namespace Phi44.Proofs

private theorem integral_hasDerivWithinAt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f f' : ℝ → Ω → ℝ} {U : Set ℝ} {t ε : ℝ} {G : Ω → ℝ}
    (hU : Convex ℝ U) (ht : t ∈ U) (hε : 0 < ε) (hG : Integrable G μ)
    (hi : ∀ s ∈ U ∩ ball t ε, Integrable (f s) μ)
    (hd : ∀ s ∈ U ∩ ball t ε, ∀ x, HasDerivWithinAt (fun r => f r x) (f' s x) U s)
    (hb : ∀ s ∈ U ∩ ball t ε, ∀ x, ‖f' s x‖ ≤ G x) :
    HasDerivWithinAt (fun s => ∫ x, f s x ∂μ) (∫ x, f' t x ∂μ) U t := by
  let V := U ∩ ball t ε
  have htV : t ∈ V := ⟨ht, mem_ball_self hε⟩
  have hnear : ∀ᶠ s in 𝓝[U \ {t}] t, s ∈ V :=
    ((show ∀ᶠ s in 𝓝[U \ {t}] t, s ∈ U \ {t} from self_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hε))).mono
      fun _ hs => ⟨hs.1.1, hs.2⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hq := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (F := fun s x => slope (fun r => f r x) t s) (f := f' t) G
    (l := 𝓝[U \ {t}] t) ?_ ?_ hG ?_
  · apply hq.congr'
    filter_upwards [hnear] with s hs
    simp only [slope_def_field, integral_div, integral_sub (hi s hs) (hi t htV)]
  · filter_upwards [hnear] with s hs
    simp only [slope_def_field, div_eq_inv_mul]
    exact (((hi s hs).sub (hi t htV)).const_mul (s - t)⁻¹).aestronglyMeasurable
  · filter_upwards [hnear] with s hs
    refine Eventually.of_forall fun x => ?_
    have hl := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hd r hr x).mono Set.inter_subset_left) (fun r hr => hb r hr x)
      (hU.inter (convex_ball t ε)) htV hs
    rw [slope_def_field, norm_div]
    rcases eq_or_ne s t with rfl | hst
    · simpa only [sub_self, div_zero, norm_zero] using
        (norm_nonneg (f' s x)).trans (hb s htV x)
    · exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hst))).2 hl
  · exact Eventually.of_forall fun x => hasDerivWithinAt_iff_tendsto_slope.mp (hd t htV x)

private theorem tilted_integral_eq_div {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (V H : Ω → ℝ) :
    (∫ x, H x ∂(μ.tilted V)) =
      (∫ x, Real.exp (V x) * H x ∂μ) / ∫ x, Real.exp (V x) ∂μ := by
  rw [integral_tilted]
  simp_rw [smul_eq_mul, div_mul_eq_mul_div, integral_div]

private theorem weighted_bound (w p f d : ℝ) (hw : 0 ≤ w) :
    w ≤ w * ((1 + |p|) * (1 + |f|) + |d|) ∧
    w * |p| ≤ w * ((1 + |p|) * (1 + |f|) + |d|) ∧
    w * |f| ≤ w * ((1 + |p|) * (1 + |f|) + |d|) ∧
    w * |p * f| ≤ w * ((1 + |p|) * (1 + |f|) + |d|) ∧
    w * |d| ≤ w * ((1 + |p|) * (1 + |f|) + |d|) ∧
    w * |d - p * f| ≤ w * ((1 + |p|) * (1 + |f|) + |d|) := by
  have hp := abs_nonneg p
  have hf := abs_nonneg f
  have hd := abs_nonneg d
  have hpf := mul_nonneg hp hf
  have hdf := abs_sub d (p * f)
  rw [abs_mul] at hdf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [← mul_one w]
    apply mul_le_mul_of_nonneg_left _ hw
    nlinarith only [hp, hf, hd, hpf]
  · apply mul_le_mul_of_nonneg_left _ hw
    nlinarith only [hf, hd, hpf]
  · apply mul_le_mul_of_nonneg_left _ hw
    nlinarith only [hp, hd, hpf]
  · apply mul_le_mul_of_nonneg_left _ hw
    rw [abs_mul]
    nlinarith only [hp, hf, hd, hpf]
  · apply mul_le_mul_of_nonneg_left _ hw
    nlinarith only [hp, hf, hpf]
  · apply mul_le_mul_of_nonneg_left _ hw
    nlinarith only [hp, hf, hdf]

public theorem tiltedMeanHasDerivWithinAtFamily : TiltedMean.hasDerivWithinAt_family.Stmt := by
  intro Ω _ μ _ Φ Φ' F F' U t hμ hU ht hmΦ hmΦ' hmF hmF' hdΦ hdF
  rintro ⟨ε, hε, G, hG, hb⟩
  let V := U ∩ ball t ε
  have htV : t ∈ V := ⟨ht, mem_ball_self hε⟩
  have hnear : ∀ᶠ s in 𝓝[U] t, s ∈ V :=
    (show ∀ᶠ s in 𝓝[U] t, s ∈ U from self_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hε))
  let w (s : ℝ) (x : Ω) := Real.exp (-Φ s x)
  let Z (s : ℝ) := ∫ x, w s x ∂μ
  let N (s : ℝ) := ∫ x, w s x * F s x ∂μ
  have hw (s : ℝ) : Measurable (w s) := (hmΦ s).neg.exp
  have hdw (s : ℝ) (hs : s ∈ U) (x : Ω) :
      HasDerivWithinAt (fun r => w r x) (w s x * -(Φ' s x)) U s :=
    (hdΦ x s hs).neg.exp
  have hbd (s : ℝ) (hs : s ∈ V) (x : Ω) :=
    hb s hs.1 (by simpa only [mem_ball, Real.dist_eq] using hs.2) x
  have hparts (s : ℝ) (x : Ω) :=
    weighted_bound (w s x) (Φ' s x) (F s x) (F' s x) (Real.exp_pos _).le
  have hiw (s : ℝ) (hs : s ∈ V) : Integrable (w s) μ :=
    hG.mono' (hw s).aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact (hparts s x).1.trans (hbd s hs x))
  have hiN (s : ℝ) (hs : s ∈ V) : Integrable (fun x => w s x * F s x) μ :=
    hG.mono' ((hw s).mul (hmF s)).aestronglyMeasurable (.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact (hparts s x).2.2.1.trans (hbd s hs x))
  have hiP : Integrable (fun x => w t x * Φ' t x) μ :=
    hG.mono' ((hw t).mul (hmΦ' t)).aestronglyMeasurable (.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact (hparts t x).2.1.trans (hbd t htV x))
  have hiD : Integrable (fun x => w t x * F' t x) μ :=
    hG.mono' ((hw t).mul (hmF' t)).aestronglyMeasurable (.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact (hparts t x).2.2.2.2.1.trans (hbd t htV x))
  have hiPF : Integrable (fun x => w t x * (Φ' t x * F t x)) μ :=
    hG.mono' ((hw t).mul ((hmΦ' t).mul (hmF t))).aestronglyMeasurable (.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact (hparts t x).2.2.2.1.trans (hbd t htV x))
  have hnz : NeZero μ := ⟨hμ⟩
  have hZpos (s : ℝ) (hs : s ∈ V) : 0 < Z s := integral_exp_pos (hiw s hs)
  have htpos := hZpos t htV
  have hiTilt (s : ℝ) (hs : s ∈ V) :
      Integrable (F s) (μ.tilted fun x => -Φ s x) :=
    (integrable_tilted_iff (hiw s hs) _).2 (hiN s hs)
  refine ⟨hnear.mono (fun s hs => ⟨⟨hiw s hs, hZpos s hs⟩, hiTilt s hs⟩),
    ⟨hiw t htV, htpos⟩, (integrable_tilted_iff (hiw t htV) _).2 hiD, ?_, ?_⟩
  · intro Q
    have hQ : Q = ∅ ∨ Q = {0} ∨ Q = {1} ∨ Q = {0, 1} := by
      by_cases h0 : (0 : Fin 2) ∈ Q <;> by_cases h1 : (1 : Fin 2) ∈ Q
      · right; right; right
        ext i
        fin_cases i <;> simp [h0, h1]
      · right; left
        ext i
        fin_cases i <;> simp [h0, h1]
      · right; right; left
        ext i
        fin_cases i <;> simp [h0, h1]
      · left
        ext i
        fin_cases i <;> simp [h0, h1]
    apply (integrable_tilted_iff (hiw t htV) _).2
    rcases hQ with rfl | rfl | rfl | rfl
    · simpa only [Finset.prod_empty, smul_eq_mul, mul_one] using hiw t htV
    · simpa using hiP
    · simpa using hiN t htV
    · simpa using hiPF
  · have hZd : HasDerivWithinAt Z (-(∫ x, w t x * Φ' t x ∂μ)) U t := by
      simpa only [mul_neg, integral_neg] using
        integral_hasDerivWithinAt hU ht hε hG hiw (fun s hs => hdw s hs.1)
          (fun s hs x => by
            rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (Real.exp_pos _).le]
            exact (hparts s x).2.1.trans (hbd s hs x))
    have hNd : HasDerivWithinAt N
        ((∫ x, w t x * F' t x ∂μ) - (∫ x, w t x * (Φ' t x * F t x) ∂μ)) U t := by
      have hd (s : ℝ) (hs : s ∈ V) (x : Ω) :
          HasDerivWithinAt (fun r => w r x * F r x)
            (w s x * (F' s x - Φ' s x * F s x)) U s := by
        convert (hdw s hs.1 x).mul (hdF x s hs.1) using 1
        ring
      have h := integral_hasDerivWithinAt hU ht hε hG hiN hd (fun s hs x => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
        exact (hparts s x).2.2.2.2.2.trans (hbd s hs x))
      simpa only [mul_sub, integral_sub hiD hiPF] using h
    simp_rw [jointCumulant_fin_two, tilted_integral_eq_div]
    change HasDerivWithinAt (fun s => N s / Z s)
      ((∫ x, w t x * F' t x ∂μ) / Z t -
        ((∫ x, w t x * (Φ' t x * F t x) ∂μ) / Z t -
          (∫ x, w t x * Φ' t x ∂μ) / Z t * (N t / Z t))) U t
    convert hNd.div hZd htpos.ne' using 1
    field_simp [htpos.ne']
    ring

end Phi44.Proofs
