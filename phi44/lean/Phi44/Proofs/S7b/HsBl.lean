module

public import Phi44.Defs.S7b.HelfferSjostrand
public import Phi44.Proofs.S7b.HsBl.BrascampLieb
import Phi44.Proofs.S7b.HsBl.Range
import Phi44.Proofs.S7b.HsBl.Energy
import Phi44.Proofs.S7b.HsBl.ExpGradient
import Phi44.Proofs.S7b.HsBl.Vector
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The covariance formula of Helffer and Sjöstrand, cited at paper lines 1267,
3498 and 3861. Smooth scalar tests whose generator converges to the centered
datum have gradients that converge to the unique weak vector solution. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Filter
open scoped ContDiff Topology

namespace Phi44.Proofs

open HsBl

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem hsBl_partial_sub {q r : (X → ℝ) → ℝ}
    (hq : Differentiable ℝ q) (hr : Differentiable ℝ r) (i : X) :
    sitePartial i (q - r) = sitePartial i q - sitePartial i r := by
  funext z
  simp only [sitePartial, fderiv_sub (hq z) (hr z), sub_apply, Pi.sub_apply]

private theorem hsBl_scalar_sub {W q r : (X → ℝ) → ℝ} (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) :
    scalarOperator W (q - r) = scalarOperator W q - scalarOperator W r := by
  funext z
  simp only [scalarOperator, Pi.sub_apply, ← Finset.sum_sub_distrib, adjPartial]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hsBl_partial_sub (hq.differentiable (by simp)) (hr.differentiable (by simp)),
    hsBl_partial_sub ((partial_contDiff hq (m := ∞) (by simp) i).differentiable (by simp))
      ((partial_contDiff hr (m := ∞) (by simp) i).differentiable (by simp))]
  simp only [Pi.sub_apply]
  ring

omit [Fintype X] [DecidableEq X] in
private theorem hsBl_dist_sq {μ : Measure (X → ℝ)} {f g : (X → ℝ) → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    dist (hf.toLp f) (hg.toLp g) ^ 2 = ∫ z, (f z - g z) ^ 2 ∂μ := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, ← MemLp.toLp_sub hf hg,
    l2_inner_eq_integral (hf.sub hg).coeFn_toLp (hf.sub hg).coeFn_toLp]
  simp only [pow_two, Pi.sub_apply]

private theorem hsBl_gradient_cauchy {W : (X → ℝ) → ℝ} [IsFiniteMeasure (gibbsLaw W)] {c : ℝ}
    (hc : 0 < c) (hW : ContDiff ℝ 2 W) (hH : HessianGE c W)
    (q : ℕ → (X → ℝ) → ℝ) (hq : ∀ n, ContDiff ℝ ∞ (q n)) (hqc : ∀ n, HasCompactSupport (q n))
    (hC : CauchySeq (fun n => (scalar_memLp hW (hq n) (hqc n)).toLp (scalarOperator W (q n))))
    (i : X) :
    CauchySeq (fun n => (partial_memLp (W := W) (hq n) (hqc n) i).toLp (sitePartial i (q n))) := by
  let L (n : ℕ) := (scalar_memLp hW (hq n) (hqc n)).toLp (scalarOperator W (q n))
  let D (n : ℕ) := (partial_memLp (W := W) (hq n) (hqc n) i).toLp (sitePartial i (q n))
  have hd (m n : ℕ) : c * dist (D m) (D n) ^ 2 ≤ dist (L m) (L n) ^ 2 := by
    rw [hsBl_dist_sq, hsBl_dist_sq]
    have hb := partial_sq_le_scalar_sq (q := q m - q n) hc.le hW hH ((hq m).sub (hq n)) ((hqc m).sub (hqc n)) i
    rw [hsBl_partial_sub ((hq m).differentiable (by simp)) ((hq n).differentiable (by simp)),
      hsBl_scalar_sub (hq m) (hq n)] at hb
    exact hb
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  have hpos := Real.sqrt_pos.2 hc
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hC (Real.sqrt c * ε) (mul_pos hpos hε)
  refine ⟨N, fun m hm n hn => ?_⟩
  have hh : dist (L m) (L n) ^ 2 < (Real.sqrt c * ε) ^ 2 :=
    (sq_lt_sq₀ dist_nonneg (mul_nonneg hpos.le hε.le)).mpr (hN m hm n hn)
  rw [mul_pow, Real.sq_sqrt hc.le] at hh
  exact (sq_lt_sq₀ dist_nonneg hε.le).mp (lt_of_mul_lt_mul_left ((hd m n).trans_lt hh) hc.le)

omit [DecidableEq X] in
private theorem hsBl_center_integral {W : (X → ℝ) → ℝ} [IsProbabilityMeasure (gibbsLaw W)]
    {F : (X → ℝ) → ℝ} (hF : MemLp F 2 (gibbsLaw W)) :
    ∫ z, (F z - ∫ y, F y ∂gibbsLaw W) ∂gibbsLaw W = 0 := by
  rw [integral_sub (hF.integrable (by norm_num)) (integrable_const _),
    integral_const, probReal_univ, one_smul, sub_self]

omit [Fintype X] [DecidableEq X] in
private theorem hsBl_norm_sq {μ : Measure (X → ℝ)} {f : (X → ℝ) → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ z, f z ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, l2_inner_eq_integral hf.coeFn_toLp hf.coeFn_toLp]
  simp only [pow_two]

private theorem hsBl_partial_norm {W q : (X → ℝ) → ℝ} [IsFiniteMeasure (gibbsLaw W)] {c : ℝ}
    (hc : 0 < c) (hW : ContDiff ℝ 2 W) (hH : HessianGE c W)
    (hq : ContDiff ℝ ∞ q) (hqc : HasCompactSupport q) (i : X) :
    ‖(partial_memLp (W := W) hq hqc i).toLp (sitePartial i q)‖ ≤
      ‖(scalar_memLp hW hq hqc).toLp (scalarOperator W q)‖ / Real.sqrt c := by
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hc)]
  apply (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow, Real.sq_sqrt hc.le, mul_comm, hsBl_norm_sq, hsBl_norm_sq]
  exact partial_sq_le_scalar_sq hc.le hW hH hq hqc i

private theorem hsBl_centered_norm {W q : (X → ℝ) → ℝ} {c : ℝ} (hc : 0 < c)
    (hD : HasGibbsDensity W) (hW : ContDiff ℝ 2 W) (hH : HessianGE c W)
    (hq : ContDiff ℝ ∞ q) (hqc : HasCompactSupport q) :
    let := hD.isProbabilityMeasure
    let m := ∫ z, q z ∂gibbsLaw W
    let hqLp : MemLp q 2 (gibbsLaw W) := hq.continuous.memLp_of_hasCompactSupport hqc
    ‖(hqLp.sub (memLp_const m)).toLp (q - fun _ => m)‖ ≤
      (Fintype.card X : ℝ) * ‖(scalar_memLp hW hq hqc).toLp (scalarOperator W q)‖ / c := by
  let μ := gibbsLaw W
  let := hD.isProbabilityMeasure
  let m := ∫ z, q z ∂μ
  let g := q - (fun _ => m)
  have hqLp : MemLp q 2 μ := hq.continuous.memLp_of_hasCompactSupport hqc
  have hg := hqLp.sub (memLp_const m)
  let a := hg.toLp g
  let b := (scalar_memLp hW hq hqc).toLp (scalarOperator W q)
  let K := (Fintype.card X : ℝ) * ‖b‖ / c
  change ‖a‖ ≤ K
  obtain ⟨p, hp, hpc, hlim⟩ := scalarRange_approximation hD hW hg (hsBl_center_integral hqLp)
  let L (n : ℕ) := (scalar_memLp hW (hp n) (hpc n)).toLp (scalarOperator W (p n))
  have hL : Tendsto L atTop (𝓝 a) := hlim
  have hb (n : ℕ) : inner ℝ a (L n) ≤ K * ‖L n‖ := by
    have hg₁ : ContDiff ℝ 1 g := (hq.of_le (by simp)).sub contDiff_const
    have hpg (i : X) : sitePartial i g = sitePartial i q := by
      funext z
      change fderiv ℝ (fun y => q y - m) z (Pi.single i 1) = _
      rw [fderiv_sub_const]
      rfl
    have hi := scalar_integral (hW.of_le (by norm_num)) (hg₁.differentiable one_ne_zero)
      (hp n) (hpc n) hg (continuous_partial_locallyBounded hg₁)
    simp_rw [hpg] at hi
    rw [l2_inner_eq_integral hg.coeFn_toLp (MemLp.coeFn_toLp _), hi]
    calc
      _ ≤ ∑ i : X, (‖b‖ / Real.sqrt c) * (‖L n‖ / Real.sqrt c) := by
        refine Finset.sum_le_sum fun i _ => ?_
        let d := partial_memLp (W := W) hq hqc i
        let e := partial_memLp (W := W) (hp n) (hpc n) i
        rw [← l2_inner_eq_integral d.coeFn_toLp e.coeFn_toLp]
        exact (real_inner_le_norm _ _).trans (mul_le_mul
          (hsBl_partial_norm hc hW hH hq hqc i)
          (hsBl_partial_norm hc hW hH (hp n) (hpc n) i)
          (norm_nonneg _) (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)))
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_mul_div_comm, ← pow_two,
          Real.sq_sqrt hc.le]
        dsimp only [K]
        ring
  have hbound := le_of_tendsto_of_tendsto'
    (tendsto_const_nhds.inner (𝕜 := ℝ) hL)
    ((continuous_norm.tendsto a).comp hL |>.const_mul K) hb
  rw [real_inner_self_eq_norm_sq, pow_two] at hbound
  by_cases ha : ‖a‖ = 0
  · rw [ha]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) hc.le
  · exact le_of_mul_le_mul_right hbound (lt_of_le_of_ne (norm_nonneg a) (Ne.symm ha))

/-- The closed scalar equation on centered L². The same compactly supported tests
used to approximate the centered datum converge after subtracting their means. -/
private theorem hsBl_scalar_poisson {W G : (X → ℝ) → ℝ} {c : ℝ} (hc : 0 < c)
    (hD : HasGibbsDensity W) (hW : ContDiff ℝ 2 W) (hH : HessianGE c W)
    (hG : MemLp G 2 (gibbsLaw W))
    (q : ℕ → (X → ℝ) → ℝ) (hq : ∀ n, ContDiff ℝ ∞ (q n)) (hqc : ∀ n, HasCompactSupport (q n))
    (hlim : let := hD.isProbabilityMeasure
      Tendsto (fun n => (scalar_memLp hW (hq n) (hqc n)).toLp (scalarOperator W (q n)))
        atTop (𝓝 (hG.toLp G)))
    (U : X → Lp ℝ 2 (gibbsLaw W))
    (hU : let := hD.isProbabilityMeasure
      ∀ i, Tendsto (fun n => (partial_memLp (W := W) (hq n) (hqc n) i).toLp (sitePartial i (q n)))
        atTop (𝓝 (U i))) :
    ∃ g : Lp ℝ 2 (gibbsLaw W), (∫ z, g z ∂gibbsLaw W = 0) ∧
      (∀ i (p : (X → ℝ) → ℝ), ContDiff ℝ ∞ p → HasCompactSupport p →
        (∫ z, g z * adjPartial W i p z ∂gibbsLaw W) = ∫ z, U i z * p z ∂gibbsLaw W) ∧
      ∀ p : (X → ℝ) → ℝ, ContDiff ℝ ∞ p → HasCompactSupport p →
        (∫ z, g z * scalarOperator W p z ∂gibbsLaw W) = ∫ z, G z * p z ∂gibbsLaw W := by
  let μ := gibbsLaw W
  let := hD.isProbabilityMeasure
  let m (n : ℕ) := ∫ z, q n z ∂μ
  have hqLp (n : ℕ) : MemLp (q n) 2 μ := (hq n).continuous.memLp_of_hasCompactSupport (hqc n)
  let Q (n : ℕ) := ((hqLp n).sub (memLp_const (m n))).toLp (q n - fun _ => m n)
  let L (n : ℕ) := (scalar_memLp hW (hq n) (hqc n)).toLp (scalarOperator W (q n))
  let K := (Fintype.card X : ℝ) / c
  have hL : Tendsto L atTop (𝓝 (hG.toLp G)) := hlim
  have hd (k n : ℕ) : dist (Q k) (Q n) ≤ K * dist (L k) (L n) := by
    let r := q k - q n
    have hr : ContDiff ℝ ∞ r := (hq k).sub (hq n)
    have hrc : HasCompactSupport r := (hqc k).sub (hqc n)
    have hb := hsBl_centered_norm hc hD hW hH hr hrc
    have hm : (∫ z, r z ∂μ) = m k - m n :=
      integral_sub ((hqLp k).integrable (by norm_num)) ((hqLp n).integrable (by norm_num))
    have hq' : ((hqLp k).sub (memLp_const (m k))).toLp (q k - fun _ => m k) -
        ((hqLp n).sub (memLp_const (m n))).toLp (q n - fun _ => m n) =
          (((hqLp k).sub (hqLp n)).sub (memLp_const (∫ z, r z ∂μ))).toLp
            (r - fun _ => ∫ z, r z ∂μ) := by
      rw [← MemLp.toLp_sub]
      apply MemLp.toLp_congr
      exact ae_of_all _ fun z => by
        change q k z - m k - (q n z - m n) = q k z - q n z - ∫ z, r z ∂μ
        rw [hm]
        ring
    rw [dist_eq_norm, dist_eq_norm]
    change ‖Q k - Q n‖ ≤ K * ‖L k - L n‖
    have hL' : L k - L n = (scalar_memLp hW hr hrc).toLp (scalarOperator W r) := by
      change (scalar_memLp hW (hq k) (hqc k)).toLp _ -
        (scalar_memLp hW (hq n) (hqc n)).toLp _ = _
      rw [← MemLp.toLp_sub]
      exact MemLp.toLp_congr _ _ (ae_of_all _ fun z => congrFun (hsBl_scalar_sub (hq k) (hq n)).symm z)
    rw [show Q k - Q n = _ from hq', hL']
    simpa only [K, div_mul_eq_mul_div, mul_comm ‖(scalar_memLp hW hr hrc).toLp (scalarOperator W r)‖]
      using hb
  have hK : 0 ≤ K := div_nonneg (Nat.cast_nonneg _) hc.le
  have hQ : CauchySeq Q := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    have hpos : 0 < K + 1 := by positivity
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hL.cauchySeq (ε / (K + 1)) (div_pos hε hpos)
    refine ⟨N, fun k hk n hn => (hd k n).trans_lt ?_⟩
    calc
      K * dist (L k) (L n) ≤ (K + 1) * dist (L k) (L n) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
      _ < ε := by
        rw [mul_comm]
        exact (lt_div_iff₀ hpos).mp (hN k hk n hn)
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hQ
  refine ⟨g, ?_, ?_, ?_⟩
  · have hOne : MemLp (fun _ : X → ℝ => (1 : ℝ)) 2 μ := memLp_const _
    let one := hOne.toLp _
    have ht := hg.inner (𝕜 := ℝ) (tendsto_const_nhds (x := one))
    have hz (n : ℕ) : inner ℝ (Q n) one = 0 := by
      rw [l2_inner_eq_integral (MemLp.coeFn_toLp _) hOne.coeFn_toLp]
      simpa only [mul_one, Pi.sub_apply] using hsBl_center_integral (hqLp n)
    have hzero := tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n => (hz n).symm)
    simpa only [one, l2_inner_eq_integral (ae_eq_refl (g : (X → ℝ) → ℝ)) hOne.coeFn_toLp, mul_one]
      using hzero
  · intro i p hp hpc
    have hp₁ : ContDiff ℝ 1 p := hp.of_le (by simp)
    have hW₁ : ContDiff ℝ 1 W := hW.of_le (by norm_num)
    have hpLp : MemLp p 2 μ := hp.continuous.memLp_of_hasCompactSupport hpc
    let P := hpLp.toLp p
    have hA := adjPartial_memLp hW₁ hp₁ hpc i
    let A := hA.toLp (adjPartial W i p)
    have hEq (n : ℕ) : inner ℝ (Q n) A =
        inner ℝ ((partial_memLp (W := W) (hq n) (hqc n) i).toLp (sitePartial i (q n))) P := by
      simp only [Q, A, P, l2_inner_eq_integral (MemLp.coeFn_toLp _) (MemLp.coeFn_toLp _)]
      let r := q n - (fun _ => m n)
      have hr : ContDiff ℝ 1 r := ((hq n).of_le (by simp)).sub contDiff_const
      have hi : sitePartial i r = sitePartial i (q n) := by
        funext z
        change fderiv ℝ (fun y => q n y - m n) z (Pi.single i 1) = _
        rw [fderiv_sub_const]
        rfl
      rw [adjPartial_integral (f := r) hW₁ (hr.differentiable one_ne_zero) hp₁ hpc i
        (continuous_partial_locallyBounded hr i), hi]
    have he := tendsto_nhds_unique (hg.inner (𝕜 := ℝ) (tendsto_const_nhds (x := A)))
      (((hU i).inner (𝕜 := ℝ) (tendsto_const_nhds (x := P))).congr fun n => (hEq n).symm)
    simpa only [A, P, l2_inner_eq_integral (ae_eq_refl (g : (X → ℝ) → ℝ)) hA.coeFn_toLp,
      l2_inner_eq_integral (ae_eq_refl (U i : (X → ℝ) → ℝ)) hpLp.coeFn_toLp] using he
  · intro p hp hpc
    have hpLp : MemLp p 2 μ := hp.continuous.memLp_of_hasCompactSupport hpc
    let P := hpLp.toLp p
    let B := (scalar_memLp hW hp hpc).toLp (scalarOperator W p)
    have hEq (n : ℕ) : inner ℝ (Q n) B = inner ℝ (L n) P := by
      simp only [Q, L, P, B, l2_inner_eq_integral (MemLp.coeFn_toLp _) (MemLp.coeFn_toLp _)]
      let r := q n - (fun _ => m n)
      have hr : ContDiff ℝ 1 r := ((hq n).of_le (by simp)).sub contDiff_const
      have hp₁ : ContDiff ℝ 1 p := hp.of_le (by simp)
      have hi (i : X) : sitePartial i r = sitePartial i (q n) := by
        funext z
        change fderiv ℝ (fun y => q n y - m n) z (Pi.single i 1) = _
        rw [fderiv_sub_const]
        rfl
      have hW₁ : ContDiff ℝ 1 W := hW.of_le (by norm_num)
      rw [scalar_integral (f := r) hW₁ (hr.differentiable one_ne_zero) hp hpc
        ((hqLp n).sub (memLp_const _)) (continuous_partial_locallyBounded hr)]
      simp_rw [hi, mul_comm (scalarOperator W (q n) _)]
      rw [scalar_integral hW₁ (hp₁.differentiable one_ne_zero) (hq n) (hqc n) hpLp
        (continuous_partial_locallyBounded hp₁)]
      exact Finset.sum_congr rfl fun i _ => integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
    have he := tendsto_nhds_unique (hg.inner (𝕜 := ℝ) (tendsto_const_nhds (x := B)))
      ((hL.inner (𝕜 := ℝ) (tendsto_const_nhds (x := P))).congr fun n => (hEq n).symm)
    simpa only [B, P, l2_inner_eq_integral (ae_eq_refl (g : (X → ℝ) → ℝ)) (MemLp.coeFn_toLp _),
      l2_inner_eq_integral hG.coeFn_toLp hpLp.coeFn_toLp] using he


private theorem hsBl_covariance_limit {W F₁ F₂ : (X → ℝ) → ℝ} {c : ℝ} (hc : 0 < c)
    (hD : HasGibbsDensity W) (hW : ContDiff ℝ 2 W) (hH : HessianGE c W)
    (hF₁ : HasExpGradient F₁) (hF₂ : HasExpGradient F₂)
    (h₁ : MemLp F₁ 2 (gibbsLaw W)) (h₂ : MemLp F₂ 2 (gibbsLaw W))
    (hd₁ : ∀ i, MemLp (sitePartial i F₁) 2 (gibbsLaw W))
    (hd₂ : ∀ i, MemLp (sitePartial i F₂) 2 (gibbsLaw W)) :
    ∃ g : Lp ℝ 2 (gibbsLaw W), ∃ u : (X → ℝ) → (Fin 1 → X) → ℝ,
      (∫ z, g z ∂gibbsLaw W = 0) ∧
      (∀ i (p : (X → ℝ) → ℝ), ContDiff ℝ ∞ p → HasCompactSupport p →
        (∫ z, g z * adjPartial W i p z ∂gibbsLaw W) =
          ∫ z, u z (fun _ => i) * p z ∂gibbsLaw W) ∧
      (∀ p : (X → ℝ) → ℝ, ContDiff ℝ ∞ p → HasCompactSupport p →
        (∫ z, g z * scalarOperator W p z ∂gibbsLaw W) =
          ∫ z, (F₂ z - ∫ y, F₂ y ∂gibbsLaw W) * p z ∂gibbsLaw W) ∧
      IsHSInverse W (fun z I => sitePartial (I 0) F₂ z) u ∧
        covariance F₁ F₂ (gibbsLaw W) =
          ∫ z, ∑ i, sitePartial i F₁ z * u z (fun _ => i) ∂gibbsLaw W := by
  let μ := gibbsLaw W
  let := hD.isProbabilityMeasure
  let m := ∫ z, F₂ z ∂μ
  let G := fun z => F₂ z - m
  have hG : MemLp G 2 μ := h₂.sub (memLp_const m)
  have hg (i : X) : sitePartial i G = sitePartial i F₂ := by
    funext z
    simp only [sitePartial, G, fderiv_sub_const]
  obtain ⟨q, hq, hqc, hlim⟩ := scalarRange_approximation hD hW hG (hsBl_center_integral h₂)
  let L (n : ℕ) := (scalar_memLp hW (hq n) (hqc n)).toLp (scalarOperator W (q n))
  let D (i : X) (n : ℕ) := (partial_memLp (W := W) (hq n) (hqc n) i).toLp (sitePartial i (q n))
  have hL : Tendsto L atTop (𝓝 (hG.toLp G)) := hlim
  have hC (i : X) : CauchySeq (D i) := hsBl_gradient_cauchy hc hW hH q hq hqc hL.cauchySeq i
  choose U hU using fun i => cauchySeq_tendsto_of_complete (hC i)
  obtain ⟨g, hgZero, hgDiff, hgEq⟩ := hsBl_scalar_poisson hc hD hW hH hG q hq hqc hlim U hU
  let u : (X → ℝ) → (Fin 1 → X) → ℝ := fun z I => U (I 0) z
  refine ⟨g, u, hgZero, hgDiff, hgEq, ⟨fun I => hd₂ (I 0), fun I => Lp.memLp (U (I 0)), ?_⟩, ?_⟩
  · intro v hv hvc
    let V (i : X) (z : X → ℝ) := v z (fun _ => i)
    have hV := component_contDiff hv
    have hVc := component_compact hvc
    have hOp (i : X) := vectorOperator_memLp hW hV hVc i
    have hAdj (i : X) := adjPartial_memLp (hW.of_le (by norm_num))
      ((hV i).of_le (by simp)) (hVc i) i
    have he (n : ℕ) :
        (∑ i, inner ℝ (D i n) ((hOp i).toLp (vectorOperator W V i))) =
        ∑ i, inner ℝ (L n) ((hAdj i).toLp (adjPartial W i (V i))) := by
      simp only [D, L, l2_inner_eq_integral (MemLp.coeFn_toLp _) (MemLp.coeFn_toLp _)]
      exact scalar_vector_adjoint hW (hq n) (hqc n) hV hVc
    have ht₁ := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
      (hU i).inner (𝕜 := ℝ) (tendsto_const_nhds (x := (hOp i).toLp (vectorOperator W V i)))
    have ht₂ := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
      hL.inner (𝕜 := ℝ) (tendsto_const_nhds (x := (hAdj i).toLp (adjPartial W i (V i))))
    have heq := tendsto_nhds_unique ht₁ (ht₂.congr fun n => (he n).symm)
    have htest (i : X) : MemLp (V i) 2 μ :=
      (hV i).continuous.memLp_of_hasCompactSupport (hVc i)
    have hIBP (i : X) :
        (∫ z, G z * adjPartial W i (V i) z ∂μ) =
          ∫ z, sitePartial i F₂ z * V i z ∂μ := by
      rw [adjPartial_integral (f := G) (hW.of_le (by norm_num))
        (hF₂.differentiable.sub (differentiable_const m)) ((hV i).of_le (by simp)) (hVc i) i
        (by rw [hg]; exact expGradient_locallyBounded hF₂ i), hg]
    simp_rw [sum_fin_one, hsOperator_one]
    change (∫ z, ∑ i, U i z * vectorOperator W V i z ∂μ) =
      ∫ z, ∑ i, sitePartial i F₂ z * V i z ∂μ
    have hleft (i : X) : Integrable (fun z => U i z * vectorOperator W V i z) μ :=
      (Lp.memLp (U i)).integrable_mul (hOp i)
    have hright (i : X) : Integrable (fun z => sitePartial i F₂ z * V i z) μ :=
      (hd₂ i).integrable_mul (htest i)
    rw [integral_finsetSum _ (fun i _ => hleft i), integral_finsetSum _ (fun i _ => hright i)]
    simp only [l2_inner_eq_integral (ae_eq_refl (fun z => U _ z)) (MemLp.coeFn_toLp _),
      l2_inner_eq_integral (MemLp.coeFn_toLp _) (MemLp.coeFn_toLp _)] at heq
    rw [heq]
    exact Finset.sum_congr rfl fun i _ => hIBP i
  · have he (n : ℕ) :
        inner ℝ (h₁.toLp F₁) (L n) = ∑ i, inner ℝ ((hd₁ i).toLp (sitePartial i F₁)) (D i n) := by
      simp only [L, D, l2_inner_eq_integral (MemLp.coeFn_toLp _) (MemLp.coeFn_toLp _)]
      exact scalar_integral (hW.of_le (by norm_num)) hF₁.differentiable (hq n) (hqc n)
        h₁ (expGradient_locallyBounded hF₁)
    have ht₁ := (tendsto_const_nhds (x := h₁.toLp F₁)).inner (𝕜 := ℝ) hL
    have ht₂ := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
      (tendsto_const_nhds (x := (hd₁ i).toLp (sitePartial i F₁))).inner (𝕜 := ℝ) (hU i)
    have heq := tendsto_nhds_unique ht₁ (ht₂.congr fun n => (he n).symm)
    have hi (i : X) : Integrable (fun z => sitePartial i F₁ z * U i z) μ :=
      (hd₁ i).integrable_mul (Lp.memLp (U i))
    change covariance F₁ F₂ μ = ∫ z, ∑ i, sitePartial i F₁ z * U i z ∂μ
    rw [covariance_eq_sub h₁ h₂, integral_finsetSum _ (fun i _ => hi i)]
    simp only [l2_inner_eq_integral (MemLp.coeFn_toLp _) (MemLp.coeFn_toLp _),
      l2_inner_eq_integral (MemLp.coeFn_toLp _) (ae_eq_refl (fun z => U _ z))] at heq
    rw [← heq]
    simp only [G, mul_sub]
    have hi₀ : Integrable (fun z => F₁ z * F₂ z) μ := h₁.integrable_mul h₂
    have him : Integrable (fun z => F₁ z * m) μ := (h₁.integrable (by norm_num)).mul_const m
    rw [integral_sub hi₀ him, integral_mul_const]
    rfl

public theorem helfferSjostrandCovariance_of (h1 : Phi44.HSInverse.ExistsUnique.Stmt)
    (h2 : Phi44.GibbsLaw.ExpMoments.Stmt) : Phi44.HelfferSjostrand.Covariance.Stmt := by
  intro X _ _ W c hc hW hH
  have hW₂ : ContDiff ℝ 2 W := hW.contDiff.of_le (by simp)
  obtain ⟨hD, hP, hM⟩ := h2 X W c hc hW₂ hH
  have hInv := (h1 X W c hc hW hH).2
  refine ⟨hD, fun F₁ F₂ hF₁ hF₂ => ?_⟩
  obtain ⟨h₁, hd₁⟩ := expGradient_memLp hM hF₁
  obtain ⟨h₂, hd₂⟩ := expGradient_memLp hM hF₂
  refine ⟨h₁, h₂, hd₂, fun u hu => ⟨fun i => (hd₁ i).integrable_mul (hu.memLp (fun _ => i)), ?_⟩⟩
  obtain ⟨_, u₀, _, _, _, hu₀, hcov⟩ := hsBl_covariance_limit hc hD hW₂ hH hF₁ hF₂ h₁ h₂ hd₁ hd₂
  obtain ⟨s, _, huniq, _⟩ := hInv 1 le_rfl _ (fun I => hd₂ (I 0))
  rw [hcov]
  apply integral_congr_ae
  have hae : ∀ i, (fun z => u₀ z (fun _ => i)) =ᵐ[gibbsLaw W] (fun z => u z (fun _ => i)) :=
    fun i => (huniq u₀ hu₀ (fun _ => i)).trans (huniq u hu (fun _ => i)).symm
  filter_upwards [ae_all_iff.mpr hae] with z hz
  exact Finset.sum_congr rfl fun i _ => congrArg (fun t => sitePartial i F₁ z * t) (hz i)

end Phi44.Proofs
