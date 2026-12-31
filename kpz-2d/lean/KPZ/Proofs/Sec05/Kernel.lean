module

public import KPZ.Statements.Sec05.Kernel
public import KPZ.Statements.Sec05.Background
import KPZ.Proofs.Sec05.Kernel.FormBounds
import KPZ.Proofs.Sec05.Kernel.Lifts
import KPZ.Proofs.Sec05.Kernel.Potential
import KPZ.Proofs.Sec05.Kernel.RateIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import KPZ.Proofs.Sec05.ContactSquare.PeriodicPotential

/-!
# Proposition 5.6: one factor per close pair at each end

The Gaussian form bounds the logarithmic growth of the kernel ratio along the
free bridge. Integrating the leading term in each half gives the factor for
each pair at the corresponding endpoint. The bounds are uniform over all lifts
and so sum to the free torus heat kernel.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

namespace KPZ

open Kernel

/-- Proposition 5.6, using the Gaussian pair form and Feynman–Kac regularity. -/
public theorem kernelCloseFactors_of (h1 : KPZ.GaussianPairForm.Stmt)
    (h2 : KPZ.Foundations.FeynmanKacRegularity.Stmt) : KPZ.KernelCloseFactors.Stmt := by
  intro η n hn
  obtain ⟨ugauss, C, hugauss, hgauss⟩ := h1 η n hn
  obtain ⟨v₁, hv₁, hdisk⟩ := exists_coupling_identity η
  obtain ⟨B, hB, hVbounds⟩ := pairSumPotential_bounds η n
  let C' := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  obtain ⟨K, hK, htime⟩ := exists_bridge_rate_bound n hB hC'
  let u₀ := min 1 (min v₁ ugauss)
  have hu₀ : 0 < u₀ := lt_min zero_lt_one (lt_min hv₁ hugauss)
  refine ⟨u₀, Real.exp K, hu₀, ?_⟩
  intro d v hw l hl hlt T hdT hT₁ Z X
  let u := referenceCoupling η d v
  have hu : 0 < u := hw.coupling_pos
  have hu₁ : u ≤ 1 := hw.coupling_le.trans (min_le_left _ _)
  have huG : u ≤ ugauss :=
    hw.coupling_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hv : v ≤ v₁ := (strength_le hw).trans
    (hw.coupling_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hscale (r : ℝ) (hr : r ∈ Icc d 1) :
      WeakCoupling η u₀ (d / r) v ∧
        referenceCoupling η (d / r) v * gammaFactor η d v r = u :=
    coupling_at_radius hw hr.1 hr.2 (fun hd₀ hd₁ hpole => hdisk hw.v_pos hv hd₀ hd₁ hpole)
  have hwG : WeakCoupling η ugauss d v := { hw with coupling_le := huG }
  have hL : 1 ≤ l.toReal := by exact_mod_cast ENNReal.toReal_mono hlt.ne hl
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hT := (sq_pos_of_pos hw.d_pos).trans_le hdT
  let V := pairSumPotential η d v l (n := n)
  let M := B * v / d ^ 2
  have hM : 0 ≤ M := by dsimp only [M]; exact div_nonneg (mul_nonneg hB hw.v_pos.le) (sq_nonneg _)
  have hV : ContDiff ℝ (⊤ : ℕ∞) V := KPZ.ContactSquare.pairSumPotential_contDiff η hw.d_pos hl₀ n
  have hVb (y : Fin n → Plane) : 0 ≤ V y ∧ V y ≤ M := hVbounds hw.d_pos hw.d_le_one hw.v_pos.le hl y
  obtain ⟨κ, hker, hκ₀, hκc, hκs, hκb, hκt⟩ :=
    h2 n V hV (fun j => pairSumPotential_deriv_bound η hw.d_pos hl₀ hlt n j)
  let k (s : ℝ) (y : Fin n → Plane) := κ s Z y
  have hkc : ContinuousOn (fun p : ℝ × (Fin n → Plane) => k p.1 p.2) (Ici 0 ×ˢ univ) := by
    exact hκc.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
      fun _ hp => ⟨hp.1, mem_univ _⟩
  have hkOne (s : ℝ) (hs : 0 < s) (y : Fin n → Plane) : 1 ≤ k s y :=
    one_le_kernelRatio V hV.continuous (fun y => (hVb y).1) hs Z y (hker s hs Z y).1
      (hker s hs Z y).2
  obtain ⟨A₀, hb₀⟩ := hκb 0 T
  obtain ⟨A₁, hb₁⟩ := hκb 1 T
  obtain ⟨A₂, hb₂⟩ := hκb 2 T
  let B₀ := max A₀ 1
  have hA₁ : 0 ≤ A₁ := (norm_nonneg _).trans (hb₁ T ⟨hT, le_rfl⟩ Z 0)
  have hA₂ : 0 ≤ A₂ := (norm_nonneg _).trans (hb₂ T ⟨hT, le_rfl⟩ Z 0)
  have hk₀ (s : ℝ) (hs : s ∈ Icc 0 T) (y : Fin n → Plane) : ‖k s y‖ ≤ B₀ := by
    rcases hs.1.eq_or_lt with h | h
    · rw [← h]
      change ‖κ 0 Z y‖ ≤ _
      rw [hκ₀, norm_one]
      exact le_max_right _ _
    · have hh := hb₀ s ⟨h, hs.2⟩ Z y
      rw [norm_iteratedFDeriv_zero] at hh
      exact hh.trans (le_max_left _ _)
  have hk1 (s : ℝ) (hs : s ∈ Ioo 0 T) (y : Fin n → Plane) : ‖fderiv ℝ (k s) y‖ ≤ A₁ := by
    have hh := hb₁ s ⟨hs.1, hs.2.le⟩ Z y
    rwa [norm_iteratedFDeriv_one] at hh
  have hk2 (s : ℝ) (hs : s ∈ Ioo 0 T) (y : Fin n → Plane) : ‖iteratedFDeriv ℝ 2 (k s) y‖ ≤ A₂ :=
    hb₂ s ⟨hs.1, hs.2.le⟩ Z y
  have hkC (s : ℝ) (hs : s ∈ Icc 0 T) : Continuous (k s) := by
    rcases hs.1.eq_or_lt with h | h
    · rw [← h]
      have hh : k 0 = fun _ => 1 := funext (hκ₀ Z)
      rw [hh]
      exact continuous_const
    · exact (hκs s h Z).continuous
  have hlift (Y : Fin n → Plane) :
      k T Y ≤ Real.exp K * (endpointFactors η d v l T Z * endpointFactors η d v l T Y) := by
    let r := width T
    let g := bridgeRatio k T Z Y
    let W (s : ℝ) (x : Fin n → Plane) := V (bridgePoint T Z Y s x)
    let F (s : ℝ) := logGaussianNorm (g s)
    let D := deriv F
    have hWc (s : ℝ) : Continuous (W s) := hV.continuous.comp
      (continuous_const.add (continuous_const_smul _))
    have hWb (s : ℝ) (x : Fin n → Plane) : 0 ≤ W s x ∧ W s x ≤ M := hVb _
    have hgC (s : ℝ) (hs : s ∈ Ioo 0 T) : ContDiff ℝ (⊤ : ℕ∞) (g s) :=
      contDiff_bridgeRatio_space T Z Y s (hκs s hs.1 Z)
    have hg0 (s : ℝ) (hs : s ∈ Icc 0 T) (x : Fin n → Plane) : ‖g s x‖ ≤ B₀ := hk₀ s hs _
    have hgOne (s : ℝ) (hs : s ∈ Icc 0 T) (x : Fin n → Plane) : 1 ≤ g s x := by
      rcases hs.1.eq_or_lt with h | h
      · rw [← h]
        exact le_of_eq (hκ₀ Z _).symm
      · exact hkOne s h _
    have hg1r (s : ℝ) (hs : s ∈ Ioo 0 T) (x : Fin n → Plane) :
        ‖fderiv ℝ (g s) x‖ ≤ r s * A₁ := by
      change ‖fderiv ℝ (bridgeRatio k T Z Y s) x‖ ≤ _
      rw [fderiv_bridgeRatio_space, norm_smul, Real.norm_of_nonneg (width_nonneg T s)]
      exact mul_le_mul_of_nonneg_left (hk1 s hs _) (width_nonneg T s)
    have hg1 (s : ℝ) (hs : s ∈ Ioo 0 T) (x : Fin n → Plane) :
        ‖fderiv ℝ (g s) x‖ ≤ A₁ := (hg1r s hs x).trans
      (mul_le_of_le_one_left hA₁ ((width_le_half hT hT₁).trans (by norm_num)))
    have hg2 (s : ℝ) (hs : s ∈ Ioo 0 T) (x : Fin n → Plane) :
        ‖iteratedFDeriv ℝ 2 (g s) x‖ ≤ A₂ := by
      change ‖iteratedFDeriv ℝ 2 (bridgeRatio k T Z Y s) x‖ ≤ _
      rw [norm_iteratedFDeriv_bridgeRatio_space T Z Y s x
        ((hκs s hs.1 Z).of_le (by norm_num))]
      exact (mul_le_mul_of_nonneg_left (hk2 s hs _) (sq_nonneg _)).trans
        (mul_le_of_le_one_left hA₂ (pow_le_one₀ (width_nonneg T s)
          ((width_le_half hT hT₁).trans (by norm_num))))
    have hEq (s : ℝ) (hs : s ∈ Ioo 0 T) (y : Fin n → Plane) :=
      hasDerivAt_bridgeRatio V hs.1 hs.2 Z Y y hkc
        (fun τ hτ => (hκs τ hτ.1 Z).of_le (by norm_num)) hA₂ hk1 hk2
        (hκt s hs.1 Z)
    have hDer (s : ℝ) (hs : s ∈ Ioo 0 T) :
        HasDerivAt F ((∫ y, (2 * r s ^ 2 * W s y * g s y ^ 2 -
            ∑ i, ‖particleGradient (g s) y i‖ ^ 2) ∂stdGaussianConfig n) /
          (2 * r s ^ 2 * gaussianMass (g s))) s :=
      hasDerivAt_logGaussianNorm g W hs (continuous_width T)
        (fun _ ht => width_pos ht.1 ht.2) (fun τ ht => (hgC τ ht).of_le (by norm_num))
        (fun τ ht => hg0 τ ⟨ht.1.le, ht.2.le⟩) hg1 hg2 (fun τ _ => hWc τ)
        (fun τ _ y => by rw [Real.norm_of_nonneg (hWb τ y).1]; exact (hWb τ y).2)
        (hgOne s ⟨hs.1.le, hs.2.le⟩) hEq
    have hDlim (s : ℝ) (hs : s ∈ Ioo 0 T) : -(n : ℝ) * A₁ ^ 2 / 2 ≤ D s ∧ D s ≤ M := by
      change -(n : ℝ) * A₁ ^ 2 / 2 ≤ deriv F s ∧ deriv F s ≤ M
      rw [(hDer s hs).deriv]
      exact gaussianRate_bounds (width_pos hs.1 hs.2) ((hgC s hs).of_le (by norm_num))
        (hWc s) hM (hWb s) (hg0 s ⟨hs.1.le, hs.2.le⟩)
        (hgOne s ⟨hs.1.le, hs.2.le⟩) (hg1r s hs)
    have hDi : IntervalIntegrable D volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      change Integrable D (volume.restrict (Ioc 0 T))
      rw [← restrict_Ioo_eq_restrict_Ioc]
      have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      apply Integrable.mono' (integrable_const (M + (n : ℝ) * A₁ ^ 2 / 2))
        (measurable_deriv F).aestronglyMeasurable
      apply (ae_restrict_mem measurableSet_Ioo).mono
      intro s hs
      have hh := hDlim s hs
      have hn : 0 ≤ (n : ℝ) * A₁ ^ 2 / 2 := by positivity
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith only [hh.1, hh.2, hM, hn]
    have hFc : ContinuousOn F (Icc 0 T) :=
      continuousOn_logGaussianNorm
        (fun y => (continuousOn_bridgeRatio_time hkc T Z Y y).mono fun _ hs => hs.1)
        (fun τ ht => (hkC τ ht).comp (continuous_const.add (continuous_const_smul _)))
        hg0 hgOne
    have hDlarge (s : ℝ) (hs : s ∈ Ioo 0 T) (hds : d ≤ r s) :
        D s ≤ (∑ i, ∑ j ∈ Finset.Ioi i,
          leadingRate η d v l (r s) (centre T Z Y s i - centre T Z Y s j)) +
          formErrorRate η d v C' (r s) := by
      obtain ⟨q, hq, hq₀, hq₁⟩ := bounded_smoothJet_mem_closure (hgC s hs) B₀ A₁
        (hg0 s ⟨hs.1.le, hs.2.le⟩) (hg1 s hs)
      let R := r s
      let m := centre T Z Y s
      let ur := referenceCoupling η (d / R) v
      let S := ∑ i, ∑ j ∈ Finset.Ioi i, periodicGaussSum l R (m i - m j)
      let E := gaussianMass (g s)
      let N := ∫ y, (2 * R ^ 2 * W s y * g s y ^ 2 -
        ∑ i, ‖particleGradient (g s) y i‖ ^ 2) ∂stdGaussianConfig n
      have hR : 0 < R := width_pos hs.1 hs.2
      have hR₁ : R ≤ 1 / 2 := width_le_half hT hT₁
      have hE : 0 < E := zero_lt_one.trans_le (gaussianMass_one_le (hgC s hs).continuous
        (hg0 s ⟨hs.1.le, hs.2.le⟩) (hgOne s ⟨hs.1.le, hs.2.le⟩))
      have hEeq : (∫ y, q.1 y ^ 2 ∂stdGaussianConfig n) = E :=
        integral_congr_ae (hq₀.mono fun _ he => congrArg (fun x : ℝ => x ^ 2) he)
      have hNeq :
          (∫ y, (2 * (R ^ 2 * pairSumPotential η d v l (m + R • y)) * q.1 y ^ 2 -
            ∑ i, ‖q.2 y i‖ ^ 2) ∂stdGaussianConfig n) = N := by
        apply integral_congr_ae
        filter_upwards [hq₀, hq₁] with y h₀y h₁y
        simp only [h₀y, h₁y, W, V, bridgePoint, R, r, m]
        ring
      have Fbound := hgauss d v hwG l hl hlt R hds hR₁ m q hq
      dsimp only at Fbound
      rw [hEeq, hNeq] at Fbound
      change N ≤ (ur / (2 * Real.pi) * S + C * ur ^ 2 + C * ur * d ^ 2 / R ^ 2) * E at Fbound
      have huR := (hscale R ⟨hds, hR₁.trans (by norm_num)⟩).1.coupling_pos
      have hmax : ur / (2 * Real.pi) * S + C * ur ^ 2 + C * ur * d ^ 2 / R ^ 2 ≤
          ur / (2 * Real.pi) * S + (C' * ur ^ 2 + C' * ur * d ^ 2 / R ^ 2) := by
        have hₐ := mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg ur)
        have hᵦ := mul_le_mul_of_nonneg_right (le_max_left C 0) (show 0 ≤ ur * d ^ 2 / R ^ 2 by
          exact div_nonneg (mul_nonneg huR.le (sq_nonneg _)) (sq_nonneg _))
        calc
          _ = ur / (2 * Real.pi) * S + (C * ur ^ 2 + C * (ur * d ^ 2 / R ^ 2)) := by ring
          _ ≤ ur / (2 * Real.pi) * S + (C' * ur ^ 2 + C' * (ur * d ^ 2 / R ^ 2)) :=
            add_le_add_right (add_le_add hₐ hᵦ) _
          _ = _ := by ring
      let Λ := ur / (2 * Real.pi) * S + (C' * ur ^ 2 + C' * ur * d ^ 2 / R ^ 2)
      have hd' : D s = N / (2 * R ^ 2 * E) := (hDer s hs).deriv
      rw [hd']
      calc
        _ ≤ Λ * E / (2 * R ^ 2 * E) :=
          div_le_div_of_nonneg_right (Fbound.trans (mul_le_mul_of_nonneg_right hmax hE.le))
            (by positivity)
        _ = Λ / (2 * R ^ 2) := by field_simp [hE.ne']
        _ = _ := by
          dsimp only [Λ, S, leadingRate, formErrorRate]
          rw [add_div, Finset.mul_sum, Finset.sum_div]
          simp_rw [Finset.mul_sum, Finset.sum_div]
          rfl
    have ht := htime hL hw hdT hT₁ hscale Z Y D hDi
      (fun s hs _ => (hDlim s hs).2) hDlarge
    have hFTC : (∫ s in (0 : ℝ)..T, D s) = F T - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hFc
        (fun s hs => (hDer s hs).congr_deriv ((hDer s hs).deriv.symm)) hDi
    rw [hFTC] at ht
    have hF0 : F 0 = 0 := by
      have hh : g 0 = fun _ => 1 := funext fun _ => hκ₀ Z _
      change logGaussianNorm (g 0) = 0
      rw [hh, logGaussianNorm_const, Real.log_one]
    have hFT : F T = Real.log (k T Y) := by
      have hh : g T = fun _ => k T Y := funext fun x => by
        change k T (bridgePoint T Z Y T x) = _
        rw [bridgePoint, centre_end hT.ne', width_end, zero_smul, add_zero]
      change logGaussianNorm (g T) = _
      rw [hh, logGaussianNorm_const]
    rw [hFT, hF0, sub_zero] at ht
    have hpZ := endpointFactors_pos l hw hT₁ Z
    have hpY := endpointFactors_pos l hw hT₁ Y
    have hlog := ht.trans (add_le_add_left
      (add_le_add_left (mul_le_of_le_one_right hK hu₁) _) _)
    have he := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (zero_lt_one.trans_le (hkOne T hT Y)), Real.exp_add, Real.exp_add,
      Real.exp_log hpZ, Real.exp_log hpY, mul_assoc] at he
    exact he
  let A := Real.exp K * (endpointFactors η d v l T Z * endpointFactors η d v l T X)
  have hA : 0 ≤ A := mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (endpointFactors_pos l hw hT₁ Z).le (endpointFactors_pos l hw hT₁ X).le)
  have htorus := attractedKernel_le_of_lifts η (zero_lt_one.trans_le hL) hT Z X hA (by
    intro β
    let Y : Fin n → Plane := fun i => X i + (β i : Plane)
    rw [(hker T hT Z Y).2]
    have hY : endpointFactors η d v l T Y = endpointFactors η d v l T X :=
      endpointFactors_lift η d v l T X β
    have hmul := hlift Y
    rw [hY] at hmul
    apply ENNReal.ofReal_le_ofReal
    have hprod : 0 ≤ ∏ i, heatKernel T (Y i - Z i) := by
      apply Finset.prod_nonneg
      intro i _
      unfold heatKernel
      positivity
    have hh := mul_le_mul_of_nonneg_left hmul hprod
    change (∏ i, heatKernel T (Y i - Z i)) * k T Y ≤ _
    have hy (i : Fin n) : Y i - Z i = X i - Z i + (β i : Plane) := by dsimp only [Y]; abel
    simpa only [hy, mul_comm A] using hh)
  rw [← endpointFactors_mul]
  simpa only [A, ← mul_assoc, mul_right_comm (Real.exp K)] using htorus

end KPZ
