module

public import Phi44.Defs.S8a.StepObjectsZ4
public import Phi44.Statements.S7.ReferenceZ4
import Phi44.Proofs.Foundations.Fnd.Contour
import Phi44.Proofs.S8a.Z4Totals.ContourNeighborhood
import Phi44.Proofs.S8a.Z4Totals.LocalIntegral
import Phi44.Proofs.S8a.Z4Totals.MassFourier
import Phi44.Proofs.S8a.Z4Totals.KernelSums
import Phi44.Proofs.S8a.Z4Totals.Series
import Phi44.Proofs.S7.RefZ4Limit.Geometry

/-!
# Differentiating the mass moment at the stiffness endpoints

A fixed complex contour gives locally summable majorants for the derivatives
also outside the stiffness interval. The quantitative estimate inside the
interval uses the real contraction of paper line 1758.
-/

open Filter MeasureTheory Complex
open scoped Topology ContDiff

namespace Phi44.Proofs.Z4Totals

private theorem boxes_eq : momentumBox = brillouinZone := by
  rw [momentumBox, brillouinZone, Set.pi_univ_Icc]

private theorem box_compact : IsCompact momentumBox := isCompact_univ_pi fun _ => isCompact_Icc

private theorem contour_phase_bound {ρ : ℝ} (hρ : 0 ≤ ρ) (x : Site) :
    let v : Fin 4 → ℝ := fun j => if 0 ≤ (x j : ℝ) then ρ else -ρ
    (∀ j, |v j| ≤ ρ) ∧
    ∀ q : Fin 4 → ℝ, ‖exp ((∑ j, shiftedMomentum q v j * (x j : ℂ)) * I)‖ =
      Real.exp (-(ρ * l1Site x)) := by
  intro v
  constructor
  · intro j
    dsimp [v]
    split_ifs <;> simp only [abs_neg, abs_of_nonneg hρ, le_refl]
  · intro q
    rw [norm_exp, mul_I_re, l1Site, Finset.mul_sum]
    apply congrArg (fun r : ℝ => Real.exp (-r))
    rw [im_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [shiftedMomentum, mul_im]
      simp only [intCast_im, mul_zero, zero_add, add_im, ofReal_im, mul_I_im,
        ofReal_re, intCast_re]
      dsimp [v]
      split_ifs with h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg (lt_of_not_ge h)]
        ring

private theorem l1_ge_siteNorm (x : Site) : siteNorm x ≤ l1Site x := by
  unfold siteNorm l1Site
  apply (Real.sqrt_le_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr
  rw [pow_two, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← sq_abs, pow_two]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => abs_nonneg (x j : ℝ))
    (Finset.mem_univ _)) (abs_nonneg _)

private theorem abs_sub_le {u v ρ : ℝ} (h : u ∈ Set.Icc (v - ρ) (v + ρ)) :
    |u - v| ≤ ρ := abs_le.mpr ⟨by linarith only [h.1], by linarith only [h.2]⟩

private theorem shifted_coefficients {b : ℕ} [NeZero b] (m : ℕ) {ν t ρ : ℝ} (hρ : 0 < ρ)
    (hN : ∀ u v : ℝ, |u - ν| ≤ 2 * ρ → |v - t| ≤ 2 * ρ → ∀ q : Fin 4 → ℂ,
        (∀ j, |(q j).im| ≤ 2 * ρ) → clearedDenominator b m u v q ≠ 0) :
    ∃ B > (0 : ℝ), ∀ u ∈ Set.Ioo (ν - ρ) (ν + ρ), ∀ x : Site, ∃ d : ℂ,
      HasDerivAt (fun v => fourierCoeff4 (fun q => clearedMassSymbol b m v t (fun j => (q j : ℂ))) x) d u ∧
      ‖d‖ ≤ B * Real.exp (-ρ * siteNorm x) := by
  let G (p : ℝ × (Fin 4 → ℂ)) := clearedMassSymbol b m p.1 t p.2
  let U := {p : ℝ × (Fin 4 → ℂ) | clearedDenominator b m p.1 t p.2 ≠ 0}
  let g (p : ℝ × (Fin 4 → ℂ)) : (ℝ × ℝ) × (Fin 4 → ℂ) := ((p.1, t), p.2)
  let Y := Set.pi Set.univ (fun _ : Fin 4 => Set.Icc (-ρ) ρ)
  let Q := (fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => shiftedMomentum z.1 z.2)
    '' (momentumBox ×ˢ Y)
  let N := (2 * Real.pi)⁻¹ ^ 4
  have hN₀ : 0 < N := by dsimp [N]; positivity
  have hg : ContDiff ℝ 1 g := by unfold g; fun_prop
  have hU : IsOpen U := isOpen_ne_fun ((clearedDenominator_smooth b m).continuous.comp hg.continuous) continuous_const
  have hG : ContDiffOn ℝ 1 G U := fun p hp =>
    ((clearedMass_smooth b m (g p) hp).comp p hg.contDiffAt).contDiffWithinAt
  have hshift : Continuous (fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => shiftedMomentum z.1 z.2) := by
    apply continuous_pi
    intro j
    unfold shiftedMomentum
    fun_prop
  have hQ : IsCompact Q := (box_compact.prod (isCompact_univ_pi fun _ => isCompact_Icc)).image hshift
  have him (q v : Fin 4 → ℝ) (hv : ∀ j, |v j| ≤ ρ) (j : Fin 4) :
      |(shiftedMomentum q v j).im| ≤ 2 * ρ := by
    simpa only [shiftedMomentum, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add] using
      (hv j).trans (by linarith only [hρ])
  have huv (u : ℝ) (hu : u ∈ Set.Icc (ν - ρ) (ν + ρ)) : |u - ν| ≤ 2 * ρ :=
    (abs_sub_le hu).trans (by linarith only [hρ])
  have ht0 : |t - t| ≤ 2 * ρ := by simp only [sub_self, abs_zero]; positivity
  have hbox : Set.Icc (ν - ρ) (ν + ρ) ×ˢ Q ⊆ U := by
    rintro ⟨u, _⟩ ⟨hu, ⟨q, v⟩, ⟨hq, hv⟩, rfl⟩
    exact hN u t (huv u hu) ht0 _ (him q v fun j => abs_le.mpr (hv j (Set.mem_univ _)))
  obtain ⟨B, hB, hInt⟩ := compact_parameter_integral hU hG hQ hbox
  refine ⟨N * B, mul_pos hN₀ hB, fun u hu x => ?_⟩
  let v : Fin 4 → ℝ := fun j => if 0 ≤ (x j : ℝ) then ρ else -ρ
  let γ (q : Fin 4 → ℝ) := shiftedMomentum q v
  let w (q : Fin 4 → ℝ) := exp ((∑ j, γ q j * (x j : ℂ)) * I)
  have ⟨hv, hw⟩ := contour_phase_bound hρ.le x
  have hγ : Continuous γ := hshift.comp (continuous_id.prodMk continuous_const)
  have hwC : Continuous w := by unfold w; fun_prop
  obtain ⟨_, hd, hb⟩ := hInt γ w u hu hγ.continuousOn
    (fun q hq => ⟨(q, v), ⟨hq, fun j _ => abs_le.mp (hv j)⟩, rfl⟩)
    hwC.continuousOn (Real.exp (-(ρ * l1Site x))) (fun q _ => (hw q).le)
  have he (a : ℝ) (ha : a ∈ Set.Icc (ν - ρ) (ν + ρ)) :
      fourierCoeff4 (fun q => clearedMassSymbol b m a t (fun j => (q j : ℂ))) x =
        (N : ℂ) * ∫ q in momentumBox, w q * G (a, γ q) := by
    have H := (contourShiftPeriodic ρ (clearedMassSymbol b m a t) hρ
      (fun q hq => (clearedMass_holomorphic b m a t q
        (hN a t (huv a ha) ht0 q fun j => (hq j).le)).differentiableWithinAt)
      (fun q _ j => clearedMassSymbol_periodic b m a t q j)).1 x v hv
    simpa only [← boxes_eq, N, w, γ, G, mul_comm (exp _)] using H.2
  have he' : (fun a => (N : ℂ) * ∫ q in momentumBox, w q * G (a, γ q)) =ᶠ[𝓝 u]
      (fun a => fourierCoeff4 (fun q => clearedMassSymbol b m a t (fun j => (q j : ℂ))) x) := by
    have hnh : ∀ᶠ a in 𝓝 u, a ∈ Set.Icc (ν - ρ) (ν + ρ) := Icc_mem_nhds hu.1 hu.2
    exact hnh.mono fun a ha => (he a ha).symm
  refine ⟨_, (hd.const_mul (N : ℂ)).congr_of_eventuallyEq he'.symm, ?_⟩
  rw [norm_mul, norm_real, Real.norm_of_nonneg hN₀.le, mul_assoc]
  refine mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left ?_ hB.le)) hN₀.le
  apply Real.exp_le_exp.mpr
  rw [← neg_mul]
  exact mul_le_mul_of_nonpos_left (l1_ge_siteNorm x) (neg_nonpos.mpr hρ.le)


private theorem cosine_of_coefficients {F : (Fin 4 → ℝ) → ℂ} (x : Site)
    (h₁ : IntegrableOn (fun q => F q * exp (momentumDot q x * I)) momentumBox)
    (h₂ : IntegrableOn (fun q => F q * exp (momentumDot q (-x) * I)) momentumBox) :
    (2 * Real.pi)⁻¹ ^ 4 * (∫ q in momentumBox,
      ((Real.cos (∑ j, q j * (x j : ℝ)) : ℝ) : ℂ) * F q).re =
      (fourierCoeff4 F x + fourierCoeff4 F (-x)).re / 2 := by
  let N := (2 * Real.pi)⁻¹ ^ 4
  have he (q : Fin 4 → ℝ) : (((Real.cos (∑ j, q j * (x j : ℝ)) : ℝ) : ℂ) * F q) =
      (F q * exp (momentumDot q x * I) + F q * exp (momentumDot q (-x) * I)) / 2 := by
    have hm : momentumDot q (-x) = -momentumDot q x := by
      simp only [momentumDot, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]
    rw [hm, ofReal_neg, neg_mul]
    change ((Real.cos (momentumDot q x) : ℝ) : ℂ) * F q = _
    rw [ofReal_cos, cos, neg_mul]
    ring
  simp only [fourierCoeff4, ← boxes_eq]
  simp_rw [he]
  rw [integral_div, integral_add h₁ h₂]
  simp only [add_re, re_ofReal_mul]
  have hdiv (a : ℂ) : (a / 2).re = a.re / 2 := by
    rw [div_eq_mul_inv, mul_comm, ← ofReal_ofNat, ← ofReal_inv, re_ofReal_mul, div_eq_mul_inv, mul_comm]
  rw [hdiv, add_re]
  ring

public theorem mass_moment_differentiable (h : GaussianReference.onZ4.Stmt)
    {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b) (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    DifferentiableAt ℝ (fun u => secondMomentZ4 (refInvDerivTZ4 b m u t)) ν := by
  obtain ⟨ρ, hρ, hρν, hN⟩ := clearedDenominator_near ho m hν ht
  obtain ⟨B, hB, hcoeff⟩ := shifted_coefficients m hρ hN
  let S := Set.Ioo (ν - ρ) (ν + ρ)
  let L (u : ℝ) (x : Site) := fourierCoeff4
    (fun q => clearedMassSymbol b m u t (fun j => (q j : ℂ))) x
  let K (u : ℝ) := refInvDerivTZ4 b m u t
  have hS : S ∈ 𝓝 ν := Ioo_mem_nhds (by linarith) (by linarith)
  have hνS : ν ∈ S := mem_of_mem_nhds hS
  have hK (u : ℝ) (hu : u ∈ S) (x : Site) : K u x = (L u x + L u (-x)).re / 2 := by
    have hu₀ : 0 < u := by linarith only [hu.1, hρν, hρ]
    have huρ := abs_sub_le ⟨hu.1.le, hu.2.le⟩
    have huu : |u - ν| ≤ 2 * ρ := huρ.trans (by linarith only [hρ])
    have hv (v : ℝ) (hv : v ∈ Set.Icc (t - ρ) (t + ρ)) (q : Fin 4 → ℝ) (_ : q ∈ momentumBox) :
        clearedDenominator b m u v (fun j => (q j : ℂ)) ≠ 0 :=
      hN u v huu ((abs_sub_le hv).trans (by linarith only [hρ])) _ fun j => by simp [hρ.le]
    have hF : ContinuousOn (fun q : Fin 4 → ℝ => clearedMassSymbol b m u t (fun j => (q j : ℂ))) momentumBox := by
      intro q hq
      let g (q : Fin 4 → ℝ) : (ℝ × ℝ) × (Fin 4 → ℂ) := ((u, t), fun j => q j)
      have hg : Continuous g := continuous_const.prodMk
        (continuous_pi fun j => continuous_ofReal.comp (continuous_apply j))
      have hc := (clearedMass_smooth b m (g q) (hv t (by constructor <;> linarith) q hq)).continuousAt
      have hh : ContinuousAt ((fun p : (ℝ × ℝ) × (Fin 4 → ℂ) =>
          clearedMassSymbol b m p.1.1 p.1.2 p.2) ∘ g) q :=
        ContinuousAt.comp (f := g) hc hg.continuousAt
      exact hh.continuousWithinAt
    have hi (y : Site) : IntegrableOn (fun q => clearedMassSymbol b m u t (fun j => (q j : ℂ)) *
        exp (momentumDot q y * I)) momentumBox := by
      have hc : Continuous (fun q => exp (momentumDot q y * I)) := by unfold momentumDot; fun_prop
      exact (hF.mul hc.continuousOn).integrableOn_compact box_compact
    exact (mass_integral_local ho m hu₀ ht.1 hρ hv x).trans (cosine_of_coefficients x (hi x) (hi (-x)))
  have hKd (u : ℝ) (hu : u ∈ S) (x : Site) : ∃ d : ℝ,
      HasDerivAt (fun v => K v x) d u ∧ |d| ≤ B * Real.exp (-ρ * siteNorm x) := by
    obtain ⟨d₁, hd₁, hb₁⟩ := hcoeff u hu x
    obtain ⟨d₂, hd₂, hb₂⟩ := hcoeff u hu (-x)
    have hH := (reCLM.hasFDerivAt.comp_hasDerivAt u (hd₁.add hd₂)).div_const (2 : ℝ)
    have hEq : (fun v => K v x) =ᶠ[𝓝 u] (fun v => (L v x + L v (-x)).re / 2) := by
      have hnh : ∀ᶠ v in 𝓝 u, v ∈ S := Ioo_mem_nhds hu.1 hu.2
      exact hnh.mono fun v hv => hK v hv x
    refine ⟨(d₁ + d₂).re / 2, hH.congr_of_eventuallyEq hEq, ?_⟩
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    rw [refZ4_siteNorm_neg] at hb₂
    exact (abs_re_le_norm _).trans ((norm_add_le _ _).trans (by linarith only [hb₁, hb₂]))
  have hδ (u : ℝ) (hu : u ∈ S) (x : Site) : DifferentiableAt ℝ (fun v => K v x) u ∧
      ‖deriv (fun v => K v x) u‖ ≤ B * Real.exp (-ρ * siteNorm x) := by
    obtain ⟨d, hd, hb⟩ := hKd u hu x
    rw [hd.deriv, Real.norm_eq_abs]
    exact ⟨hd.differentiableAt, hb⟩
  let f (x : Site) (u : ℝ) := (x 0 : ℝ) ^ 2 * K u x
  let f' (x : Site) (u : ℝ) := (x 0 : ℝ) ^ 2 * deriv (fun v => K v x) u
  let W (x : Site) := B * (8 / ρ ^ 2) * Real.exp (-(ρ / 2) * siteNorm x)
  have hW : Summable W := by
    simpa only [W, sub_zero] using (refZ4_exp_summable (half_pos hρ) 0).mul_left (B * (8 / ρ ^ 2))
  have hW' (x : Site) (u : ℝ) (hu : u ∈ S) : ‖f' x u‖ ≤ W x := by
    rw [show f' x u = _ from rfl, norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (x 0 : ℝ) ^ 2 * (B * Real.exp (-ρ * siteNorm x)) :=
        mul_le_mul_of_nonneg_left (hδ u hu x).2 (sq_nonneg _)
      _ = B * ((x 0 : ℝ) ^ 2 * Real.exp (-ρ * siteNorm x)) := by ring
      _ ≤ _ := by
        unfold W
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (weighted_exp_bound hρ x) hB.le
  have hder (x : Site) (u : ℝ) (hu : u ∈ S) : HasDerivAt (f x) (f' x u) u :=
    (hδ u hu x).1.hasDerivAt.const_mul _
  obtain ⟨c, hc, A, hA, hg⟩ := h
  have hf₀ : Summable fun x => f x ν := weighted_summable hA.le hc fun x => by
    have H := (hg b hb ho m ν hν t ht).2.2.2.2.1 x
    change |derivWithin (fun t' => refInvZ4 b m ν t' x) (Set.Ici 0) t| ≤ _
    linarith only [H, abs_nonneg (refInvZ4 b m ν t x),
      abs_nonneg (deriv (fun u => refInvZ4 b m u t x) ν)]
  have hs : Convex ℝ S := convex_Ioo _ _
  have hf (u : ℝ) (hu : u ∈ S) : Summable fun x => f x u := by
    have hdiff : Summable (fun x => f x u - f x ν) :=
      (hW.mul_right ‖u - ν‖).of_norm_bounded fun x =>
        hs.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun v hv => (hder x v hv).hasDerivWithinAt) (hW' x) hνS hu
    exact (hdiff.add hf₀).congr fun x => sub_add_cancel _ _
  have hh := hasDerivWithinAt_tsum_on_convex hs hνS hW hf
    (fun x u hu => (hder x u hu).hasDerivWithinAt) hW'
  exact (hh.hasDerivAt hS).differentiableAt

end Phi44.Proofs.Z4Totals
