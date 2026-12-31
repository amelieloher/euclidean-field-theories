module

public import SigmaModel.Proofs.Grad.VelocityExpansion.QuadraticMoments

/-!
# The pair expansion for GradVelocityExpansion
P2:L3376–3379. The area of the coordinate difference retains its signed covariance.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GradVelocityExpansion

open Bg Grad GradVelocityPositiveForms

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}

theorem difference_covariance {Z W : Ω → Amb (d+1)} (hZ : MemLp Z 2 μ) (hW : MemLp W 2 μ)
    {e : Amb (d+1)} {c₁ c₂ c₃ E₁ E₂ E₃ : ℝ}
    (h₁ : ∀ s : Amb (d+1), ‖s‖ ≤ 1 →
      |(∫ z, inner ℝ s (Z z)^2 ∂μ) - c₁ * inner ℝ s (spinProj e s)| ≤ E₁)
    (h₂ : ∀ s : Amb (d+1), ‖s‖ ≤ 1 →
      |(∫ z, inner ℝ s (W z)^2 ∂μ) - c₂ * inner ℝ s (spinProj e s)| ≤ E₂)
    (h₃ : ∀ s : Amb (d+1), ‖s‖ ≤ 1 →
      |(∫ z, inner ℝ s (Z z) * inner ℝ s (W z) ∂μ) - c₃ * inner ℝ s (spinProj e s)| ≤ E₃)
    (s : Amb (d+1)) (hs : ‖s‖ ≤ 1) :
    |(∫ z, inner ℝ s (W z-Z z)^2 ∂μ) -
      (c₁+c₂-2*c₃) * inner ℝ s (spinProj e s)| ≤ E₁+E₂+2*E₃ := by
  have hz : MemLp (fun z => inner ℝ s (Z z)) 2 μ := hZ.const_inner s
  have hw : MemLp (fun z => inner ℝ s (W z)) 2 μ := hW.const_inner s
  have iz := (hz.integrable_mul hz).congr (ae_of_all μ fun _ => (pow_two _).symm)
  have iw := (hw.integrable_mul hw).congr (ae_of_all μ fun _ => (pow_two _).symm)
  have ix : Integrable (fun z => 2 * (inner ℝ s (Z z) * inner ℝ s (W z))) μ :=
    (hz.integrable_mul hw).const_mul (2 : ℝ)
  have izw : Integrable (fun z => inner ℝ s (Z z)^2+inner ℝ s (W z)^2) μ := iz.add iw
  have hfun : (fun z => inner ℝ s (W z-Z z)^2) =
      fun z => inner ℝ s (Z z)^2 + inner ℝ s (W z)^2 -
        2 * (inner ℝ s (Z z) * inner ℝ s (W z)) := by
    funext z
    rw [inner_sub_right]
    ring
  rw [hfun, integral_sub izw ix, integral_add iz iw, integral_const_mul]
  set p := inner ℝ s (spinProj e s)
  set a := ∫ z, inner ℝ s (Z z)^2 ∂μ
  set b := ∫ z, inner ℝ s (W z)^2 ∂μ
  set c := ∫ z, inner ℝ s (Z z) * inner ℝ s (W z) ∂μ
  change |a+b-2*c-(c₁+c₂-2*c₃)*p| ≤ _
  rw [show a+b-2*c-(c₁+c₂-2*c₃)*p = (a-c₁*p)+(b-c₂*p)-2*(c-c₃*p) by ring]
  refine (abs_sub ..).trans (add_le_add ((abs_add_le ..).trans
    (add_le_add (h₁ s hs) (h₂ s hs))) ?_)
  rw [abs_mul, abs_two]
  exact mul_le_mul_of_nonneg_left (h₃ s hs) (by norm_num)

theorem area_covariance {Z : Ω → Amb (d+1)} (hZ : MemLp Z 2 μ)
    {e u : Amb (d+1)} (he : ‖e‖ = 1) (hu : inner ℝ e u = 0) {c E : ℝ}
    (h : ∀ s : Amb (d+1),
      |(∫ z, inner ℝ s (Z z)^2 ∂μ) - c * inner ℝ s (spinProj e s)| ≤ E * ‖s‖^2) :
    |(∫ z, area u (Z z) ∂μ) - (d-1 : ℝ)*c*‖u‖^2| ≤ ((d : ℝ)+2)*E*‖u‖^2 := by
  have htr := covariance_trace hZ he (c := c) (E := E) fun s hs => by
    have hE : 0 ≤ E := by
      have h₀ := (abs_nonneg _).trans (h e)
      rwa [he, one_pow, mul_one] at h₀
    exact (h s).trans (mul_le_of_le_one_right hE (pow_le_one₀ (norm_nonneg _) hs))
  push_cast at htr
  ring_nf at htr
  have hp : spinProj e u = u := by simp [spinProj, hu]
  have hui := h u
  rw [hp, real_inner_self_eq_norm_sq] at hui
  have hz : Integrable (fun z => ‖Z z‖^2) μ := hZ.integrable_norm_pow (by decide)
  have hw : MemLp (fun z => inner ℝ u (Z z)) 2 μ := hZ.const_inner u
  have hi := (hw.integrable_mul hw).congr (ae_of_all μ fun _ => (pow_two _).symm)
  simp only [area, integral_sub (hz.const_mul _) hi, integral_const_mul]
  set a := ∫ z, ‖Z z‖^2 ∂μ
  set b := ∫ z, inner ℝ u (Z z)^2 ∂μ
  rw [show ‖u‖^2*a-b-(d-1 : ℝ)*c*‖u‖^2 =
      ‖u‖^2*(a-d*c)-(b-c*‖u‖^2) by ring]
  refine (abs_sub ..).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg ‖u‖)]
  have hh : |a-d*c| ≤ (1+(d : ℝ))*E := by
    convert htr using 1 <;> ring_nf
  have ht := mul_le_mul_of_nonneg_left hh (sq_nonneg ‖u‖)
  linarith only [ht, hui, show
    ‖u‖^2*((1+(d : ℝ))*E)+E*‖u‖^2 = ((d : ℝ)+2)*E*‖u‖^2 by ring]

theorem integral_area_translate [IsProbabilityMeasure μ] {Z : Ω → Amb (d+1)}
    (hZ : MemLp Z 2 μ) (u a : Amb (d+1)) :
    |(∫ z, area u (a+Z z) ∂μ) - (area u a + ∫ z, area u (Z z) ∂μ)| ≤
      4 * ‖u‖^2 * ‖a‖ * ‖∫ z, Z z ∂μ‖ := by
  have hZi := hZ.integrable (by norm_num)
  have hz : Integrable (fun z => ‖Z z‖^2) μ := hZ.integrable_norm_pow (by decide)
  have hw : MemLp (fun z => inner ℝ u (Z z)) 2 μ := hZ.const_inner u
  have hu := (hw.integrable_mul hw).congr (ae_of_all μ fun _ => (pow_two _).symm)
  have hi : Integrable (fun z => area u (Z z)) μ := (hz.const_mul _).sub hu
  let k := fun z => 2*‖u‖^2*inner ℝ a (Z z) - 2*inner ℝ u a * inner ℝ u (Z z)
  have hk : Integrable k μ := ((hZ.const_inner a).integrable (by norm_num) |>.const_mul _).sub
    ((hw.integrable (by norm_num)).const_mul _)
  have hf : (fun z => area u (a+Z z)) = fun z => area u a + area u (Z z) + k z := by
    funext z
    simp only [area, norm_add_sq_real, inner_add_right, k]
    ring
  have hj : Integrable (fun z => area u a + area u (Z z)) μ := (integrable_const _).add hi
  rw [hf, integral_add hj hk, integral_add (integrable_const _) hi]
  simp only [integral_const, probReal_univ, one_smul, add_sub_cancel_left]
  have he : (∫ z, k z ∂μ) =
      2*‖u‖^2 * inner ℝ a (∫ z, Z z ∂μ) -
        2*inner ℝ u a * inner ℝ u (∫ z, Z z ∂μ) := by
    unfold k
    rw [integral_sub (((hZ.const_inner a).integrable (by norm_num)).const_mul _)
      ((hw.integrable (by norm_num)).const_mul _)]
    simp only [integral_const_mul, integral_inner hZi]
  rw [he]
  refine (abs_sub ..).trans ?_
  simp only [abs_mul, abs_two, abs_of_nonneg (sq_nonneg ‖u‖)]
  have h₁ := abs_real_inner_le_norm a (∫ z, Z z ∂μ)
  have h₂ := abs_real_inner_le_norm u a
  have h₃ := abs_real_inner_le_norm u (∫ z, Z z ∂μ)
  calc
    _ ≤ 2*‖u‖^2*(‖a‖*‖∫ z, Z z ∂μ‖) + 2*(‖u‖*‖a‖)*(‖u‖*‖∫ z, Z z ∂μ‖) := by
      gcongr
    _ = _ := by ring

end SigmaModel.GradVelocityExpansion
