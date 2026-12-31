module

public import Phi44.Proofs.P1.Couple.FourierShift
public import Phi44.Proofs.P1.Couple.MultiplierTransfer
import Mathlib.MeasureTheory.Function.L2Space

/-! Spectral realization and pairing costs for an even Fourier multiplier
on the momentum torus, paper lines 3356–3358. -/

namespace Phi44.Proofs

open MeasureTheory UnitAddTorus Complex
open scoped ENNReal InnerProductSpace ComplexConjugate

/-- Covariance kernel of the characters in a real weighted Fourier space. -/
@[expose] public noncomputable def coupling_spectralKernel
    (μ : Measure (UnitAddTorus (Fin 4))) (w : UnitAddTorus (Fin 4) → ℝ)
    (x y : Site) : ℝ :=
  (∫ p, conj ((w p : ℂ) * mFourier x p) * ((w p : ℂ) * mFourier y p) ∂μ).re

private theorem spectralKernel_symm
    (μ : Measure (UnitAddTorus (Fin 4))) (w : UnitAddTorus (Fin 4) → ℝ)
    (x y : Site) : coupling_spectralKernel μ w x y = coupling_spectralKernel μ w y x := by
  unfold coupling_spectralKernel
  have hc : (conj (∫ p, conj ((w p : ℂ) * mFourier x p) *
      ((w p : ℂ) * mFourier y p) ∂μ)).re =
      (∫ p, conj ((w p : ℂ) * mFourier x p) * ((w p : ℂ) * mFourier y p) ∂μ).re := conj_re _
  rw [← hc, ← integral_conj]
  simp only [map_mul, conj_conj, mul_comm]

private theorem weighted_inner {μ : Measure (UnitAddTorus (Fin 4))}
    (w : UnitAddTorus (Fin 4) → ℝ) (u : Site → Lp ℂ 2 μ)
    (hu : ∀ x, u x =ᵐ[μ] fun p => (w p : ℂ) * mFourier x p)
    (x y : Site) : (⟪u x, u y⟫_ℂ).re = coupling_spectralKernel μ w x y := by
  unfold coupling_spectralKernel
  rw [L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [hu x, hu y] with p hx hy
  rw [hx, hy, RCLike.inner_apply']

private theorem weighted_pair_norm {μ : Measure (UnitAddTorus (Fin 4))}
    (w : UnitAddTorus (Fin 4) → ℝ) (u : Site → Lp ℂ 2 μ)
    (hu : ∀ x, u x =ᵐ[μ] fun p => (w p : ℂ) * mFourier x p) (v : Site →₀ ℝ) :
    ‖v.sum (fun x c => c • u x)‖ ^ 2 = gaussianQuadratic (coupling_spectralKernel μ w) v := by
  have hs (c : ℝ) (f : Lp ℂ 2 μ) : c • f = (c : ℂ) • f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul c f, Lp.coeFn_smul (c : ℂ) f] with p h₁ h₂
    exact h₁.trans (Complex.real_smul.trans h₂.symm)
  simp_rw [hs]
  let z : Lp ℂ 2 μ := v.sum (fun x c => (c : ℂ) • u x)
  have he : ‖z‖ ^ 2 = (⟪z, z⟫_ℂ).re := by
    have hh := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) z
    change ⟪z, z⟫_ℂ = (Complex.ofReal ‖z‖) ^ 2 at hh
    rw [hh, ← ofReal_pow, ofReal_re]
  change ‖z‖ ^ 2 = _
  rw [he]
  simp only [z, gaussianQuadratic, Finsupp.sum, sum_inner, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, weighted_inner w u hu]
  rw [spectralKernel_symm μ w y x]
  ring

private theorem weighted_pair_integral {μ : Measure (UnitAddTorus (Fin 4))}
    (w : UnitAddTorus (Fin 4) → ℝ) (u : Site → Lp ℂ 2 μ)
    (hu : ∀ x, u x =ᵐ[μ] fun p => (w p : ℂ) * mFourier x p) (v : Site →₀ ℝ) :
    ‖v.sum (fun x c => c • u x)‖ ^ 2 =
      ∫ p, ‖v.sum (fun x c => (c : ℂ) * mFourier x p)‖ ^ 2 * w p ^ 2 ∂μ := by
  let z : Lp ℂ 2 μ := v.sum (fun x c => c • u x)
  apply Complex.ofReal_injective
  change ((‖z‖ ^ 2 : ℝ) : ℂ) = _
  have hinner : ⟪z, z⟫_ℂ = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) z
  rw [← hinner, L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  have hu' := ae_all_iff.mpr hu
  have hsmul : ∀ᵐ p ∂μ, ∀ x, (v x • u x : Lp ℂ 2 μ) p = (v x : ℂ) * u x p :=
    ae_all_iff.mpr fun x => (Lp.coeFn_smul (v x) (u x)).mono fun _ h => h.trans Complex.real_smul
  filter_upwards [hu', hsmul, Lp.coeFn_finsetSum v.support (fun x => v x • u x)]
    with p h₁ h₂ h₃
  have hz : z p = (w p : ℂ) * v.sum (fun x c => (c : ℂ) * mFourier x p) := by
    change (↑(∑ x ∈ v.support, v x • u x : Lp ℂ 2 μ) : UnitAddTorus (Fin 4) → ℂ) p = _
    rw [h₃, Finset.sum_apply, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [h₂, h₁]; ring
  have hi : ⟪z p, z p⟫_ℂ = ((‖z p‖ ^ 2 : ℝ) : ℂ) := by
    rw [ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (z p)
  rw [hi, hz, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]

/-- An even bounded multiplier produces a Gaussian field and a stationary
joint realization with the original field. The pairing cost of replacing
the original field is the squared spectral norm of the multiplier change. -/
public theorem coupling_apply_torus_multiplier
    (P : Measure (Field × Field × Field)) [IsProbabilityMeasure P] (hP : IsShiftInvariant P)
    (μ : Measure (UnitAddTorus (Fin 4))) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    (hμ : MeasurePreserving (Neg.neg : UnitAddTorus (Fin 4) → UnitAddTorus (Fin 4)) μ μ)
    (hG : IsCenteredGaussianField (P.map fun t => t.2.2) (coupling_spectralKernel μ (fun _ => 1)))
    (w : UnitAddTorus (Fin 4) → ℝ) (hw : Measurable w) {K : ℝ} (hK : ∀ᵐ p ∂μ, |w p| ≤ K)
    (he : ∀ᵐ p ∂μ, w (-p) = w p) :
    ∃ Y : Field × Field × Field → Field, Measurable Y ∧
      (∀ y : Site, (Y ∘ shiftTriple y) =ᵐ[P] shiftField y ∘ Y) ∧
      IsCenteredGaussianField (P.map Y) (coupling_spectralKernel μ w) ∧
      ∀ v : Site →₀ ℝ, Integrable (fun t => finsuppPairing v (t.2.2 - Y t) ^ 2) P ∧
        (∫ t, finsuppPairing v (t.2.2 - Y t) ^ 2 ∂P) =
        ∫ p, ‖v.sum (fun x c => (c : ℂ) * mFourier x p)‖ ^ 2 * (1 - w p) ^ 2 ∂μ := by
  let : InnerProductSpace ℝ (Lp ℂ 2 μ) := InnerProductSpace.complexToReal
  let a (x : Site) := ContinuousMap.toLp (E := ℂ) 2 μ ℂ (mFourier x)
  have ha (x : Site) : a x =ᵐ[μ] fun p => ((1 : ℝ) : ℂ) * mFourier x p := by
    simpa only [ofReal_one, one_mul] using ContinuousMap.coeFn_toLp (𝕜 := ℂ) μ (mFourier x)
  choose u hu hspan using coupling_even_multiplier_mem_real_fourier_span μ hμ w hw hK he
  choose S hS using coupling_fourier_shift μ
  have hSa (y x : Site) : S y (a x) = a (x + y) :=
    coupling_fourier_shift_on_multiplier μ y x (S y) (hS y) (fun _ => 1) _ _ (ha x) (ha _)
  have hSu (y x : Site) : S y (u x) = u (x + y) :=
    coupling_fourier_shift_on_multiplier μ y x (S y) (hS y) (fun p => (w p : ℂ)) _ _ (hu x) (hu _)
  obtain ⟨Y, z, z₀, hY, hYe, hz, hz₀, _, hd, hGauss⟩ :=
    coupling_realize_spectral_family P hP _ hG a u (weighted_inner (fun _ => 1) a ha)
      hspan (fun y => (S y).toContinuousLinearMap) hSa hSu
  refine ⟨Y, hY, hYe, hGauss _ (spectralKernel_symm μ w) (weighted_pair_norm w u hu), ?_⟩
  intro v
  let d (x : Site) := z₀ x - z x
  have hrep (x : Site) : (fun t : Field × Field × Field => t.2.2 x - Y t x) =ᵐ[P] d x := by
    filter_upwards [hz₀ x, hz x, Lp.coeFn_sub (z₀ x) (z x)] with t h₁ h₂ h₃
    rw [h₁, h₂]
    exact h₃.symm
  have ha' (x : Site) : a x - u x =ᵐ[μ] fun p => ((1 - w p : ℝ) : ℂ) * mFourier x p := by
    filter_upwards [ha x, hu x, Lp.coeFn_sub (a x) (u x)] with p h₁ h₂ h₃
    change _ = _ at h₃
    rw [h₃, Pi.sub_apply, h₁, h₂, ofReal_sub, sub_mul]
  let L : Lp ℝ 2 P := v.sum (fun x c => c • d x)
  have heq : ∀ᵐ t ∂P, finsuppPairing v (t.2.2 - Y t) = L t := by
    have hall : ∀ᵐ t ∂P, ∀ x, t.2.2 x - Y t x = d x t := ae_all_iff.mpr hrep
    have hsmul : ∀ᵐ t ∂P, ∀ x, (v x • d x : Lp ℝ 2 P) t = v x * d x t :=
      ae_all_iff.mpr fun x => Lp.coeFn_smul (v x) (d x)
    filter_upwards [hall, hsmul, Lp.coeFn_finsetSum v.support (fun x => v x • d x)]
      with t h₁ h₂ h₃
    change finsuppPairing v (t.2.2 - Y t) =
      (↑(∑ x ∈ v.support, v x • d x : Lp ℝ 2 P) : (Field × Field × Field) → ℝ) t
    rw [h₃, Finset.sum_apply, finsuppPairing, Finsupp.sum]
    exact Finset.sum_congr rfl fun x _ => by rw [h₂]; exact congrArg (v x * ·) (h₁ x)
  have hsq : ∀ᵐ t ∂P, (L t) ^ 2 = finsuppPairing v (t.2.2 - Y t) ^ 2 :=
    heq.mono fun _ h => congrArg (· ^ 2) h.symm
  refine ⟨(Lp.memLp L).integrable_sq.congr hsq, ?_⟩
  calc
    _ = ‖v.sum (fun x c => c • d x)‖ ^ 2 := by
      change _ = ‖L‖ ^ 2
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hsq] with t h
      rw [Real.inner_apply, ← pow_two, h]
    _ = ‖v.sum (fun x c => c • (a x - u x))‖ ^ 2 := congrArg (· ^ 2) (hd v)
    _ = _ := weighted_pair_integral (fun p => 1 - w p) (fun x => a x - u x) ha' v

end Phi44.Proofs
