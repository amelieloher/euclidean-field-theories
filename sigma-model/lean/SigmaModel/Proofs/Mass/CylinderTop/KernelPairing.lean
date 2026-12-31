module

public import SigmaModel.Defs.Mass.Cylinder
public import SigmaModel.Proofs.Excess.Replacement.EndpointIntegral
public import SigmaModel.Proofs.Bg.Oper.Kernels.Adjoint

/-! Endpoint moments of the open row strip and the normalized row operator, L6572–L6576. -/

public section

open MeasureTheory
open scoped InnerProductSpace ENNReal NNReal

namespace SigmaModel.MassCylinderTop

open Bg ExcessHilbertSchmidt ExcessReplacement

noncomputable section

/-- The normalized positive integer power is represented by the normalized row kernel. -/
theorem represents_normalized {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w)
    [IsProbabilityMeasure (productUnif (Fin w) n)] {t : ℕ} (ht : 1 ≤ t) :
    let μ := productUnif (Fin w) n
    RepresentsKernel μ μ (fun p => (D.kernel t p.1 p.2 : ℂ)) (D.normalized ^ t) := by
  dsimp only
  let μ := productUnif (Fin w) n
  let k := kernelPow μ (rowTransferKernel β) t
  let c : ℂ := ((‖D.operator‖ : ℂ) ^ t)⁻¹
  have hp : D.normalized ^ t = c • D.operator ^ t := by
    dsimp [c]
    clear ht k c
    induction t with
    | zero => simp
    | succ t ih =>
      ext1 f
      rw [pow_succ, mul_apply_eq_comp, CountSpectrum.normalized, smul_apply,
        map_smul, ← CountSpectrum.normalized, ih, smul_apply, smul_smul,
        pow_succ, mul_inv_rev, pow_succ, smul_apply, mul_apply_eq_comp]
  have hk (p : Row n w × Row n w) : (D.kernel t p.1 p.2 : ℂ) = c * k p := by
    simp only [CountSpectrum.kernel, div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_pow, ofReal_iteratedRowKernel, c, k, μ, Prod.mk.eta]
  have hrep := (TraceIteratedKernel.proof (Row n w) μ _ (continuous_rowKernel β)
    D.operator D.represents t ht).2.2
  intro f
  rw [hp]
  filter_upwards [hrep f, Lp.coeFn_smul c ((D.operator ^ t) f)] with x hx hs
  have h (y : Row n w) : (D.kernel t x y : ℂ) * f y = c * (k (x, y) * f y) := by
    rw [hk (x, y), mul_assoc]
  refine ⟨(hx.1.const_mul c).congr (ae_of_all _ fun y => (h y).symm), ?_⟩
  change ((c • D.operator ^ t) f) x = _
  rw [smul_apply, show (c • (D.operator ^ t) f) x = c * (D.operator ^ t) f x from hs]
  simp only [h, integral_const_mul, hx.2]
  rfl

/-- A product of endpoint tests on the open strip reduces to a two-row integral. -/
theorem openStrip_endpoint_integral {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w)
    [IsProbabilityMeasure (productUnif (Fin w) n)] (j : ℕ)
    (ψ F G : C(Row n w, ℝ)) (hψ : ∀ x, 0 ≤ ψ x) :
    let μ := productUnif (Fin w) n
    (∫ q, F (q 0) * G (q (Fin.last (j + 1))) ∂D.openStrip (j + 1) ψ) =
      ∫ p : Row n w × Row n w,
        D.kernel (j + 1) p.1 p.2 * (ψ p.1 * F p.1) * (ψ p.2 * G p.2) ∂μ.prod μ := by
  let μ := productUnif (Fin w) n
  let X := Fin (j + 1 + 1) → Row n w
  let f (q : X) := D.stripWeight (fun x y => ψ x * ψ y) q
  let l (p : Row n w × Row n w) := (ψ p.1 * G p.1) * (ψ p.2 * F p.2)
  have hl : Continuous l := by dsimp [l]; fun_prop
  have hf : Continuous f := continuous_closedPath (continuous_kernel D le_rfl)
    ((ψ.continuous.comp continuous_fst).mul (ψ.continuous.comp continuous_snd))
  have hf₀ (q : X) : 0 ≤ f q := closedPath_nonneg (kernel_nonneg D 0)
    (fun p => mul_nonneg (hψ p.1) (hψ p.2)) q
  change (∫ q, F (q 0) * G (q (Fin.last (j + 1)))
    ∂(Measure.pi fun _ : Fin (j + 1 + 1) => μ).withDensity
      (fun q => ENNReal.ofReal (f q))) = _
  rw [show (fun q : X => ENNReal.ofReal (f q)) =
    (fun q => ((Real.toNNReal (f q) : ℝ≥0) : ℝ≥0∞)) from rfl,
    integral_withDensity_eq_integral_smul hf.measurable.real_toNNReal]
  have he (q : X) : (Real.toNNReal (f q)) • (F (q 0) * G (q (Fin.last (j + 1)))) =
      D.stripWeight (fun x y => l (x, y)) q := by
    rw [NNReal.smul_def, Real.coe_toNNReal _ (hf₀ q), smul_eq_mul]
    simp only [f, l, CountSpectrum.stripWeight]
    ring
  simp only [he]
  rw [integral_stripWeight D j l hl]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by dsimp [l]; ring

/-- The two endpoint tests pair through the normalized power after multiplying by the top mode. -/
theorem openStrip_endpoint_pairing {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w)
    [IsProbabilityMeasure (productUnif (Fin w) n)] (j : ℕ)
    (ψ F G : C(Row n w, ℝ)) (hψ : ∀ x, 0 ≤ ψ x)
    (u v : OperatorL2 (productUnif (Fin w) n))
    (hu : u =ᵐ[productUnif (Fin w) n] fun x => ((ψ x * F x : ℝ) : ℂ))
    (hv : v =ᵐ[productUnif (Fin w) n] fun x => ((ψ x * G x : ℝ) : ℂ)) :
    (∫ q, F (q 0) * G (q (Fin.last (j + 1))) ∂D.openStrip (j + 1) ψ) =
      (⟪u, (D.normalized ^ (j + 1)) v⟫_ℂ).re := by
  let μ := productUnif (Fin w) n
  have hk := Complex.continuous_ofReal.comp (continuous_kernel D (by omega : 1 ≤ j + 1))
  have hmem : MemLp (fun p : Row n w × Row n w => (D.kernel (j + 1) p.1 p.2 : ℂ))
      2 (μ.prod μ) := hk.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp := KernelProof.inner_kernel hmem (represents_normalized D (by omega : 1 ≤ j + 1)) v u
  rw [openStrip_endpoint_integral D j ψ F G hψ]
  rw [hp]
  have he : (∫ p : Row n w × Row n w, star (u p.1) * (D.kernel (j + 1) p.1 p.2 : ℂ) *
      v p.2 ∂μ.prod μ) = ∫ p : Row n w × Row n w,
        ((D.kernel (j + 1) p.1 p.2 * (ψ p.1 * F p.1) * (ψ p.2 * G p.2) : ℝ) : ℂ)
          ∂μ.prod μ := by
    apply integral_congr_ae
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae_eq_comp hu,
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae_eq_comp hv] with p h1 h2
    change u p.1 = _ at h1
    change v p.2 = _ at h2
    rw [h1, h2]
    simp only [Function.comp_apply, Complex.star_def]
    rw [Complex.conj_ofReal]
    push_cast
    ring
  rw [he, integral_complex_ofReal, Complex.ofReal_re]

end
end SigmaModel.MassCylinderTop
