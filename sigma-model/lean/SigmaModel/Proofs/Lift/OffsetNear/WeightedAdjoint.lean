module

public import SigmaModel.Proofs.Tools.History.ReverseIBP

/-! Weighted rotation integration by parts with a smooth coefficient array.
For the near estimate of L4100–L4104 the test is the derivative itself. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LiftOffsetNear

open Bg

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] {n : ℕ}

theorem rotation_smooth (x : I) (R : Amb n →L[ℝ] Amb n)
    {f : (I → Amb n) → ℝ} (hf : ContDiff ℝ (⊤ : ENat) f) :
    ContDiff ℝ (⊤ : ENat) (rotDeriv x R f) := by
  unfold rotDeriv
  exact (hf.fderiv_right (by simp)).clm_apply (siteGenerator x R).contDiff

theorem rotation_mul (x : I) (R : Amb n →L[ℝ] Amb n)
    {f g : (I → Amb n) → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (v : I → Amb n) :
    rotDeriv x R (fun v => f v * g v) v =
      f v * rotDeriv x R g v + g v * rotDeriv x R f v := by
  unfold rotDeriv
  change fderiv ℝ (f * g) v _ = _
  rw [fderiv_mul (hf v) (hg v)]
  simp [smul_eq_mul]

/-- Weighted integration by parts for a single ambient rotation. -/
theorem rotation_adjoint (x : I) (R : Amb n →L[ℝ] Amb n) (hR : SpinSkew R)
    (D c f : (I → Amb n) → ℝ) (hD : ContDiff ℝ (⊤ : ENat) D)
    (hc : ContDiff ℝ (⊤ : ENat) c) (hf : ContDiff ℝ (⊤ : ENat) f) :
    let μ := (productUnif I n).withDensity
      (fun q => ENNReal.ofReal (Real.exp (-D (ambientConfig q))))
    (∫ q, c (ambientConfig q) * rotDeriv x R f (ambientConfig q) ∂μ) =
      ∫ q, (c (ambientConfig q) * rotDeriv x R D (ambientConfig q) -
        rotDeriv x R c (ambientConfig q)) * f (ambientConfig q) ∂μ := by
  intro μ
  let : IsFiniteMeasure (productUnif I n) := by unfold productUnif sphUnif; infer_instance
  obtain ⟨_, _, he⟩ := RotationIBP.proof n x R f D c (fun _ => 1)
    hR (hf.of_le (by simp)) (hD.of_le (by simp)) (hc.of_le (by simp))
    (integrable_const 1) (fun _ _ _ => rfl)
  let d := fun q : Config I n => ENNReal.ofReal (Real.exp (-D (ambientConfig q)))
  have hd : Measurable d :=
    (Real.continuous_exp.comp (hD.continuous.neg.comp
      LocDerivative.ambientConfig_continuous)).measurable.ennreal_ofReal
  have hfinite : ∀ᵐ q ∂productUnif I n, d q < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  change (∫ q, _ ∂(productUnif I n).withDensity d) =
      ∫ q, _ ∂(productUnif I n).withDensity d
  rw [integral_withDensity_eq_integral_toReal_smul hd hfinite,
    integral_withDensity_eq_integral_toReal_smul hd hfinite]
  simpa only [d, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul,
    one_mul, mul_assoc] using he

/-- The derivative along a finite array of site rotations in ambient coordinates. -/
@[expose] noncomputable def arrayAlong (x : A → I) (R : A → Amb n →L[ℝ] Amb n)
    (c : A → (I → Amb n) → ℝ) (f : (I → Amb n) → ℝ) (v : I → Amb n) : ℝ :=
  ∑ a, c a v * rotDeriv (x a) (R a) f v

/-- Negative divergence of the array relative to the potential D. -/
@[expose] noncomputable def arrayDiv (x : A → I) (R : A → Amb n →L[ℝ] Amb n)
    (c : A → (I → Amb n) → ℝ) (D : (I → Amb n) → ℝ) (v : I → Amb n) : ℝ :=
  ∑ a, (c a v * rotDeriv (x a) (R a) D v - rotDeriv (x a) (R a) (c a) v)

theorem arrayAlong_smooth (x : A → I) (R : A → Amb n →L[ℝ] Amb n)
    (c : A → (I → Amb n) → ℝ) {f : (I → Amb n) → ℝ}
    (hc : ∀ a, ContDiff ℝ (⊤ : ENat) (c a)) (hf : ContDiff ℝ (⊤ : ENat) f) :
    ContDiff ℝ (⊤ : ENat) (arrayAlong x R c f) :=
  ContDiff.sum fun a _ => (hc a).mul (rotation_smooth _ _ hf)

theorem arrayDiv_smooth (x : A → I) (R : A → Amb n →L[ℝ] Amb n)
    (c : A → (I → Amb n) → ℝ) {D : (I → Amb n) → ℝ}
    (hc : ∀ a, ContDiff ℝ (⊤ : ENat) (c a)) (hD : ContDiff ℝ (⊤ : ENat) D) :
    ContDiff ℝ (⊤ : ENat) (arrayDiv x R c D) :=
  ContDiff.sum fun a _ => ((hc a).mul (rotation_smooth _ _ hD)).sub
    (rotation_smooth _ _ (hc a))

/-- Weighted array integration by parts tested against the derivative itself. -/
theorem array_adjoint_square (x : A → I) (R : A → Amb n →L[ℝ] Amb n)
    (hR : ∀ a, SpinSkew (R a)) (c : A → (I → Amb n) → ℝ)
    (D f : (I → Amb n) → ℝ) (hc : ∀ a, ContDiff ℝ (⊤ : ENat) (c a))
    (hD : ContDiff ℝ (⊤ : ENat) D) (hf : ContDiff ℝ (⊤ : ENat) f) :
    let μ := (productUnif I n).withDensity
      (fun q => ENNReal.ofReal (Real.exp (-D (ambientConfig q))))
    let g := arrayAlong x R c f
    (∫ q, g (ambientConfig q) ^ 2 ∂μ) =
      ∫ q, f (ambientConfig q) *
        (g (ambientConfig q) * arrayDiv x R c D (ambientConfig q) -
          arrayAlong x R c g (ambientConfig q)) ∂μ := by
  intro μ g
  classical
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let : IsFiniteMeasure (productUnif I n) := by unfold productUnif sphUnif; infer_instance
  have hμ : IsFiniteMeasure μ := by
    have hcont : Continuous (fun q : Config I n => Real.exp (-D (ambientConfig q))) :=
      Real.continuous_exp.comp (hD.continuous.neg.comp LocDerivative.ambientConfig_continuous)
    have hi := hcont.integrable_of_hasCompactSupport (μ := productUnif I n)
      (HasCompactSupport.of_compactSpace _)
    refine ⟨?_⟩
    rw [show μ = (productUnif I n).withDensity
      (fun q => ENNReal.ofReal (Real.exp (-D (ambientConfig q)))) by rfl,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun q => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  have hInt {F : (I → Amb n) → ℝ} (hF : Continuous F) :
      Integrable (fun q => F (ambientConfig q)) μ :=
    (hF.comp LocDerivative.ambientConfig_continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hg : ContDiff ℝ (⊤ : ENat) g := arrayAlong_smooth x R c hc hf
  let L (a : A) (v : I → Amb n) := c a v * g v * rotDeriv (x a) (R a) f v
  let K (a : A) (v : I → Amb n) := (c a v * g v * rotDeriv (x a) (R a) D v -
    rotDeriv (x a) (R a) (fun v => c a v * g v) v) * f v
  have hl (a : A) : Continuous (L a) :=
    (((hc a).mul hg).mul (rotation_smooth _ _ hf)).continuous
  have hk (a : A) : Continuous (K a) :=
    ((((hc a).mul hg).mul (rotation_smooth _ _ hD)).sub
      (rotation_smooth _ _ ((hc a).mul hg))).mul hf |>.continuous
  have hEq (a : A) : (∫ q, L a (ambientConfig q) ∂μ) = ∫ q, K a (ambientConfig q) ∂μ :=
    rotation_adjoint (x a) (R a) (hR a) D (fun v => c a v * g v) f hD ((hc a).mul hg) hf
  have hL (v : I → Amb n) : g v ^ 2 = ∑ a, L a v := by
    calc
      g v ^ 2 = g v * ∑ a, c a v * rotDeriv (x a) (R a) f v := by
        rw [pow_two]
        rfl
      _ = ∑ a, L a v := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        dsimp [L]
        ring
  have hK (v : I → Amb n) : f v * (g v * arrayDiv x R c D v -
      arrayAlong x R c g v) = ∑ a, K a v := by
    simp only [K, rotation_mul _ _ ((hc _).differentiable (by simp))
      (hg.differentiable (by simp)), arrayDiv, arrayAlong, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring
  simp_rw [hL, hK]
  rw [integral_finsetSum _ (fun a _ => hInt (hl a)), integral_finsetSum _ (fun a _ => hInt (hk a))]
  exact Finset.sum_congr rfl fun a _ => hEq a

end SigmaModel.LiftOffsetNear
