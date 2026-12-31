module

public import Phi44.Proofs.P1.Couple.RealFourierSpan

/-! Multiplication by a character realizes the shift on the weighted
spectral space in paper line 3356. -/

namespace Phi44.Proofs

open MeasureTheory UnitAddTorus Complex
open scoped ENNReal

private theorem norm_character {d : Type*} [Fintype d] (y : d → ℤ) (p : UnitAddTorus d) :
    ‖mFourier y p‖ = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, fourier_apply, norm_prod, Circle.norm_coe,
    Finset.prod_const_one]

private theorem memLp_character_mul {d : Type*} [Fintype d] (μ : Measure (UnitAddTorus d))
    (y : d → ℤ) (f : Lp ℂ 2 μ) : MemLp (fun p => mFourier y p * f p) 2 μ := by
  refine (Lp.memLp f).norm.mono' ((mFourier y).continuous.aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable f)) (Filter.Eventually.of_forall fun p => ?_)
  rw [norm_mul, norm_character, one_mul]

/-- Multiplication by a Fourier character is an isometry, with the
expected pointwise representative in weighted (L^2). -/
public theorem coupling_fourier_shift {d : Type*} [Fintype d] (μ : Measure (UnitAddTorus d))
    (y : d → ℤ) :
    ∃ S : Lp ℂ 2 μ →ₗᵢ[ℝ] Lp ℂ 2 μ,
      ∀ f, S f =ᵐ[μ] fun p => mFourier y p * f p := by
  let L (f : Lp ℂ 2 μ) := (memLp_character_mul μ y f).toLp _
  have hL (f : Lp ℂ 2 μ) : L f =ᵐ[μ] fun p => mFourier y p * f p :=
    (memLp_character_mul μ y f).coeFn_toLp
  refine ⟨{
    toFun := L
    map_add' := ?_
    map_smul' := ?_
    norm_map' := ?_ }, hL⟩
  · intro f g
    apply Lp.ext
    filter_upwards [hL (f + g), hL f, hL g, Lp.coeFn_add f g, Lp.coeFn_add (L f) (L g)]
      with p h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₅, Pi.add_apply, h₂, h₃, h₄, Pi.add_apply, mul_add]
  · intro r f
    apply Lp.ext
    filter_upwards [hL (r • f), hL f, Lp.coeFn_smul r f, Lp.coeFn_smul r (L f)]
      with p h₁ h₂ h₃ h₄
    change L (r • f) p = ((r • L f : Lp ℂ 2 μ) : UnitAddTorus d → ℂ) p
    rw [h₁, h₄, Pi.smul_apply, h₂, h₃, Pi.smul_apply, Complex.real_smul, Complex.real_smul,
      mul_left_comm]
  · intro f
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable (L f)) (Lp.aestronglyMeasurable f)
    filter_upwards [hL f] with p hp
    rw [hp, norm_mul, norm_character, one_mul]

/-- The shift moves a spectral character to the translated index. It does
the same for characters multiplied by any fixed measurable multiplier. -/
public theorem coupling_fourier_shift_on_multiplier {d : Type*} [Fintype d]
    (μ : Measure (UnitAddTorus d)) (y x : d → ℤ)
    (S : Lp ℂ 2 μ →ₗᵢ[ℝ] Lp ℂ 2 μ) (hS : ∀ f, S f =ᵐ[μ] fun p => mFourier y p * f p)
    (w : UnitAddTorus d → ℂ) (u v : Lp ℂ 2 μ)
    (hu : u =ᵐ[μ] fun p => w p * mFourier x p)
    (hv : v =ᵐ[μ] fun p => w p * mFourier (x + y) p) :
    S u = v := by
  apply Lp.ext
  filter_upwards [hS u, hu, hv] with p h₁ h₂ h₃
  rw [h₁, h₂, h₃, mFourier_add]
  ring

end Phi44.Proofs
