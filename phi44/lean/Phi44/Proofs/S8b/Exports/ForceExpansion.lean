module

public import Phi44.Proofs.S8b.Exports.WaveGenerator
public import Phi44.Statements.S7.ReferenceAlias
import Phi44.Proofs.S7.Ref.Form

/-!
# Force expansion for one wave

The reference quadratic and the transported quartic term give the force
decomposition in Proposition 8.22, paper line 2610.
-/

open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

private noncomputable def exportsRow {V : Type*} [Fintype V] (f : V → ℝ) :
    (V → ℝ) →L[ℝ] ℝ := ∑ x, f x • ContinuousLinearMap.proj x

private theorem exportsRow_apply {V : Type*} [Fintype V] (f φ : V → ℝ) :
    exportsRow f φ = f ⬝ᵥ φ := by
  simp only [exportsRow, sum_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply, dotProduct]

private theorem exportsRow_single {V : Type*} [Fintype V] [DecidableEq V] (f : V → ℝ) (x : V) :
    exportsRow f (Pi.single x 1) = f x := by
  classical
  rw [exportsRow_apply]
  simp [dotProduct, Pi.single_apply, mul_ite]

private theorem exports_quadratic_derivative (A : Matrix (TorusSite N) (TorusSite N) ℝ)
    (φ : TorusField N) :
    HasFDerivAt (fun ψ => 1 / 2 * (ψ ⬝ᵥ (A *ᵥ ψ)))
      ((1 / 2 : ℝ) • ∑ x, (φ x • exportsRow (A x) + (A *ᵥ φ) x • ContinuousLinearMap.proj x)) φ := by
  have h (x : TorusSite N) :
      HasFDerivAt (fun ψ => ψ x * (A *ᵥ ψ) x)
        (φ x • exportsRow (A x) + (A *ᵥ φ) x • ContinuousLinearMap.proj x) φ := by
    have hr : HasFDerivAt (fun ψ => (A *ᵥ ψ) x) (exportsRow (A x)) φ := by
      rw [show (fun ψ => (A *ᵥ ψ) x) = exportsRow (A x) from funext (fun ψ => (exportsRow_apply (A x) ψ).symm)]
      exact (exportsRow (A x)).hasFDerivAt
    exact (ContinuousLinearMap.proj x).hasFDerivAt.mul hr
  exact (HasFDerivAt.fun_sum (u := Finset.univ) fun x _ => h x).const_mul _

private theorem exports_quadratic_sitePartial (A : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hA : A.IsSymm) (y : TorusSite N) (φ : TorusField N) :
    sitePartial y (fun ψ => 1 / 2 * (ψ ⬝ᵥ (A *ᵥ ψ))) φ = (A *ᵥ φ) y := by
  classical
  rw [sitePartial, (exports_quadratic_derivative A φ).fderiv]
  simp only [smul_apply, sum_apply, smul_eq_mul, add_apply, exportsRow_single,
    ContinuousLinearMap.proj_apply, Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hs : ∑ x, φ x * A x y = (A *ᵥ φ) y := by
    exact Finset.sum_congr rfl fun x _ => by
      change φ x * A x y = A y x * φ x
      rw [hA.apply x y, mul_comm]
  rw [hs]
  ring

variable {b : ℕ} [NeZero b]

private theorem exports_quartic_sitePartial (m : ℕ) (ν t g : ℝ)
    (y : TorusSite N) (φ : TorusField N) :
    sitePartial y (quarticPart b m N ν t g) φ =
      ν ^ 2 * g * ∑ x, condMean b 0 m N ν t x y *
        (((condMean b 0 m N ν t *ᵥ φ) x) ^ 3 -
          3 * levelZeroCov b m N ν t x x * (condMean b 0 m N ν t *ᵥ φ) x) := by
  let J := condMean b 0 m N ν t
  let C (x : TorusSite (b ^ (m - 0) * N)) := levelZeroCov b m N ν t x x
  let h (x : TorusSite (b ^ (m - 0) * N)) := exportsRow (J x)
  let L (x : TorusSite (b ^ (m - 0) * N)) :=
    (4 * h x φ ^ 3 - 12 * C x * h x φ) • h x
  have hd (x : TorusSite (b ^ (m - 0) * N)) :
      HasFDerivAt (fun ψ => h x ψ ^ 4 - 6 * C x * h x ψ ^ 2) (L x) φ := by
    convert (((h x).hasFDerivAt (x := φ)).pow 4).sub
      ((((h x).hasFDerivAt (x := φ)).pow 2).const_mul (6 * C x)) using 1
    dsimp only [L]
    module
  have hq : HasFDerivAt (quarticPart b m N ν t g) ((ν ^ 2 * g / 4) • ∑ x, L x) φ := by
    have he : quarticPart b m N ν t g =
        fun ψ => ν ^ 2 * g / 4 * ∑ x, (h x ψ ^ 4 - 6 * C x * h x ψ ^ 2) := by
      funext ψ
      simp only [quarticPart, h, C, J, exportsRow_apply, Matrix.mulVec]
    rw [he]
    exact (HasFDerivAt.fun_sum (u := Finset.univ) fun x _ => hd x).const_mul _
  rw [sitePartial, hq.fderiv]
  simp only [smul_apply, smul_eq_mul, sum_apply, L, h, exportsRow_single]
  simp only [exportsRow_apply, Matrix.mulVec, J, C, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The Wick-corrected generator is the reference linear force and the
derivative of the expansion remainder, as in paper line 2610. -/
public theorem exports_generator_force_expansion (hAlias : GaussianReference.alias.Stmt)
    (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t) (hCov : (refCov b m N ν t).PosDef)
    (g : ℝ) (H : TorusField N → ℝ) (hH : Differentiable ℝ H) (j : TorusSite N)
    (φ : TorusField N) :
    generator H (wave j) φ + ((ν ^ 2 * g : ℝ) : ℂ) * wickCube b m N ν t j φ =
      -(convSymbol (refCov b m N ν t) j)⁻¹ * wave j φ -
        ∑ y, waveCoeff j y * (sitePartial y (expandRemainder b m N ν t g H) φ : ℂ) := by
  let A := refCov b m N ν t
  let a := tau b m + ∑ k : Fin 4 → Fin (b ^ m),
    aliasF (b ^ m) (torusMomentum j) k ^ 2 / aliasA (b ^ m) ν t (torusMomentum j) k
  have hrow (x : TorusSite N) : ∑ y, (A x y : ℂ) * formWave j y = (a : ℂ) * formWave j x :=
    hAlias b hb ho N hN m ν hν t ht j x
  have hz : formWave j 0 = 1 := by simp [formWave, wavePhase]
  have hconv : convSymbol A j = (a : ℂ) := by
    change ∑ y, (A 0 y : ℂ) * formWave j y = _
    rw [hrow, hz, mul_one]
  have hAi : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hCov.isUnit
  have ha : a ≠ 0 := by
    intro ha
    have hv : A.map Complex.ofRealHom *ᵥ formWave j = 0 := by
      funext x
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe,
        hrow, ha, Complex.ofReal_zero, zero_mul, Pi.zero_apply]
    have hi := congrArg (fun w : TorusSite N → ℂ => A⁻¹.map Complex.ofRealHom *ᵥ w) hv
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ hAi,
      Matrix.map_one (Complex.ofRealHom : ℝ → ℂ) (map_zero Complex.ofRealHom) (map_one Complex.ofRealHom),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hi
    have hn := congrFun hi (0 : TorusSite N)
    rw [hz, Pi.zero_apply] at hn
    exact one_ne_zero hn
  have hQ (y : TorusSite N) : sitePartial y (refQuad b m N ν t) φ = (A⁻¹ *ᵥ φ) y :=
    exports_quadratic_sitePartial _ hCov.inv.isHermitian.isSymm y φ
  have hdQ : DifferentiableAt ℝ (refQuad b m N ν t) φ :=
    by
      unfold refQuad
      exact (exports_quadratic_derivative A⁻¹ φ).differentiableAt
  have hdV : DifferentiableAt ℝ (quarticPart b m N ν t g) φ := by
    unfold quarticPart Matrix.mulVec dotProduct
    fun_prop
  have hr (y : TorusSite N) :
      sitePartial y H φ = (A⁻¹ *ᵥ φ) y + sitePartial y (quarticPart b m N ν t g) φ +
        sitePartial y (expandRemainder b m N ν t g H) φ := by
    unfold expandRemainder sitePartial
    have hq := hQ y
    unfold sitePartial at hq
    have hd₀ := (hH φ).hasFDerivAt.sub_const (H 0)
    have hd₁ := hd₀.sub hdQ.hasFDerivAt
    have hd₂ := hd₁.sub hdV.hasFDerivAt
    have hef : (fun ψ => H ψ - H 0 - refQuad b m N ν t ψ - quarticPart b m N ν t g ψ) =
        ((fun ψ => H ψ - H 0) - refQuad b m N ν t) - quarticPart b m N ν t g := rfl
    rw [hef, hd₂.fderiv]
    simp only [sub_apply, hq]
    ring
  have hlinear : ∑ y, ((A⁻¹ *ᵥ φ) y : ℂ) * waveCoeff j y = (a⁻¹ : ℝ) * wave j φ := by
    simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, wave,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hsym (y : TorusSite N) : A⁻¹ y x = A⁻¹ x y := hCov.inv.isHermitian.isSymm.apply _ _
    simp only [hsym, waveCoeff]
    have hform := inv_formWave A hAi (formWave j) a ha hrow x
    unfold formWave at hform
    calc
      _ = (φ x : ℂ) * ((N : ℂ) ^ 2)⁻¹ * (∑ y, (A⁻¹ x y : ℂ) * Complex.exp (wavePhase j y * Complex.I)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      _ = _ := by rw [hform]; ring
  have hquart : ∑ y, (sitePartial y (quarticPart b m N ν t g) φ : ℂ) * waveCoeff j y =
      ((ν ^ 2 * g : ℝ) : ℂ) * wickCube b m N ν t j φ := by
    simp only [exports_quartic_sitePartial, wickCube, Complex.ofReal_mul, Complex.ofReal_sum,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    push_cast
    ring
  rw [exports_generator_wave]
  simp only [hr, Complex.ofReal_add, add_mul, Finset.sum_add_distrib, hlinear, hquart,
    Complex.ofReal_inv]
  change _ = -(convSymbol A j)⁻¹ * _ - _
  rw [hconv]
  rw [show (∑ y, (sitePartial y (expandRemainder b m N ν t g H) φ : ℂ) * waveCoeff j y) =
    ∑ y, waveCoeff j y * (sitePartial y (expandRemainder b m N ν t g H) φ : ℂ) from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  ring

end Phi44.Proofs
