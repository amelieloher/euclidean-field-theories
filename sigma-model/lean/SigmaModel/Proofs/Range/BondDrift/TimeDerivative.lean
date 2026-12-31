module

public import SigmaModel.Proofs.Range.BondDrift.Centring
public import SigmaModel.Proofs.Range.BondDrift.Moments

/-! # The time derivative of the spatially averaged bond energy (P2:L6411–6419). -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.BondDrift

noncomputable section

variable {R n : ℕ} [NeZero R]
local notation "State" => Config (Site R R) n
local notation "Array" => Site R R → ℝ

variable (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ]

/-- A continuous inner-product observable, embedded in complex functions. -/
def innerTest (v w : State → Amb n) (hv : Continuous v) (hw : Continuous w) :
    C(State, ℂ) :=
  ⟨fun q => (⟪v q, w q⟫_ℝ : ℂ), Complex.continuous_ofReal.comp (hv.inner hw)⟩

def innerClass (β : ℝ) (f g : Array) : FunL2 μ :=
  centerContinuous μ (innerTest (relaxBondV (n := n) β f) (relaxBondV β g)
    (bondV_continuous β f) (bondV_continuous β g))

theorem innerClass_ae (β : ℝ) (f g : Array) :
    innerClass μ β f g =ᵐ[μ] fun q =>
      ((⟪relaxBondV (n := n) β f q, relaxBondV β g q⟫_ℝ -
        ∫ η, ⟪relaxBondV β f η, relaxBondV β g η⟫_ℝ ∂μ : ℝ) : ℂ) := by
  filter_upwards [centerContinuous_ae (μ := μ)
    (innerTest (relaxBondV β f) (relaxBondV β g)
      (bondV_continuous β f) (bondV_continuous β g))] with q hq
  change centerContinuous μ (innerTest (relaxBondV β f) (relaxBondV β g)
    (bondV_continuous β f) (bondV_continuous β g)) q = _
  rw [hq]
  simp [innerTest, integral_complex_ofReal]

private theorem innerClass_comm (β : ℝ) (f g : Array) :
    innerClass μ β f g = innerClass μ β g f := by
  unfold innerClass
  apply congrArg (centerContinuous μ)
  ext q
  exact congrArg Complex.ofReal (real_inner_comm _ _)

private theorem W_eq (β : ℝ) (f : Array) :
    relaxBondW μ β f = innerClass μ β f f := by
  apply Lp.ext
  filter_upwards [bondW_ae μ β f, innerClass_ae μ β f f] with q hq h₁
  rw [hq, h₁]
  simp

private def coordPair (β : ℝ) (x y : Site R R) : C(State, ℂ) :=
  innerTest (fun q => √β • (q x : Amb n)) (fun q => √β • (q y : Amb n))
    (by fun_prop) (by fun_prop)

private theorem innerTest_expand (β : ℝ) (f g : Array) :
    innerTest (relaxBondV (n := n) β f) (relaxBondV β g)
      (bondV_continuous β f) (bondV_continuous β g) =
      ∑ x, ∑ y, (f x * g y) • coordPair β x y := by
  ext q
  simp only [innerTest, ContinuousMap.coe_mk, ContinuousMap.sum_apply,
    ContinuousMap.smul_apply, coordPair, Complex.real_smul, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum]
  congr 1
  simp only [relaxBondV, Finset.smul_sum, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

private theorem innerClass_expand (β : ℝ) (f g : Array) :
    innerClass μ β f g =
      ∑ x, ∑ y, (f x * g y) • centerContinuous μ (coordPair β x y) := by
  unfold innerClass
  rw [innerTest_expand]
  simp only [map_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    map_smul ((centerContinuous μ).restrictScalars ℝ) (f x * g y) (coordPair β x y)

/-- The derivative of the centred squared norm along a differentiable array. -/
theorem W_deriv {f : ℝ → Array} {f' : Array} {s : Set ℝ} {t : ℝ}
    (β : ℝ) (hf : ∀ x, HasDerivWithinAt (fun u => f u x) (f' x) s t) :
    HasDerivWithinAt (fun u => relaxBondW μ β (f u))
      ((2 : ℝ) • innerClass μ β (f t) f') s t := by
  have h (x y : Site R R) :=
    ((hf x).mul (hf y)).smul
      (hasDerivWithinAt_const t s (centerContinuous μ (coordPair β x y)))
  have hh := HasDerivWithinAt.fun_sum (u := Finset.univ) fun x _ =>
    HasDerivWithinAt.fun_sum (u := Finset.univ) fun y _ => h x y
  simp only [smul_zero, zero_add] at hh
  have hf₁ : (fun u => relaxBondW μ β (f u)) =
      fun u => ∑ x, ∑ y, (f u x * f u y) • centerContinuous μ (coordPair β x y) := by
    funext u
    rw [W_eq, innerClass_expand]
  rw [hf₁]
  convert hh using 1
  simp only [add_smul, Finset.sum_add_distrib, ← innerClass_expand]
  rw [innerClass_comm μ β f' (f t)]
  rw [two_smul]

theorem W_heat_continuous (hk : RelaxBondLatticeKernel.Stmt) (hR : 3 ≤ R)
    (β : ℝ) (f : Array) :
    ContinuousOn (fun t => relaxBondW μ β (relaxBondHeat t f)) (Set.Ici 0) := by
  intro t ht
  exact (W_deriv μ β (hk R hR t ht f).2.2.2.2).continuousWithinAt

/-- The derivative at positive times is twice the centred pairing with
the negative coefficient Laplacian. -/
theorem W_heat_deriv (hk : RelaxBondLatticeKernel.Stmt) (hR : 3 ≤ R)
    (β : ℝ) (f : Array) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => relaxBondW μ β (relaxBondHeat t f))
      ((2 : ℝ) • innerClass μ β (relaxBondHeat t f)
        (fun x => -arrayDelta (relaxBondHeat t f) x)) t := by
  apply HasDerivWithinAt.hasDerivAt _ (Ici_mem_nhds ht)
  apply W_deriv
  intro x
  convert (hk R hR t ht.le f).2.2.2.2 x using 1
  simp [arrayDelta]

theorem innerClass_neg (β : ℝ) (f g : Array) :
    innerClass μ β f (fun x => -g x) = -innerClass μ β f g := by
  simp only [innerClass_expand, mul_neg, neg_smul, Finset.sum_neg_distrib]

/-- The centred contraction with the linear drift error. -/
def errorClass (β : ℝ) (f : Array) : FunL2 μ :=
  centerContinuous μ (innerTest (relaxBondV β f) (bondError β f)
    (bondV_continuous β f) (bondError_continuous β f))

theorem errorClass_ae (β : ℝ) (f : Array) :
    errorClass μ β f =ᵐ[μ] fun q =>
      ((⟪relaxBondV β f q, bondError β f q⟫_ℝ -
        ∫ η, ⟪relaxBondV β f η, bondError β f η⟫_ℝ ∂μ : ℝ) : ℂ) := by
  filter_upwards [centerContinuous_ae (μ := μ)
    (innerTest (relaxBondV β f) (bondError β f)
      (bondV_continuous β f) (bondError_continuous β f))] with q hq
  change centerContinuous μ (innerTest (relaxBondV β f) (bondError β f)
    (bondV_continuous β f) (bondError_continuous β f)) q = _
  rw [hq]
  simp [innerTest, integral_complex_ofReal]

/-- Generator split into the spatial Laplacian and its radial drift error. -/
theorem generator_split (β : ℝ) (hβ : β ≠ 0) (f : Array) (h : FunL2 μ)
    (hh : h =ᵐ[μ] fun q => ((bondRaw β f q - ∫ η, bondRaw β f η ∂μ : ℝ) : ℂ)) :
    β⁻¹ • h = (2 : ℝ) • (innerClass μ β f (arrayDelta f) + errorClass μ β f) := by
  let V := relaxBondV (n := n) β f
  let D := relaxBondV (n := n) β (arrayDelta f)
  let J := bondError (n := n) β f
  have hraw : bondRaw (n := n) β f =
      fun q => (2 * β) * (⟪V q, D q⟫_ℝ + ⟪V q, J q⟫_ℝ) := by
    funext q
    unfold bondRaw bondLin
    rw [inner_add_right]
    rfl
  have hiD : Integrable (fun q => ⟪V q, D q⟫_ℝ) μ :=
    Continuous.integrable_of_hasCompactSupport
      ((bondV_continuous (n := n) β f).inner (bondV_continuous β (arrayDelta f)))
      (HasCompactSupport.of_compactSpace _)
  have hiJ : Integrable (fun q => ⟪V q, J q⟫_ℝ) μ :=
    Continuous.integrable_of_hasCompactSupport
      ((bondV_continuous (n := n) β f).inner (bondError_continuous β f))
      (HasCompactSupport.of_compactSpace _)
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul β⁻¹ h, hh,
    Lp.coeFn_smul (2 : ℝ) (innerClass μ β f (arrayDelta f) + errorClass μ β f),
    Lp.coeFn_add (innerClass μ β f (arrayDelta f)) (errorClass μ β f),
    innerClass_ae μ β f (arrayDelta f), errorClass_ae μ β f] with q h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, Pi.smul_apply, h₂, h₃, Pi.smul_apply, h₄, Pi.add_apply, h₅, h₆,
    hraw, integral_const_mul, integral_add hiD hiJ]
  simp only [Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  apply congrArg Complex.ofReal
  change β⁻¹ * (2 * β * (⟪V q, D q⟫_ℝ + ⟪V q, J q⟫_ℝ) -
    2 * β * ((∫ a, ⟪V a, D a⟫_ℝ ∂μ) + (∫ a, ⟪V a, J a⟫_ℝ ∂μ))) = _
  field_simp
  ring

end

end SigmaModel.BondDrift
