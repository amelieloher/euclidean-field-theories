module

public import SigmaModel.Proofs.FieldLimit.MeshCovariance.Stopped
import all SigmaModel.Proofs.FieldLimit.MeshCovariance.Stopped

/-! # Conditional cross covariance of two stopped tests (L8205–L8234).

Polarization on an interval before both releases, and a bound of order one
mesh interval on the interval containing the first release. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.FieldMeshCovarianceProof

noncomputable section

open Bg FieldReverse

variable {n R : ℕ} [NeZero R] {β : ℝ}
local notation "State" => Config (Site R R) n
local notation "Ambient" => Site R R → Amb n
local notation "π" => torusLaw β R R n
local notation "Smooth" => ContDiff ℝ (⊤ : ℕ∞)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {q : ℝ≥0 → Ω → Config (Site R R) n}

private theorem centered_add_active (hq : IsLangevin β R P q)
    (F H : ℝ × Ambient → ℝ) (hF : Smooth F) (hH : Smooth H)
    (θ τ σ a b : ℝ) (hab : a ≤ b) (hb : b ≤ min τ σ) :
    centered q P θ (min τ σ) (F + H) a b =ᵐ[P]
      centered q P θ τ F a b + centered q P θ σ H a b := by
  let Y := stopped q θ τ F b - stopped q θ τ F a
  let Z := stopped q θ σ H b - stopped q θ σ H a
  have hY := ((stopped_memLp hq F hF θ τ b 4).sub
    (stopped_memLp hq F hF θ τ a 4)).integrable (by norm_num)
  have hZ := ((stopped_memLp hq H hH θ σ b 4).sub
    (stopped_memLp hq H hH θ σ a 4)).integrable (by norm_num)
  have he : stopped q θ (min τ σ) (F + H) b -
      stopped q θ (min τ σ) (F + H) a = Y + Z := by
    funext o
    simp only [Pi.add_apply, Pi.sub_apply, Y, Z, stopped,
      min_eq_left hb, min_eq_left (hab.trans hb), min_eq_left (le_min_iff.mp hb).1,
      min_eq_left (le_min_iff.mp hb).2, min_eq_left (hab.trans (le_min_iff.mp hb).1),
      min_eq_left (hab.trans (le_min_iff.mp hb).2)]
    ring
  filter_upwards [condExp_add hY hZ (past q (clock θ a))] with o ho
  unfold centered
  rw [he]
  change (Y + Z) o - condExp (past q (clock θ a)) P (Y + Z) o =
    (Y o - condExp (past q (clock θ a)) P Y o) +
      (Z o - condExp (past q (clock θ a)) P Z o)
  change condExp (past q (clock θ a)) P (Y + Z) o = _ at ho
  rw [ho]
  simp only [Pi.add_apply]
  ring

omit [IsProbabilityMeasure P] in
private theorem conditional_polarization {m : MeasurableSpace Ω}
    (X Y Z : Ω → ℝ) (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hZ : Z =ᵐ[P] X + Y) :
    (fun o => condExp m P (fun o => Z o ^ 2) o) =ᵐ[P]
      fun o => condExp m P (fun o => X o ^ 2) o +
        condExp m P (fun o => Y o ^ 2) o + 2 * condExp m P (fun o => X o * Y o) o := by
  have hiX := hX.integrable_sq
  have hiY := hY.integrable_sq
  have hiXY : Integrable (fun o => X o * Y o) P := hX.integrable_mul hY
  have h1 : (fun o => Z o ^ 2) =ᵐ[P]
      (fun o => X o ^ 2) + (fun o => Y o ^ 2) + (2 : ℝ) • (fun o => X o * Y o) :=
    hZ.mono fun o ho => by
      change Z o ^ 2 = X o ^ 2 + Y o ^ 2 + 2 * (X o * Y o)
      rw [ho, Pi.add_apply]
      ring
  have h2 := condExp_congr_ae (m := m) h1
  have h3 := condExp_add hiX hiY m
  have h4 := condExp_add (hiX.add hiY) (hiXY.smul (2 : ℝ)) m
  have h5 := condExp_smul (m := m) (2 : ℝ) (fun o => X o * Y o) (μ := P)
  filter_upwards [h2, h3, h4, h5] with o h2 h3 h4 h5
  rw [h2, h4, Pi.add_apply, h3, h5]
  rfl

omit [IsProbabilityMeasure P] in
private theorem conditional_product_bound {m : MeasurableSpace Ω}
    (X Y : Ω → ℝ) (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (C : ℝ)
    (hx : ∀ᵐ o ∂P, |condExp m P (fun o => X o ^ 2) o| ≤ C)
    (hy : ∀ᵐ o ∂P, |condExp m P (fun o => Y o ^ 2) o| ≤ C) :
    ∀ᵐ o ∂P, |condExp m P (fun o => X o * Y o) o| ≤ C := by
  have hiX := hX.integrable_sq
  have hiY := hY.integrable_sq
  have hiXY : Integrable (fun o => X o * Y o) P := hX.integrable_mul hY
  let v := (1 / 2 : ℝ) • ((fun o => X o ^ 2) + (fun o => Y o ^ 2))
  have hv : Integrable v P := (hiX.add hiY).smul _
  have hhi := condExp_mono (m := m) hiXY hv (.of_forall fun o => by
    change X o * Y o ≤ (1 / 2 : ℝ) * (X o ^ 2 + Y o ^ 2)
    nlinarith [sq_nonneg (X o - Y o)])
  have hlo := condExp_mono (m := m) hiXY.neg hv (.of_forall fun o => by
    change -(X o * Y o) ≤ (1 / 2 : ℝ) * (X o ^ 2 + Y o ^ 2)
    nlinarith [sq_nonneg (X o + Y o)])
  have hadd := condExp_add hiX hiY m
  have hsmul := condExp_smul (m := m) (1 / 2 : ℝ)
    ((fun o => X o ^ 2) + (fun o => Y o ^ 2)) (μ := P)
  have hneg := condExp_neg (m := m) (fun o => X o * Y o) (μ := P)
  filter_upwards [hx, hy, hhi, hlo, hadd, hsmul, hneg] with o hx hy hi lo hA hS hN
  change _ ≤ condExp m P v o at hi
  change condExp m P (-(fun o => X o * Y o)) o ≤ condExp m P v o at lo
  change condExp m P v o = _ at hS
  rw [hS, Pi.smul_apply, smul_eq_mul, hA, Pi.add_apply] at lo hi
  rw [hN, Pi.neg_apply] at lo
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith

/-- Bilinear rotational energy of two scalar tests. -/
@[expose] def pairEnergy (F H : Ambient → ℝ) (v : Ambient) : ℝ :=
  ∑ x : Site R R, ∑ a : RotPlane n,
    rotDeriv x (planeGenerator a) F v * rotDeriv x (planeGenerator a) H v

/-- Joint smoothness of the bilinear energy in time and ambient spins. -/
theorem pairEnergy_family_smooth (F H : ℝ × Ambient → ℝ) (hF : Smooth F) (hH : Smooth H) :
    Smooth (fun z : ℝ × Ambient => pairEnergy (fun v => F (z.1, v)) (fun v => H (z.1, v)) z.2) := by
  unfold pairEnergy
  exact ContDiff.sum fun x _ => ContDiff.sum fun a _ =>
    (rotation_family_smooth hF x (planeGenerator a)).mul
      (rotation_family_smooth hH x (planeGenerator a))

private theorem energy_add (F H : Ambient → ℝ) (hF : Smooth F) (hH : Smooth H)
    (v : Ambient) :
    rotationEnergy (F + H) v = rotationEnergy F v + rotationEnergy H v +
      2 * pairEnergy F H v := by
  have he (x : Site R R) (a : RotPlane n) :
      rotDeriv x (planeGenerator a) (F + H) v =
        rotDeriv x (planeGenerator a) F v + rotDeriv x (planeGenerator a) H v := by
    unfold rotDeriv
    rw [fderiv_add (hF.differentiable (by simp) v) (hH.differentiable (by simp) v)]
    rfl
  simp only [rotationEnergy, pairEnergy, he, add_sq, Finset.sum_add_distrib, Finset.mul_sum]
  ring

variable [IsProbabilityMeasure (torusLaw β R R n)]
variable (D : TransitionData n R β)

include D in
/-- Uniform conditional covariance error, with a linear remainder only on the
interval containing the earlier release. -/
theorem pair_estimates (hq : IsLangevin β R P q) (F H : ℝ × Ambient → ℝ)
    (hF : Smooth F) (hH : Smooth H) (θ T : ℝ) (hθ : 0 ≤ θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Set.Icc 0 T, ∀ σ ∈ Set.Icc 0 T,
      ∀ a b : ℝ, a ∈ Set.Icc 0 T → b ∈ Set.Icc 0 T → a ≤ b → θ * (b - a) ≤ 1 →
      ∀ᵐ o ∂P, |condExp (past q (clock θ a)) P
        (fun o => centered q P θ τ F a b o * centered q P θ σ H a b o) o -
        (if b ≤ min τ σ then
          2 * (θ * (b - a)) * pairEnergy (fun v => F (b, v)) (fun v => H (b, v))
            (ambient (q (clock θ a) o)) else 0)| ≤
        C * (θ * (b - a)) ^ 2 + (if a < min τ σ ∧ min τ σ < b then
          C * (θ * (b - a)) else 0) := by
  obtain ⟨C1, hC1, h1⟩ := stopped_estimates D hq F hF θ T hθ
  obtain ⟨C2, hC2, h2⟩ := stopped_estimates D hq H hH θ T hθ
  obtain ⟨C3, hC3, h3⟩ := stopped_estimates D hq (F + H) (hF.add hH) θ T hθ
  let C := 3 * (C1 + C2 + C3)
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, fun τ hτ σ hσ a b ha hb hab hstep => ?_⟩
  let X := centered q P θ τ F a b
  let Y := centered q P θ σ H a b
  let Z := centered q P θ (min τ σ) (F + H) a b
  let m := past q (clock θ a)
  let _ : MeasurableSpace Ω := mΩ
  let h := θ * (b - a)
  have hh : 0 ≤ h := mul_nonneg hθ (sub_nonneg.mpr hab)
  have hX := (centered_memLp hq F hF θ τ a b).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hY := (centered_memLp hq H hH θ σ a b).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  obtain ⟨-, hXa, hXb⟩ := h1 τ hτ a b ha hb hab hstep
  obtain ⟨-, hYa, hYb⟩ := h2 σ hσ a b ha hb hab hstep
  by_cases hbefore : b ≤ min τ σ
  · have hz := centered_add_active hq F H hF hH θ τ σ a b hab hbefore
    have hp := conditional_polarization (m := m) X Y Z hX hY hz
    have hzmem : min τ σ ∈ Set.Icc 0 T :=
      ⟨le_min hτ.1 hσ.1, (min_le_left _ _).trans hτ.2⟩
    have hzvar := (h3 (min τ σ) hzmem a b ha hb hab hstep).2.2 hbefore
    filter_upwards [hp, hXb ((le_min_iff.mp hbefore).1),
      hYb ((le_min_iff.mp hbefore).2), hzvar] with o hp hx hy hz
    simp only [ite_eq_left hbefore]
    have hnot : ¬(a < min τ σ ∧ min τ σ < b) := fun h => h.2.not_ge hbefore
    simp only [ite_eq_right hnot, add_zero]
    let v := ambient (q (clock θ a) o)
    let f := fun w => F (b, w)
    let g := fun w => H (b, w)
    have he := energy_add f g (hF.comp (contDiff_const.prodMk contDiff_id))
      (hH.comp (contDiff_const.prodMk contDiff_id)) v
    change |condExp m P (fun o => X o * Y o) o - 2 * h * pairEnergy f g v| ≤ C * h ^ 2
    change |condExp m P (fun o => X o ^ 2) o - 2 * h * rotationEnergy f v| ≤ C1 * h ^ 2 at hx
    change |condExp m P (fun o => Y o ^ 2) o - 2 * h * rotationEnergy g v| ≤ C2 * h ^ 2 at hy
    change |condExp m P (fun o => Z o ^ 2) o - 2 * h * rotationEnergy (f + g) v| ≤
      C3 * h ^ 2 at hz
    change condExp m P (fun o => Z o ^ 2) o =
      condExp m P (fun o => X o ^ 2) o + condExp m P (fun o => Y o ^ 2) o +
        2 * condExp m P (fun o => X o * Y o) o at hp
    rw [he, hp] at hz
    rw [abs_le] at hx hy hz ⊢
    dsimp [C]
    constructor <;> nlinarith [mul_nonneg hC1 (sq_nonneg h), mul_nonneg hC2 (sq_nonneg h),
      mul_nonneg hC3 (sq_nonneg h)]
  · simp only [ite_eq_right hbefore, sub_zero]
    by_cases hafter : min τ σ ≤ a
    · have he : X = 0 ∨ Y = 0 := by
        rw [min_le_iff] at hafter
        exact hafter.imp (centered_inactive F hab) (centered_inactive H hab)
      have hzero : (fun o => X o * Y o) = 0 := by
        rcases he with he | he <;> funext o <;> simp [he]
      change ∀ᵐ o ∂P, |condExp m P (fun o => X o * Y o) o| ≤ _
      rw [hzero, condExp_zero]
      exact .of_forall fun o => by
        simp only [Pi.zero_apply, abs_zero]
        split_ifs <;> positivity
    have hcross : a < min τ σ ∧ min τ σ < b := ⟨lt_of_not_ge hafter, lt_of_not_ge hbefore⟩
    simp only [ite_eq_left hcross]
    have hx : ∀ᵐ o ∂P, |condExp m P (fun o => X o ^ 2) o| ≤ C * h :=
      hXa.mono fun o ho => ho.trans (by dsimp [C]; nlinarith [mul_nonneg hh hC2, mul_nonneg hh hC3])
    have hy : ∀ᵐ o ∂P, |condExp m P (fun o => Y o ^ 2) o| ≤ C * h :=
      hYa.mono fun o ho => ho.trans (by dsimp [C]; nlinarith [mul_nonneg hh hC1, mul_nonneg hh hC3])
    exact (conditional_product_bound X Y hX hY (C * h) hx hy).mono fun o ho =>
      ho.trans (le_add_of_nonneg_left (by positivity))

end

end SigmaModel.FieldMeshCovarianceProof
