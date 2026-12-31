module

public import SigmaModel.Proofs.Lift.OffsetZeros.Rotation
public import SigmaModel.Proofs.Lift.UncutEquivariance.ScoreDerivative

/-! Simultaneous same-plane rotations and zero derivatives for LiftOffsetZeros, L4086–L4094. -/

public section

open scoped Matrix
namespace SigmaModel.LiftOffset
open Bg Tools LiftTwisted
open Classical
noncomputable section

variable {G H : Type} [Fintype G] [Fintype H] {n : ℕ}

def commonArray (τ : RotPlane n) : LiftLabel H n → ℝ := fun a =>
  if a.2 = τ then 1 else 0

def planeFlow (τ : RotPlane n) (t : ℝ) : Amb n ≃ₗᵢ[ℝ] Amb n :=
  rotationExpIso (planeGenerator τ) (Harmonics.plane_skew τ) t

theorem flow_conj_fixed (τ : RotPlane n) (t : ℝ) :
    (planeFlow τ t).conjStarAlgEquiv (planeGenerator τ) = planeGenerator τ := by
  let R := planeGenerator τ
  have hc : Commute (t • R) R := by
    show (t • R) * R = R * (t • R)
    ext1 v
    change t • R (R v) = R (t • R v)
    rw [map_smul]
  have h := hc.exp_left
  let r := planeFlow τ t
  have he (v : Amb n) : r (R v) = R (r v) :=
    DFunLike.congr_fun h.eq v
  ext1 v
  change r (R (r.symm v)) = R v
  rw [he, r.apply_symm_apply]

omit [Fintype G] in
private theorem common_generator (τ : RotPlane n) (x : G) :
    liftGenerator (commonArray τ) x = planeGenerator τ := by
  unfold liftGenerator commonArray
  rw [show (fun a : RotPlane n => (if a = τ then (1 : ℝ) else 0) • planeGenerator a) =
    fun a => if a = τ then planeGenerator a else 0 by
      funext a
      by_cases ha : a = τ
      · rw [ite_eq_left ha, ite_eq_left ha, one_smul]
      · rw [ite_eq_right ha, ite_eq_right ha]
        exact zero_smul ℝ (planeGenerator a)]
  simp

omit [Fintype G] in
private theorem common_curve (τ : RotPlane n) (q : Config G n) :
    HasDerivAt (fun t => ambientConfig (rotConfig (planeFlow τ t) q))
      (fun x => planeGenerator τ (q x)) 0 := by
  apply hasDerivAt_pi.mpr
  intro x
  change HasDerivAt (fun t : ℝ => NormedSpace.exp (t • planeGenerator τ) (q x : Amb n))
    (planeGenerator τ (q x)) 0
  simpa only [rotationExp_zero, one_apply_eq_self] using
    hasDerivAt_rotationExp_apply (planeGenerator τ) 0 (q x : Amb n)

omit [Fintype G] in
private theorem common_curve_zero (τ : RotPlane n) (q : Config G n) :
    ambientConfig (rotConfig (planeFlow τ 0) q) = ambientConfig q := by
  funext x
  change NormedSpace.exp ((0 : ℝ) • planeGenerator τ) (q x : Amb n) = q x
  rw [rotationExp_zero]
  rfl

/-- The sum of all lifted same-plane derivatives annihilates a smooth invariant scalar. -/
theorem common_along_zero {U : LiftKernel G H n}
    (hRow : ∀ q V (a : RotPlane n → ℝ) x, (U q V *ᵥ fun Y => a Y.2) x = a x.2)
    (τ : RotPlane n) {F : Config G n → Config H n → ℝ} (hs : Smooth F)
    (hi : ∀ t q V, F (rotConfig (planeFlow τ t) q) (rotConfig (planeFlow τ t) V) = F q V)
    (q : Config G n) (V : Config H n) :
    liftAlong U (commonArray τ) F q V = 0 := by
  obtain ⟨f, hf, ef⟩ := hs
  let P : G → H → ℝ := fun _ _ => (Fintype.card H : ℝ)⁻¹
  -- Use the constant plane prediction solely to compute the common directional derivative.
  by_cases hH : Nonempty H
  · have := hH
    have hrowP (x : LiftLabel G n) :
        (liftPlaneKernel P *ᵥ (commonArray τ : LiftLabel H n → ℝ)) x =
          commonArray τ x := by
      obtain ⟨x,a⟩ := x
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, liftPlaneKernel,
        Matrix.of_apply, commonArray, P]
      by_cases ha : a = τ
      · subst a
        simp [show (Fintype.card H : ℝ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero]
      · simp [ha, mul_ite]
    have eqU : liftAlong U (commonArray τ) F q V =
        liftJointDiv F (fun _ _ => liftPlaneKernel P) (commonArray τ) q V := by
      unfold liftAlong liftJointDiv liftDiv
      have hconst (α : LiftLabel G n) :
          liftBasisDeriv α (fun _ => commonArray τ α) q = 0 := by
        rw [show (fun _ : Config G n => commonArray τ α) =
          fun p => (fun _ : G → Amb n => commonArray τ α) (ambientConfig p) from rfl,
          liftBasisDeriv_eq_rotDeriv α (differentiable_const _)]
        simp [rotDeriv]
      have hrow (α : LiftLabel G n) : (U q V *ᵥ
          (commonArray τ : LiftLabel H n → ℝ)) α = commonArray τ α :=
        hRow q V (fun a => if a = τ then 1 else 0) α
      simp only [hrow, hconst, hrowP, sub_zero]
    rw [eqU, LiftUncut.jointDiv_derivative F f P _ q V hf ef]
    have hvel : liftVelocity (fun _ _ => liftPlaneKernel P) (commonArray τ) q V =
        (fun x => planeGenerator τ (q x), fun y => planeGenerator τ (V y)) := by
      unfold liftVelocity
      congr 1
      · funext x
        rw [show liftPlaneKernel P *ᵥ (commonArray τ : LiftLabel H n → ℝ) =
          commonArray τ from funext hrowP, common_generator]
      · funext y
        rw [common_generator]
    rw [hvel]
    have hcurve := (common_curve τ q).prodMk (common_curve τ V)
    have hder := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hcurve
    rw [show (ambientConfig (rotConfig (planeFlow τ 0) q),
        ambientConfig (rotConfig (planeFlow τ 0) V)) =
        (ambientConfig q, ambientConfig V) from Prod.ext (common_curve_zero τ q)
          (common_curve_zero τ V)] at hder
    have he : (fun t => f (ambientConfig (rotConfig (planeFlow τ t) q),
        ambientConfig (rotConfig (planeFlow τ t) V))) = fun _ : ℝ => F q V := by
      funext t
      rw [ef, hi]
    change HasDerivAt (fun t => f (ambientConfig (rotConfig (planeFlow τ t) q),
      ambientConfig (rotConfig (planeFlow τ t) V))) _ 0 at hder
    rw [he] at hder
    exact hder.unique (hasDerivAt_const _ _)
  · have : IsEmpty H := not_nonempty_iff.mp hH
    have hg : IsEmpty (LiftLabel G n) := ⟨fun x => by
      have hr := hRow q V (fun _ => 1) x
      simp [Matrix.mulVec, dotProduct] at hr⟩
    simp [liftAlong]

/-- Linearity of the lifted derivative in its scalar argument. -/
theorem along_sum {I : Type*} [Fintype I] {U : LiftKernel G H n}
    (A : LiftLabel H n → ℝ) (F : I → Config G n → Config H n → ℝ)
    (hs : ∀ j, Smooth (F j)) (q : Config G n) (V : Config H n) :
    liftAlong U A (fun p v => ∑ j, F j p v) q V =
      ∑ j, liftAlong U A (F j) q V := by
  have hl (α : LiftLabel G n) :
      liftBasisDeriv α (fun p => ∑ j, F j p V) q =
        ∑ j, liftBasisDeriv α (fun p => F j p V) q := by
    simpa only [one_mul] using basis_weighted_sum (fun j p => F j p V) (fun j => by
      obtain ⟨f,hf,ef⟩ := hs j
      exact ⟨fun p => f (p, ambientConfig V),
        (hf.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp),
        fun p => ef p V⟩) (fun _ => 1) α q
  have hr (α : LiftLabel H n) :
      liftBasisDeriv α (fun v => ∑ j, F j q v) V =
        ∑ j, liftBasisDeriv α (F j q) V := by
    simpa only [one_mul] using basis_weighted_sum (fun j v => F j q v) (fun j => by
      obtain ⟨f,hf,ef⟩ := hs j
      exact ⟨fun v => f (ambientConfig q, v),
        (hf.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp),
        fun v => ef q v⟩) (fun _ => 1) α V
  simp only [liftAlong, hl, hr, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun α j => (U q V *ᵥ A) α *
    liftBasisDeriv α (fun p => F j p V) q),
    Finset.sum_comm (f := fun α j => A α * liftBasisDeriv α (F j q) V)]

theorem along_array_sum (U : LiftKernel G H n) (A : LiftLabel H n → ℝ)
    (F : Config G n → Config H n → ℝ) (q : Config G n) (V : Config H n) :
    liftAlong U A F q V = ∑ α, A α * liftAlong U (Pi.single α 1) F q V := by
  unfold liftAlong
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_mul, zero_mul, one_mul,
    mul_add, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro α _
  ring

theorem common_along_sum (U : LiftKernel G H n) (τ : RotPlane n)
    (F : Config G n → Config H n → ℝ) (q : Config G n) (V : Config H n) :
    liftAlong U (commonArray τ) F q V = ∑ y, liftAlong U (Pi.single (y,τ) 1) F q V := by
  rw [along_array_sum, Fintype.sum_prod_type]
  simp [commonArray, ite_mul]

theorem common_div_sum {U : LiftKernel G H n} (hU : LiftSmoothKernel U)
    (τ : RotPlane n) (F : Config G n → Config H n → ℝ) (q : Config G n)
    (V : Config H n) :
    liftJointDiv F U (commonArray τ) q V =
      ∑ y, liftJointDiv F U (Pi.single (y,τ) 1) q V := by
  rw [jointDiv_eq_sum hU, Fintype.sum_prod_type]
  simp [commonArray, ite_mul]

theorem common_div_along {U : LiftKernel G H n}
    (hRow : ∀ q V (a : RotPlane n → ℝ) x, (U q V *ᵥ fun Y => a Y.2) x = a x.2)
    (τ : RotPlane n) (F : Config G n → Config H n → ℝ) (q : Config G n)
    (V : Config H n) :
    liftJointDiv F U (commonArray τ) q V = liftAlong U (commonArray τ) F q V := by
  have hrow (p : Config G n) (α : LiftLabel G n) :
      (U p V *ᵥ (commonArray τ : LiftLabel H n → ℝ)) α = commonArray τ α :=
    hRow p V (fun a => if a = τ then 1 else 0) α
  have hconst (α : LiftLabel G n) :
      liftBasisDeriv α (fun _ => commonArray τ α) q = 0 := by
    rw [show (fun _ : Config G n => commonArray τ α) =
      fun p => (fun _ : G → Amb n => commonArray τ α) (ambientConfig p) from rfl,
      liftBasisDeriv_eq_rotDeriv α (differentiable_const _)]
    simp [rotDeriv]
  simp only [liftJointDiv, liftDiv, liftAlong, hrow, hconst, sub_zero]

theorem along_zero (U : LiftKernel G H n) (A : LiftLabel H n → ℝ)
    (q : Config G n) (V : Config H n) :
    liftAlong U A (fun _ _ => 0) q V = 0 := by
  have hc {I : Type} [Fintype I] (α : LiftLabel I n) (p : Config I n) :
      liftBasisDeriv α (fun _ => 0) p = 0 := by
    rw [show (fun _ : Config I n => (0 : ℝ)) =
      fun p => (fun _ : I → Amb n => (0 : ℝ)) (ambientConfig p) from rfl,
      liftBasisDeriv_eq_rotDeriv α (differentiable_const _)]
    simp [rotDeriv]
  simp [liftAlong, hc]

end
end SigmaModel.LiftOffset
