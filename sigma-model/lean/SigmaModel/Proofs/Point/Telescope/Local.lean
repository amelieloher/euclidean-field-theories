module

public import SigmaModel.Proofs.Point.Telescope.Step
public import SigmaModel.Proofs.Point.Telescope.Arrays
public import SigmaModel.Proofs.Bg.Forms.Penalty.GradientTests
public import SigmaModel.Proofs.Bg.Forms.Codifferential.Frame
public import SigmaModel.Proofs.Lift.UncutEquivariance.Plane
public import SigmaModel.Proofs.Model.Closable.Core
public import SigmaModel.Proofs.Mob.MeanCloseness.Norms

/-! Real and imaginary components of microscopic cylinder tests, L7557–L7564. -/

public section

open MeasureTheory
open scoped Matrix ENNReal RealInnerProductSpace

namespace SigmaModel.PointTelescope

open Bg FormCalc
noncomputable section

variable {G : Type} [Fintype G] {n : ℕ}

theorem local_derivative (F : LocalFun G n) (q : Config G n)
    (v : G → Amb n) (hv : ∀ x, inner ℝ (q x : Amb n) (v x) = 0) :
    fderiv ℝ (Penalty.extendLocal F) (ambientConfig q) v =
      ∑ x, ∑ j, (v x j : ℂ) * F.grad q x j := by
  classical
  have he : (∑ x : G, ∑ j : Fin n, v x j • frame q (x,j)) = v := by
    have hs (x : G) : (∑ j : Fin n, v x j • frame q (x,j)) = Pi.single x (v x) := by
      change (∑ j : Fin n, v x j •
        Pi.single (M := fun _ : G => Amb n) x (tang (q x : Amb n) (basisVec j))) = _
      simp_rw [← Pi.single_smul]
      change (∑ j : Fin n, LinearMap.single ℝ (fun _ : G => Amb n) x
        (v x j • tang (q x : Amb n) (basisVec j))) = _
      rw [← map_sum]
      simp only [tang, smul_sub, Finset.sum_sub_distrib, FormClasses.sum_smul_basisVec,
        smul_smul, ← Finset.sum_smul]
      have e : (∑ j, v x j * inner ℝ (q x : Amb n) (basisVec j)) = 0 := by
        calc
          _ = inner ℝ (q x : Amb n) (∑ j, v x j • basisVec j) := by
            simp only [inner_sum, real_inner_smul_right]
          _ = 0 := by rw [FormClasses.sum_smul_basisVec, hv x]
      rw [e, zero_smul, sub_zero]
      rfl
    simp_rw [hs]
    exact LinearMap.sum_single_apply (fun _ : G => Amb n) v
  conv_lhs => rw [← he]
  simp only [map_sum, map_smul, Complex.real_smul]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by
    congr 1
    exact Penalty.extendLocal_grad F q x j

omit [Fintype G] in
theorem liftGenerator_tangent (c : LiftLabel G n → ℝ) (q : Config G n) (x : G) :
    inner ℝ (q x : Amb n) (liftGenerator c x (q x)) = 0 := by
  have h := LiftUncut.generator_skew c x (q x) (q x)
  rw [real_inner_comm] at h
  linarith

theorem local_pairing (F : LocalFun G n) (q : Config G n) (c : LiftLabel G n → ℝ)
    (L : ℂ →L[ℝ] ℝ) :
    testDeriv (fun q => L (F.val q)) q c =
      ∑ x, ∑ j, liftGenerator c x (q x) j * L (F.grad q x j) := by
  let V := fun x => liftGenerator c x (q x)
  let C := Penalty.extendLocal F
  have hC := Penalty.extendLocal_smooth F
  have e : (fun q : Config G n => L (F.val q)) =
      fun q => (L ∘ C) (ambientConfig q) := by
    funext q
    exact congrArg L (Penalty.extendLocal_val F q).symm
  rw [e, testDeriv_fderiv _ ((L.contDiff.comp hC).differentiable (by simp))]
  have hd := (L.hasFDerivAt.comp (ambientConfig q)
    ((hC.differentiable (by simp)) (ambientConfig q)).hasFDerivAt).fderiv
  change fderiv ℝ (L ∘ C) (ambientConfig q) = _ at hd
  rw [hd, ContinuousLinearMap.comp_apply, local_derivative F q V
    (liftGenerator_tangent c q)]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro j _
  rw [← Complex.real_smul, map_smul, smul_eq_mul]

omit [Fintype G] in
theorem continuous_gradComponent (F : LocalFun G n) (x : G) (j : Fin n)
    (L : ℂ →L[ℝ] ℝ) :
    Continuous (fun q => L (F.grad q x j)) :=
  L.continuous.comp ((PiLp.continuous_apply 2 _ j).comp (ModelClosable.continuous_grad F x))

omit [Fintype G] in
theorem continuous_valueComponent (F : LocalFun G n) (L : ℂ →L[ℝ] ℝ) :
    Continuous (fun q => L (F.val q)) :=
  L.continuous.comp (ModelClosable.continuous_val F)

section Lifted

variable {X : TorusChain} {J L : ℕ} [NeZero L]
variable {S : HistoryData X n J} (P : LiftData (L := L) S)

@[expose] def microscopicComponent (x : X.Grp 0) (j : Fin n) (q : X.LocHistory J n) : ℝ :=
  liftGenerator (P.coeff 0 q) x (q 0 x) j

theorem microscopicComponent_eq (x : X.Grp 0) (j : Fin n) (q : X.LocHistory J n) :
    microscopicComponent P x j q =
      ∑ τ : RotPlane n, P.coeff 0 q (x,τ) * (planeGenerator τ (q 0 x) : Amb n) j := by
  unfold microscopicComponent liftGenerator
  simp only [sum_apply, smul_apply]
  change (EuclideanSpace.proj (𝕜 := ℝ) j) (∑ τ : RotPlane n,
    P.coeff 0 q (x,τ) • planeGenerator τ (q 0 x)) = _
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

theorem microscopicComponent_cont_factor (x : X.Grp 0) (j : Fin n) (τ : RotPlane n) :
    Continuous (fun q : X.LocHistory J n => (planeGenerator τ (q 0 x) : Amb n) j) :=
  (PiLp.continuous_apply 2 _ j).comp ((planeGenerator τ).continuous.comp
    (continuous_subtype_val.comp ((continuous_apply x).comp (continuous_apply 0))))

theorem microscopicComponent_measurable (x : X.Grp 0) (j : Fin n) :
    Measurable (microscopicComponent P x j) := by
  rw [show microscopicComponent P x j = fun q => ∑ τ : RotPlane n, P.coeff 0 q (x,τ) *
      (planeGenerator τ (q 0 x) : Amb n) j from funext (microscopicComponent_eq P x j)]
  exact Finset.measurable_sum _ fun τ _ =>
    ((measurable_pi_apply (x,τ)).comp (P.coeff_future 0 (Nat.zero_le _)).1).mul
      (microscopicComponent_cont_factor (X := X) (J := J) x j τ).measurable

theorem microscopicComponent_integrable (x : X.Grp 0) (j : Fin n) :
    Integrable (microscopicComponent P x j) S.μ := by
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  rw [show microscopicComponent P x j = fun q => ∑ τ : RotPlane n, P.coeff 0 q (x,τ) *
      (planeGenerator τ (q 0 x) : Amb n) j from funext (microscopicComponent_eq P x j)]
  exact integrable_finsetSum _ fun τ _ => integrable_mul_continuous
    (P.coeff_integrable 0 (Nat.zero_le _) (x,τ))
      (microscopicComponent_cont_factor (X := X) (J := J) x j τ)

theorem errorSum_eq (q : X.LocHistory J n) :
    (∑ k : Fin P.i, P.error k k.isLt q) = X.pointLiftErrors S.g S.b S.β P.D P.i P.hi P.A q := by
  unfold TorusChain.pointLiftErrors
  apply Finset.sum_congr rfl
  intro k _
  unfold LiftData.error TorusChain.liftHistoryError
  rw [P.coeff_eq_point (k.val+1) k.isLt q]
  rfl

theorem errorSum_measurable :
    Measurable (X.pointLiftErrors S.g S.b S.β P.D P.i P.hi P.A) := by
  rw [← show (fun q => ∑ k : Fin P.i, P.error k k.isLt q) =
    X.pointLiftErrors S.g S.b S.β P.D P.i P.hi P.A from funext (errorSum_eq P)]
  exact Finset.measurable_sum _ fun k _ => (P.error_future k k.isLt).1

theorem errorSum_integrable :
    Integrable (X.pointLiftErrors S.g S.b S.β P.D P.i P.hi P.A) S.μ := by
  rw [← show (fun q => ∑ k : Fin P.i, P.error k k.isLt q) =
    X.pointLiftErrors S.g S.b S.β P.D P.i P.hi P.A from funext (errorSum_eq P)]
  exact integrable_finsetSum _ fun k _ => P.error_integrable k k.isLt

theorem hat_microscopic_eq (x : X.Grp 0) (j : Fin n) (q : Config (X.Grp 0) n) :
    X.liftHat S.g S.b (microscopicComponent P x j) q =
      X.pointLifted S.g S.b (fun h => X.pointLiftedArray P.D h 0 P.i (Nat.zero_le _))
        P.A q x j := by
  change X.liftHat S.g S.b (microscopicComponent P x j) q =
    X.liftHat S.g S.b
      (fun h => liftGenerator (X.pointLiftedArray P.D h 0 P.i (Nat.zero_le _) (P.A h))
        x (h 0 x) j) q
  congr 1
  funext h
  unfold microscopicComponent
  rw [P.coeff_eq_point 0 (Nat.zero_le _) h]

end Lifted
end
end SigmaModel.PointTelescope

