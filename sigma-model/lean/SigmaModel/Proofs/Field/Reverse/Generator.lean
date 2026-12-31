module

public import SigmaModel.Proofs.Field.Reverse.TorusHeat
import all SigmaModel.Proofs.Bg.Process.Torus.Existence
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Ring

/-!
# Generator calculus for `FieldReverse`

The second-order chain rule in the time units of L213–L226 gives the energy in
L8087–L8091. The rotation description of the gradient uses the torus process proof.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.FieldReverse

open Bg

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

local notation "Ambient" => ι → Amb n
local notation "Smooth" => ContDiff ℝ (⊤ : ℕ∞)

private theorem rotation_mul {F H : Ambient → ℝ} (hF : Smooth F) (hH : Smooth H)
    (x : ι) (A : Amb n →L[ℝ] Amb n) (v : Ambient) :
    rotDeriv x A (fun w => F w * H w) v =
      rotDeriv x A F v * H v + F v * rotDeriv x A H v := by
  unfold rotDeriv
  change (fderiv ℝ (F * H) v) _ = _
  rw [fderiv_mul (hF.differentiable (by simp) v) (hH.differentiable (by simp) v)]
  simp [mul_comm, add_comm]

private theorem rotation_scale {F : Ambient → ℝ} (hF : Smooth F)
    (x : ι) (A : Amb n →L[ℝ] Amb n) (v : Ambient) (c : ℝ) :
    rotDeriv x A (fun w => c * F w) v = c * rotDeriv x A F v := by
  unfold rotDeriv
  rw [fderiv_const_mul (hF.differentiable (by simp) v)]
  rfl

private theorem rotation_power {F : Ambient → ℝ} (hF : Smooth F)
    (x : ι) (A : Amb n →L[ℝ] Amb n) (v : Ambient) (c : ℝ) (k : ℕ) :
    rotDeriv x A (fun w => (F w - c) ^ k) v =
      (k : ℝ) * (F v - c) ^ (k - 1) * rotDeriv x A F v := by
  have hd : DifferentiableAt ℝ (fun w => F w - c) v :=
    (hF.sub contDiff_const).differentiable (by simp) v
  unfold rotDeriv
  change (fderiv ℝ ((fun w => F w - c) ^ k) v) _ = _
  rw [fderiv_pow k hd, fderiv_sub_const]
  simp [nsmul_eq_mul, smul_eq_mul]

private theorem rotation_power_twice {F : Ambient → ℝ} (hF : Smooth F)
    (x : ι) (A : Amb n →L[ℝ] Amb n) (v : Ambient) (c : ℝ) (k : ℕ) :
    rotDeriv x A (rotDeriv x A (fun w => (F w - c) ^ k)) v =
      (k : ℝ) * (F v - c) ^ (k - 1) * rotDeriv x A (rotDeriv x A F) v +
        (k : ℝ) * (k - 1 : ℝ) * (F v - c) ^ (k - 2) * rotDeriv x A F v ^ 2 := by
  have hd := TorusProcessExists.rotation_smooth hF x A
  have hp (l : ℕ) : Smooth (fun w => (F w - c) ^ l) := (hF.sub contDiff_const).pow l
  have he : rotDeriv x A (fun w => (F w - c) ^ k) =
      fun w => (k : ℝ) * ((F w - c) ^ (k - 1) * rotDeriv x A F w) := by
    funext w
    rw [rotation_power hF, mul_assoc]
  rw [he, rotation_scale ((hp _).mul hd), rotation_mul (hp _) hd, rotation_power hF]
  rcases k with _ | k
  · simp
  · push_cast
    simp only [add_sub_cancel_right]
    ring

/-- The generator evaluated on powers centered at an arbitrary real value. -/
theorem generator_power {V F : Ambient → ℝ} (hF : Smooth F) (v : Ambient) (c : ℝ) (k : ℕ) :
    spinDiffusionGen V (fun w => (F w - c) ^ k) v =
      (k : ℝ) * (F v - c) ^ (k - 1) * spinDiffusionGen V F v +
        (k : ℝ) * (k - 1 : ℝ) * (F v - c) ^ (k - 2) *
          ∑ x, ∑ a : RotPlane n, rotDeriv x (planeGenerator a) F v ^ 2 := by
  simp only [spinDiffusionGen, freeSpinGen, rotation_power hF, rotation_power_twice hF,
    mul_sub, Finset.sum_add_distrib, Finset.mul_sum]
  rw [add_sub_right_comm]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
  ring

/-- Smoothness of the drift on the ambient product of spin spaces. -/
theorem generator_smooth {V F : Ambient → ℝ} (hV : Smooth V) (hF : Smooth F) :
    Smooth (spinDiffusionGen V F) := by
  let rot := @TorusProcessExists.rotation_smooth ι _ n _
  unfold spinDiffusionGen freeSpinGen
  refine (ContDiff.sum fun x _ => ContDiff.sum fun a _ => ?_).sub
    (ContDiff.sum fun x _ => ContDiff.sum fun a _ => ?_)
  · exact rot (rot hF x _) x _
  · exact (rot hV x _).mul (rot hF x _)

private theorem rotation_sum {J : Type*} (l : Finset J) (F : J → Ambient → ℝ)
    (hF : ∀ j ∈ l, Smooth (F j)) (x : ι) (A : Amb n →L[ℝ] Amb n) (v : Ambient) :
    rotDeriv x A (fun w => ∑ j ∈ l, F j w) v =
      ∑ j ∈ l, rotDeriv x A (F j) v := by
  unfold rotDeriv
  rw [fderiv_fun_sum fun j hj => (hF j hj).differentiable (by simp) v]
  simp

/-- Linearity of the generator on finite linear combinations of smooth tests. -/
theorem generator_sum {J : Type*} (l : Finset J) (F : J → Ambient → ℝ)
    (hF : ∀ j ∈ l, Smooth (F j)) (V : Ambient → ℝ) (c : J → ℝ) (v : Ambient) :
    spinDiffusionGen V (fun w => ∑ j ∈ l, c j * F j w) v =
      ∑ j ∈ l, c j * spinDiffusionGen V (F j) v := by
  have hf (j) (hj : j ∈ l) : Smooth (fun v => c j * F j v) :=
    contDiff_const.mul (hF j hj)
  have hr (x : ι) (A : Amb n →L[ℝ] Amb n) :
      rotDeriv x A (fun w => ∑ j ∈ l, c j * F j w) =
        fun w => ∑ j ∈ l, c j * rotDeriv x A (F j) w := by
    funext w
    rw [rotation_sum l _ hf]
    exact Finset.sum_congr rfl fun j hj => rotation_scale (hF j hj) x A w (c j)
  have hrr (x : ι) (A : Amb n →L[ℝ] Amb n) :
      rotDeriv x A (fun w => ∑ j ∈ l, c j * rotDeriv x A (F j) w) v =
        ∑ j ∈ l, c j * rotDeriv x A (rotDeriv x A (F j)) v := by
    rw [rotation_sum l _ (fun j hj =>
      contDiff_const.mul (TorusProcessExists.rotation_smooth (hF j hj) x A))]
    exact Finset.sum_congr rfl fun j hj =>
      rotation_scale (TorusProcessExists.rotation_smooth (hF j hj) x A) x A v (c j)
  simp only [spinDiffusionGen, freeSpinGen, hr, hrr, Finset.mul_sum, mul_sub,
    Finset.sum_sub_distrib]
  congr 1
  · calc
      _ = ∑ x, ∑ j ∈ l, ∑ a : RotPlane n,
          c j * rotDeriv x (planeGenerator a) (rotDeriv x (planeGenerator a) (F j)) v :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  · calc
      _ = ∑ x, ∑ j ∈ l, ∑ a : RotPlane n,
          rotDeriv x (planeGenerator a) V v * (c j * rotDeriv x (planeGenerator a) (F j) v) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j ∈ l, ∑ x, ∑ a : RotPlane n,
          rotDeriv x (planeGenerator a) V v * (c j * rotDeriv x (planeGenerator a) (F j) v) :=
        Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => by ring

/-- The ambient rotational energy of a real test. -/
@[expose] def rotationEnergy (F : Ambient → ℝ) (v : Ambient) : ℝ :=
  ∑ x, ∑ a : RotPlane n, rotDeriv x (planeGenerator a) F v ^ 2

theorem rotationEnergy_smooth {F : Ambient → ℝ} (hF : Smooth F) :
    Smooth (rotationEnergy F) := by
  unfold rotationEnergy
  exact ContDiff.sum fun x _ => ContDiff.sum fun a _ =>
    (TorusProcessExists.rotation_smooth hF x (planeGenerator a)).pow 2

/-- A real component of a smooth complex local observable on the ambient product. -/
@[expose] def realAmbient (A : ℂ →L[ℝ] ℝ) (G : LocalFun ι n) (v : Ambient) : ℝ :=
  A (G.toFun fun x => v x)

omit [DecidableEq ι] in
theorem realAmbient_smooth (A : ℂ →L[ℝ] ℝ) (G : LocalFun ι n) :
    Smooth (realAmbient A G) :=
  A.contDiff.comp (TorusProcessExists.ambientTest_smooth G)

private theorem rotation_realAmbient (A : ℂ →L[ℝ] ℝ) (G : LocalFun ι n)
    (x : ι) (B : Amb n →L[ℝ] Amb n) (v : Ambient) :
    rotDeriv x B (realAmbient A G) v =
      A (rotDeriv x B (TorusProcessExists.ambientTest G) v) := by
  have hd := (TorusProcessExists.ambientTest_smooth G).differentiable (by simp) v
  have he := (A.hasFDerivAt.comp v hd.hasFDerivAt).fderiv
  unfold rotDeriv
  change fderiv ℝ (A ∘ TorusProcessExists.ambientTest G) v _ = _
  rw [he]
  rfl

private theorem squared_gradient_rotations (G : LocalFun ι n) (q : Config ι n) (x : ι) :
    ‖G.grad q x‖ ^ 2 =
      ∑ a : RotPlane n, ‖rotDeriv x (planeGenerator a)
        (TorusProcessExists.ambientTest G) (ambientConfig q)‖ ^ 2 := by
  have h := congrArg Complex.re (TorusProcessExists.inner_gradient G G q x)
  rw [inner_self_eq_norm_sq_to_K] at h
  change (Complex.ofReal ‖G.grad q x‖ ^ 2).re = _ at h
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at h
  simpa only [Complex.ofReal_re, Complex.re_sum, ← Complex.sq_norm,
    Complex.mul_conj, mul_comm] using h

/-- The energy of a contractive real component is bounded by the complex energy. -/
theorem realAmbient_energy_le (A : ℂ →L[ℝ] ℝ) (hA : ∀ z, |A z| ≤ ‖z‖)
    (G : LocalFun ι n) (q : Config ι n) :
    rotationEnergy (realAmbient A G) (ambientConfig q) ≤ ∑ x, ‖G.grad q x‖ ^ 2 := by
  unfold rotationEnergy
  refine Finset.sum_le_sum fun x _ => ?_
  rw [squared_gradient_rotations]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [rotation_realAmbient, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hA _) 2

end

end SigmaModel.FieldReverse
