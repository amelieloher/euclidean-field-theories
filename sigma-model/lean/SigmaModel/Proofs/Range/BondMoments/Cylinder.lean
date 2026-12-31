module

public import SigmaModel.Statements.Range.Bonds
public import SigmaModel.Proofs.Model.Closable.Core
public import SigmaModel.Proofs.Loc.Chords.ChartChord

/-! Smooth two-site quadratic cylinders and their projected gradients, P2:L6375–6388. -/

public section

open MeasureTheory Classical
open scoped InnerProductSpace ENNReal

namespace SigmaModel.RelaxBondTestEnergy

noncomputable section

variable {ι : Type*} {n : ℕ}

private def bondLinear (β : ℝ) (a b : ι) :
    (({a,b} : Finset ι) → Amb n) →L[ℝ] Amb n :=
  √β • (ContinuousLinearMap.proj ⟨a, by simp⟩ - ContinuousLinearMap.proj ⟨b, by simp⟩)

/-- A quadratic chord cylinder with a real constant subtracted. -/
def bondCylinder (β c : ℝ) (a b : ι) : LocalFun ι n where
  sites := {a,b}
  toFun u := ((‖bondLinear β a b u‖ ^ 2 - c : ℝ) : ℂ)
  smooth := Complex.ofRealCLM.contDiff.comp
    (((contDiff_norm_sq ℝ).comp (bondLinear β a b).contDiff).sub contDiff_const)

/-- The scaled difference of the two spins. -/
def chord (β : ℝ) (a b : ι) (q : Config ι n) : Amb n :=
  √β • ((q a : Amb n) - (q b : Amb n))

theorem chord_continuous (β : ℝ) (a b : ι) :
    Continuous (chord (n := n) β a b) := by
  unfold chord
  fun_prop

theorem bondCylinder_sites (β c : ℝ) (a b : ι) :
    (bondCylinder (n := n) β c a b).sites = {a,b} := by
  simp [bondCylinder]

theorem chord_eq (β : ℝ) (a b : ι) (q : Config ι n) :
    chord β a b q = √β • ((q a : Amb n) - (q b : Amb n)) := by
  simp [chord]

theorem bondCylinder_val (β c : ℝ) (a b : ι) (q : Config ι n) :
    (bondCylinder β c a b).val q = ↑(‖chord β a b q‖ ^ 2 - c) := by
  simp [LocalFun.val, bondCylinder, bondLinear, chord]

private def coeff (a b x : ι) : ℝ :=
  (if x = a then 1 else 0) - (if x = b then 1 else 0)

private theorem bondLinear_single (β : ℝ) (a b x : ι) (hx : x ∈ ({a,b} : Finset ι))
    (i : Fin n) :
    bondLinear β a b (Pi.single ⟨x,hx⟩ (EuclideanSpace.single i 1)) =
      (√β * coeff a b x) • EuclideanSpace.single i 1 := by
  let e : Amb n := EuclideanSpace.single i 1
  have hs (y : ({a,b} : Finset ι)) :
      (Pi.single ⟨x,hx⟩ e : ({a,b} : Finset ι) → Amb n) y =
        (if x = (y : ι) then (1 : ℝ) else 0) • e := by
    rw [Pi.single_apply]
    by_cases h : x = (y : ι)
    · rw [ite_eq_left (Subtype.ext h.symm), ite_eq_left h, one_smul]
    · rw [ite_eq_right (fun he : y = ⟨x,hx⟩ => h (congrArg Subtype.val he).symm),
        ite_eq_right h, zero_smul]
  simp only [bondLinear, coeff, smul_apply, sub_apply, ContinuousLinearMap.proj_apply,
    mul_smul, sub_smul]
  rw [hs, hs]

private theorem ambGrad_eq (β c : ℝ) (a b : ι) (q : Config ι n) (x : ι) (i : Fin n) :
    (bondCylinder β c a b).ambGrad q x i =
      ↑(2 * √β * coeff a b x * chord β a b q i : ℝ) := by
  classical
  by_cases hx : x ∈ ({a,b} : Finset ι)
  · have hx' : x ∈ (bondCylinder (n := n) β c a b).sites := hx
    simp only [LocalFun.ambGrad, hx', dite_true]
    let u : ({a,b} : Finset ι) → Amb n := fun y => q y
    have hD := Complex.ofRealCLM.hasFDerivAt.comp u
      (((bondLinear (n := n) β a b).hasFDerivAt.norm_sq).sub_const c)
    change fderiv ℝ (Complex.ofRealCLM ∘ fun v => ‖bondLinear β a b v‖ ^ 2 - c) u
      (Pi.single ⟨x,hx⟩ (EuclideanSpace.single i 1)) = _
    rw [hD.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, Complex.ofRealCLM_apply]
    rw [bondLinear_single]
    change (↑(2 • inner ℝ (chord β a b q)
      ((√β * coeff a b x) • EuclideanSpace.single i 1)) : ℂ) = _
    rw [two_nsmul, real_inner_smul_right, EuclideanSpace.inner_single_right]
    simp only [starRingEnd_apply, star_trivial]
    push_cast
    ring
  · have hxa : x ≠ a := fun h => hx (by simp [h])
    have hxb : x ≠ b := fun h => hx (by simp [h])
    simp [LocalFun.ambGrad, show x ∉ (bondCylinder β c a b).sites from hx,
      coeff, hxa, hxb]

private theorem grad_coord (β c : ℝ) (a b : ι) (q : Config ι n) (x : ι) (i : Fin n) :
    (bondCylinder β c a b).grad q x i =
      ↑(2 * √β * coeff a b x * Bg.spinProj (q x) (chord β a b q) i : ℝ) := by
  simp only [LocalFun.grad, PiLp.toLp_apply, ambGrad_eq]
  have hinner : inner ℝ (q x : Amb n) (chord β a b q) =
      ∑ j, (q x : Amb n) j * chord β a b q j := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [Bg.spinProj, PiLp.sub_apply, PiLp.smul_apply, hinner]
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_sum]
  simp only [mul_sub, Finset.sum_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem bondCylinder_grad_sq_le (β c : ℝ) (hβ : 0 ≤ β) (a b : ι)
    (q : Config ι n) (x : ι) :
    ‖(bondCylinder β c a b).grad q x‖ ^ 2 ≤
      if x ∈ ({a,b} : Finset ι) then 4 * β * ‖chord β a b q‖ ^ 2 else 0 := by
  have he : ‖(bondCylinder β c a b).grad q x‖ ^ 2 =
      (2 * √β * coeff a b x)^2 * ‖Bg.spinProj (q x) (chord β a b q)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    change ‖(bondCylinder β c a b).grad q x i‖ ^ 2 = _
    rw [grad_coord, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [he, mul_pow, mul_pow, Real.sq_sqrt hβ]
  have hp := LocChordWindow.proj_norm (q x) (chord β a b q)
  have hp' := pow_le_pow_left₀ (norm_nonneg _) hp 2
  by_cases hx : x ∈ ({a,b} : Finset ι)
  · rw [ite_eq_left hx]
    have hc : coeff a b x ^ 2 ≤ 1 := by
      unfold coeff
      split_ifs <;> norm_num
    calc
      _ ≤ 2^2 * β * 1 * ‖Bg.spinProj (q x) (chord β a b q)‖ ^ 2 := by gcongr
      _ ≤ _ := by norm_num; gcongr
  · rw [ite_eq_right hx]
    have ha : x ≠ a := fun h => hx (by simp [h])
    have hb : x ≠ b := fun h => hx (by simp [h])
    simp [coeff, ha, hb]

end

end SigmaModel.RelaxBondTestEnergy
