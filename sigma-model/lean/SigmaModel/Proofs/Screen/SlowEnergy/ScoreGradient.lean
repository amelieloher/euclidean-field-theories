module

public import SigmaModel.Proofs.Screen.SlowEnergy.Rotation

/-!
# The gradient of the rotation score for ScreenSlowEnergy and ScreenSmallEnergy

The support and size of the one-form source in L5829 and L5837–L5843.
-/

public section

open scoped InnerProductSpace

namespace SigmaModel.ScreenEnergy

open FormCalc Bg

noncomputable section

variable {ι : Type} [Fintype ι] {n : ℕ}

private theorem rotScore_deriv (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (hc : ∀ x y, c x y = c y x) (f : ι → ℝ) (A : RotationMatrix n)
    (hA : A.transpose = -A) (u v : ι → Amb n) :
    fderiv ℝ (rotScore (𝕜 := ℝ) β c g f A) u v =
      -(β * ((∑ x, ∑ y, c x y * (f x - f y) * ⟪rotationMap A (v x), u y⟫_ℝ) +
        ∑ x, f x * ⟪rotationMap A (v x), g x⟫_ℝ)) := by
  let L (x : ι) (t : ℝ) := u x + t • v x
  have hL (x : ι) : HasDerivAt (L x) (v x) 0 := by
    simpa [L] using ((hasDerivAt_id (0 : ℝ)).smul_const (v x)).const_add (u x)
  have hAL (x : ι) :
      HasDerivAt (fun t => rotationMap A (L x t)) (rotationMap A (v x)) 0 :=
    (rotationMap A).hasFDerivAt.comp_hasDerivAt _ (hL x)
  have h₁ (x y : ι) : HasDerivAt
      (fun t => c x y * (f x - f y) * ⟪rotationMap A (L x t), L y t⟫_ℝ)
      (c x y * (f x - f y) *
        (⟪rotationMap A (v x), u y⟫_ℝ + ⟪rotationMap A (u x), v y⟫_ℝ)) 0 := by
    simpa [L, add_comm] using ((hAL x).inner ℝ (hL y)).const_mul (c x y * (f x - f y))
  have h₂ (x : ι) : HasDerivAt (fun t => f x * ⟪rotationMap A (L x t), g x⟫_ℝ)
      (f x * ⟪rotationMap A (v x), g x⟫_ℝ) 0 := by
    simpa using ((hAL x).inner ℝ (hasDerivAt_const 0 (g x))).const_mul (f x)
  have ha := HasDerivAt.fun_sum (u := (Finset.univ : Finset ι)) fun x _ =>
    HasDerivAt.fun_sum (u := (Finset.univ : Finset ι)) fun y _ => h₁ x y
  have hb := HasDerivAt.fun_sum (u := (Finset.univ : Finset ι)) fun x _ => h₂ x
  have hcalc := (line_deriv _ ((rotScore_contDiff β c g f A).differentiable (by simp)) u v).unique
    (((ha.div_const 2).add hb).const_mul β).neg
  have hsym :
      (∑ x, ∑ y, c x y * (f x - f y) * ⟪rotationMap A (u x), v y⟫_ℝ) =
        ∑ x, ∑ y, c x y * (f x - f y) * ⟪rotationMap A (v x), u y⟫_ℝ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hc y x, rotationMap_skew hA, real_inner_comm (rotationMap A (v x))]
    ring
  rw [hcalc]
  simp only [mul_add, Finset.sum_add_distrib, hsym]
  ring

/-- At one site, the score derivative is a weighted sum over that site's bonds. -/
theorem rotScore_deriv_frame (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (hc : ∀ x y, c x y = c y x) (f : ι → ℝ) (A : RotationMatrix n)
    (hA : A.transpose = -A) (q : Config ι n) (x : ι) (i : Fin n) :
    fderiv ℝ (rotScore (𝕜 := ℝ) β c g f A) (ambient q) (frame q (x, i)) =
      -(β * ((∑ y, c x y * (f x - f y) *
        ⟪rotationMap A (tang (q x) (basisVec i)), (q y : Amb n)⟫_ℝ) +
        f x * ⟪rotationMap A (tang (q x) (basisVec i)), g x⟫_ℝ)) := by
  classical
  rw [rotScore_deriv β c g hc f A hA]
  have hq (y : ι) : frame q (x, i) y =
      if y = x then tang (q x : Amb n) (basisVec i) else 0 := by
    by_cases hy : y = x <;> simp [frame, ambFrame, ambient, hy, Pi.single_eq_of_ne]
  let v := tang (q x : Amb n) (basisVec i)
  have h₁ : (∑ z, ∑ y, c z y * (f z - f y) *
      ⟪rotationMap A (frame q (x, i) z), (q y : Amb n)⟫_ℝ) =
        ∑ y, c x y * (f x - f y) * ⟪rotationMap A v, (q y : Amb n)⟫_ℝ := by
    rw [Finset.sum_eq_single x]
    · simp [hq, v]
    · intro z _ hz
      simp [hq, hz]
    · simp
  have h₂ : (∑ z, f z * ⟪rotationMap A (frame q (x, i) z), g z⟫_ℝ) =
      f x * ⟪rotationMap A v, g x⟫_ℝ := by
    rw [Finset.sum_eq_single x]
    · simp [hq, v]
    · intro z _ hz
      simp [hq, hz]
    · simp
  simp only [ambient, h₁, h₂, v]

/-- The score gradient vanishes at a site where the amplitude and all its neighbours vanish. -/
theorem rotScore_deriv_frame_eq_zero (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (hc : ∀ x y, c x y = c y x) (f : ι → ℝ) (A : RotationMatrix n)
    (hA : A.transpose = -A) (q : Config ι n) (x : ι) (i : Fin n)
    (hx : f x = 0) (hy : ∀ y, c x y ≠ 0 → f y = 0) :
    fderiv ℝ (rotScore (𝕜 := ℝ) β c g f A) (ambient q) (frame q (x, i)) = 0 := by
  rw [rotScore_deriv_frame β c g hc f A hA]
  have h (y : ι) : c x y * (f x - f y) = 0 := by
    by_cases h : c x y = 0
    · rw [h, zero_mul]
    · rw [hx, hy y h, sub_self, mul_zero]
  simp_rw [h]
  simp [hx]

end

end SigmaModel.ScreenEnergy
