module

public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.GreenSymmetry
public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.EnergyBounds
public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.DiscreteTaylor

/-!
# The quadratic correction to the torus Green gradient

At L2595–L2598 the one-step correction at zero fixes the quadratic term.
Third differences control the error through two coordinate path sums.
-/

public section

namespace SigmaModel.Bg.GreenBounds

private noncomputable def greenQuadratic (s : ℕ) (x : Lattice) : ℝ :=
  (∑ i, (x i : ℝ) ^ 2) / (4 * (s : ℝ) ^ 2)

private noncomputable def greenRemainder (s : ℕ) [NeZero s] (x : Lattice) : ℝ :=
  torusGreen (reduceSite s s x) - planeGreen x - greenQuadratic s x

private theorem signedStep_sq_sum (u : Fin 2 × Bool) :
    (∑ i, (signedStep u i : ℝ) ^ 2) = 1 := by
  rcases u with ⟨i, b⟩
  fin_cases i <;> cases b <;> norm_num [Fin.sum_univ_two, signedStep_apply]

private theorem signedStep_radius (u : Fin 2 × Bool) : latticeRadius (signedStep u) = 1 := by
  have h : latticeRadius (signedStep u) ^ 2 = 1 := by rw [latticeRadius_sq, signedStep_sq_sum]
  nlinarith only [h, latticeRadius_nonneg (signedStep u)]

private def reverseStep (u : Fin 2 × Bool) : Fin 2 × Bool := (u.1, !u.2)

private theorem signedStep_reverse (u : Fin 2 × Bool) :
    signedStep (reverseStep u) = -signedStep u := by
  rcases u with ⟨i, b⟩
  cases b <;> simp [reverseStep, signedStep]

private theorem quadratic_diff (s : ℕ) [NeZero s] (u : Fin 2 × Bool) (x : Lattice) :
    greenDiff [u] (greenQuadratic s) x =
      (∑ i, (signedStep u i : ℝ) * (x i : ℝ)) / (2 * (s : ℝ) ^ 2) +
        1 / (4 * (s : ℝ) ^ 2) := by
  have hs : (s : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
  simp only [greenDiff, greenQuadratic, Pi.add_apply, Int.cast_add, add_sq, Finset.sum_add_distrib,
    signedStep_sq_sum]
  have h : (∑ i, 2 * (x i : ℝ) * (signedStep u i : ℝ)) =
      2 * ∑ i, (signedStep u i : ℝ) * (x i : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h]
  field_simp
  ring

private theorem quadratic_second_diff (s : ℕ) [NeZero s] (v u : Fin 2 × Bool) (x : Lattice) :
    greenDiff [v, u] (greenQuadratic s) x =
      (∑ i, (signedStep u i : ℝ) * (signedStep v i : ℝ)) / (2 * (s : ℝ) ^ 2) := by
  change greenDiff [u] (greenQuadratic s) (x + signedStep v) -
    greenDiff [u] (greenQuadratic s) x = _
  simp only [quadratic_diff, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
  ring

private theorem quadratic_third_diff (s : ℕ) [NeZero s] (w v u : Fin 2 × Bool) (x : Lattice) :
    greenDiff [w, v, u] (greenQuadratic s) x = 0 := by
  change greenDiff [v, u] (greenQuadratic s) (x + signedStep w) -
    greenDiff [v, u] (greenQuadratic s) x = 0
  simp only [quadratic_second_diff, sub_self]

private theorem remainder_first_zero (s : ℕ) [NeZero s] (u : Fin 2 × Bool) :
    greenDiff [u] (greenRemainder s) 0 = 0 := by
  have hs : (s : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
  unfold greenRemainder
  simp only [greenDiff_sub, quadratic_diff, Pi.zero_apply, Int.cast_zero, mul_zero,
    Finset.sum_const_zero,
    zero_div, zero_add]
  change (torusGreen (reduceSite s s (0 + signedStep u)) - torusGreen (reduceSite s s 0)) -
    (planeGreen (0 + signedStep u) - planeGreen 0) - 1 / (4 * (s : ℝ) ^ 2) = 0
  rw [zero_add, map_zero, torusGreen_at_signedStep, planeGreen_at_signedStep]
  field_simp
  ring

private def reflectCoordinate (i : Fin 2) (x : Lattice) : Lattice :=
  Function.update x i (-x i)

private theorem remainder_reflect (s : ℕ) [NeZero s] (i : Fin 2) (x : Lattice) :
    greenRemainder s (reflectCoordinate i x) = greenRemainder s x := by
  have e₀ : reflectCoordinate 0 x = ![-x 0, x 1] := by
    ext j
    fin_cases j <;> simp [reflectCoordinate]
  have e₁ : reflectCoordinate 1 x = ![x 0, -x 1] := by
    ext j
    fin_cases j <;> simp [reflectCoordinate]
  unfold greenRemainder
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · rw [e₀, planeGreen_reflect_first]
    rw [show reduceSite s s ![-x 0, x 1] = (-(reduceSite s s x).1, (reduceSite s s x).2) by
      simp [reduceSite], torusGreen_reflect_first]
    simp [greenQuadratic, Fin.sum_univ_two]
  · rw [e₁, planeGreen_reflect_second]
    rw [show reduceSite s s ![x 0, -x 1] = ((reduceSite s s x).1, -(reduceSite s s x).2) by
      simp [reduceSite], torusGreen_reflect_second]
    simp [greenQuadratic, Fin.sum_univ_two]

private theorem remainder_first_reflect (s : ℕ) [NeZero s] {u v : Fin 2 × Bool}
    (hv : v.1 ≠ u.1) :
    greenDiff [u] (greenRemainder s) (signedStep v) =
      greenDiff [u] (greenRemainder s) (-signedStep v) := by
  have h₁ : reflectCoordinate v.1 (signedStep v + signedStep u) = -signedStep v + signedStep u := by
    ext i
    by_cases hi : i = v.1
    · subst i
      simp [reflectCoordinate, signedStep_apply, hv]
    · simp [reflectCoordinate, signedStep_apply, hi]
  have h₂ : reflectCoordinate v.1 (signedStep v) = -signedStep v := by
    ext i
    by_cases hi : i = v.1
    · subst i
      simp [reflectCoordinate]
    · simp [reflectCoordinate, signedStep_apply, hi]
  have e₁ := remainder_reflect s v.1 (signedStep v + signedStep u)
  have e₂ := remainder_reflect s v.1 (signedStep v)
  rw [h₁] at e₁
  rw [h₂] at e₂
  change greenRemainder s (signedStep v + signedStep u) - greenRemainder s (signedStep v) =
    greenRemainder s (-signedStep v + signedStep u) - greenRemainder s (-signedStep v)
  rw [e₁, e₂]

private theorem remainder_second_zero_bound (s : ℕ) [NeZero s] (hs : 3 ≤ s)
    (B : ℝ) (hB : 0 ≤ B)
    (h₃ : ∀ y, latticeRadius y < (s : ℝ) / 2 → ∀ w v u,
      |greenDiff [w, v, u] (greenRemainder s) y| ≤ B)
    (v u : Fin 2 × Bool) :
    |greenDiff [v, u] (greenRemainder s) 0| ≤ B := by
  let H := greenRemainder s
  let F := greenDiff [u] H
  have hF₀ : F 0 = 0 := remainder_first_zero s u
  have hFneg : F (-signedStep u) = 0 := by
    have hu := remainder_first_zero s (reverseStep u)
    change H (0 + signedStep (reverseStep u)) - H 0 = 0 at hu
    change H (-signedStep u + signedStep u) - H (-signedStep u) = 0
    rw [zero_add, signedStep_reverse] at hu
    rw [neg_add_cancel]
    linarith only [hu]
  have hR₀ : latticeRadius (0 : Lattice) < (s : ℝ) / 2 := by
    have hs₀ : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
    have h : (fun i : Fin 2 => (((0 : Lattice) i : ℤ) : ℝ)) = 0 := by funext i; simp
    rw [latticeRadius, h, WithLp.toLp_zero, norm_zero]
    positivity
  by_cases hv : v.1 = u.1
  · have huv : v = u ∨ v = reverseStep u := by
      rcases u with ⟨i, b⟩
      rcases v with ⟨j, c⟩
      change j = i at hv
      subst j
      cases b <;> cases c <;> simp [reverseStep]
    rcases huv with rfl | rfl
    · have h := h₃ 0 hR₀ v (reverseStep v) v
      change |(F ((0 + signedStep v) + signedStep (reverseStep v)) - F (0 + signedStep v)) -
        (F (0 + signedStep (reverseStep v)) - F 0)| ≤ B at h
      rw [signedStep_reverse, zero_add, zero_add, add_neg_cancel, hF₀, hFneg,
        sub_zero, sub_zero, zero_sub, abs_neg] at h
      change |F (0 + signedStep v) - F 0| ≤ B
      rwa [zero_add, hF₀, sub_zero]
    · change |F (0 + signedStep (reverseStep u)) - F 0| ≤ B
      rw [zero_add, signedStep_reverse, hF₀, hFneg, sub_self, abs_zero]
      exact hB
  · have hR : latticeRadius (-signedStep v) < (s : ℝ) / 2 := by
      rw [← signedStep_reverse, signedStep_radius]
      have h : (3 : ℝ) ≤ s := by exact_mod_cast hs
      linarith only [h]
    have he : F (signedStep v) = F (-signedStep v) := remainder_first_reflect s hv
    have h := h₃ (-signedStep v) hR v v u
    change |(F ((-signedStep v + signedStep v) + signedStep v) -
      F (-signedStep v + signedStep v)) - (F (-signedStep v + signedStep v) -
        F (-signedStep v))| ≤ B at h
    rw [neg_add_cancel, zero_add, ← he, hF₀, sub_zero, zero_sub,
      sub_neg_eq_add, ← two_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
    change |F (0 + signedStep v) - F 0| ≤ B
    rw [zero_add, hF₀, sub_zero]
    linarith only [h, abs_nonneg (F (signedStep v))]

private theorem remainder_gradient_bound (s : ℕ) [NeZero s] (hs : 3 ≤ s)
    (B : ℝ) (hB : 0 ≤ B)
    (h₃ : ∀ y, latticeRadius y < (s : ℝ) / 2 → ∀ w v u,
      |greenDiff [w, v, u] (greenRemainder s) y| ≤ B)
    (x : Lattice) (hx : latticeRadius x ≤ (s : ℝ) / 4) (u : Fin 2 × Bool) :
    |greenDiff [u] (greenRemainder s) x| ≤ 4 * (1 + latticeRadius x) ^ 2 * B := by
  let r := latticeRadius x
  have hr : 0 ≤ r := latticeRadius_nonneg x
  have hs₀ : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have hr₂ : r < (s : ℝ) / 2 := hx.trans_lt (by linarith)
  have h₂ (y : Lattice) (hy : latticeRadius y ≤ r) (v : Fin 2 × Bool) :
      |greenDiff [v, u] (greenRemainder s) y| ≤ (1 + 2 * r) * B := by
    let f := greenDiff [v, u] (greenRemainder s)
    have hstep (z : Lattice) (hz : latticeRadius z ≤ r) (w : Fin 2 × Bool) :
        |f (z + signedStep w) - f z| ≤ B := h₃ z (hz.trans_lt hr₂) w v u
    have h := abs_sub_at_zero_le f r B hB hstep y hy
    have ha := remainder_second_zero_bound s hs B hB h₃ v u
    change |f y| ≤ _
    calc
      _ ≤ |f y - f 0| + |f 0| := by
        convert abs_sub_le (f y) (f 0) 0 using 2 <;> simp
      _ ≤ _ := (add_le_add h ha).trans_eq (by ring)
  let f := greenDiff [u] (greenRemainder s)
  have hstep (y : Lattice) (hy : latticeRadius y ≤ r) (v : Fin 2 × Bool) :
      |f (y + signedStep v) - f y| ≤ (1 + 2 * r) * B := h₂ y hy v
  have hh := abs_sub_at_zero_le f r ((1 + 2 * r) * B) (by positivity) hstep x le_rfl
  rw [show f 0 = 0 from remainder_first_zero s u, sub_zero] at hh
  refine hh.trans ?_
  calc
    _ = (2 * r * (1 + 2 * r)) * B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [hr]) hB

/-- Uniform quadratic correction to a signed Green difference inside one quarter period. -/
theorem torus_gradient_asymptotic :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : Fin 2 × Bool) (x : Lattice) (s : ℕ) [NeZero s], 3 ≤ s →
        latticeRadius x ≤ (s : ℝ) / 4 →
        let q : ℝ := ∑ i, (signedStep u i : ℝ) * (x i : ℝ)
        let gs := fun y => torusGreen (reduceSite s s y)
        |greenDiff [u] (fun y => gs y - planeGreen y) x -
          (q / (2 * (s : ℝ) ^ 2) + 1 / (4 * (s : ℝ) ^ 2))| ≤
          C * (1 + latticeRadius x) ^ 2 / (s : ℝ) ^ 3 := by
  obtain ⟨B, hB, hb⟩ := GreenDifferenceBounds.proof.2 3 (by decide)
  refine ⟨4 * B, by positivity, ?_⟩
  intro u x s _ hs hx q gs
  have hs₀ : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have h₃ (y : Lattice) (hy : latticeRadius y < (s : ℝ) / 2) (w v u : Fin 2 × Bool) :
      |greenDiff [w, v, u] (greenRemainder s) y| ≤ B / (s : ℝ) ^ 3 := by
    unfold greenRemainder
    rw [greenDiff_sub, quadratic_third_diff, sub_zero]
    have h := ((hb [w, v, u] rfl).2 s hs (reduceSite s s y)).2
    simpa only [centeredSite_reduce_of_radius_lt s y hy] using h
  have h := remainder_gradient_bound s hs (B / (s : ℝ) ^ 3) (by positivity) h₃ x hx u
  unfold greenRemainder at h
  rw [greenDiff_sub, quadratic_diff] at h
  refine h.trans_eq ?_
  ring

end SigmaModel.Bg.GreenBounds
