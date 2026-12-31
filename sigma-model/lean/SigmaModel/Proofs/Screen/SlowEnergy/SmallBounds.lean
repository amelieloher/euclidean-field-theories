module

public import SigmaModel.Proofs.Screen.SlowEnergy.Sources

/-!
# Source norm bounds for ScreenSmallEnergy

The weighted rotation and gradient estimates at L5835–L5843. The weighted sum of
bond multiplicities gives the factor |D| even for nonintegral bond weights.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.ScreenEnergy

open FormCalc Bg

noncomputable section

variable {ι : Type} [Fintype ι] {n : ℕ}

private theorem basisVec_norm (i : Fin n) : ‖(basisVec i : Amb n)‖ = 1 := by
  simp [basisVec]

private theorem tang_basis_norm_le (q : Sph n) (i : Fin n) :
    ‖tang (q : Amb n) (basisVec i)‖ ≤ 2 := by
  have h := norm_inner_le_norm (𝕜 := ℝ) (q : Amb n) (basisVec i)
  rw [basisVec_norm, mul_one] at h
  have hq : ‖(q : Amb n)‖ = 1 := by simp
  calc
    _ ≤ ‖(basisVec i : Amb n)‖ + ‖⟪(q : Amb n), basisVec i⟫_ℝ • (q : Amb n)‖ :=
      norm_sub_le _ _
    _ ≤ 2 := by
      rw [basisVec_norm, norm_smul, hq, mul_one]
      linarith

/-- A nonnegative profile that bounds the sum of the contributing bond weights. -/
def sourceWeight (c : ι → ι → ℝ) (f : ι → ℝ) (x : ι) : ℝ :=
  8 * f x + ∑ y, c x y * f y

theorem sourceWeight_range (c : ι → ι → ℝ) (f : ι → ℝ)
    (hc : ∀ x y, 0 ≤ c x y) (hr : ∀ x, ∑ y, c x y ≤ 4)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (x : ι) : sourceWeight c f x ∈ Set.Icc (0 : ℝ) 12 := by
  have h : ∑ y, c x y * f y ≤ ∑ y, c x y := by
    refine Finset.sum_le_sum fun y _ => ?_
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hf y).2 (hc x y)
  have hn : 0 ≤ ∑ y, c x y * f y :=
    Finset.sum_nonneg fun y _ => mul_nonneg (hc x y) (hf y).1
  exact ⟨by unfold sourceWeight; linarith [(hf x).1],
    by unfold sourceWeight; linarith [(hf x).2, hr x]⟩

theorem sourceWeight_sum (c : ι → ι → ℝ) (f : ι → ℝ) (hs : ∀ x y, c x y = c y x)
    (hr : ∀ x, ∑ y, c x y ≤ 4) (hf : ∀ x, 0 ≤ f x) :
    ∑ x, sourceWeight c f x ≤ 12 * ∑ x, f x := by
  unfold sourceWeight
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h : ∑ x, ∑ y, c x y * f y ≤ ∑ x, 4 * f x := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    simp_rw [← hs x, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hr x) (hf x)
  rw [← Finset.mul_sum] at h
  linarith

theorem sourceWeight_eq_zero (c : ι → ι → ℝ) (f : ι → ℝ) (x : ι)
    (hx : f x = 0) (hy : ∀ y, c x y ≠ 0 → f y = 0) : sourceWeight c f x = 0 := by
  have h (y : ι) : c x y * f y = 0 := by
    by_cases hz : c x y = 0
    · rw [hz, zero_mul]
    · rw [hy y hz, mul_zero]
  simp [sourceWeight, hx, h]

private theorem rotScore_grad_abs {β : ℝ} (hβ : 0 < β) (c : ι → ι → ℝ) (g : ι → Amb n)
    (hs : ∀ x y, c x y = c y x) (hc : ∀ x y, 0 ≤ c x y)
    (hr : ∀ x, ∑ y, c x y ≤ 4) (hg : ∀ x, ‖g x‖ ≤ 4)
    (f : ι → ℝ) (hf : ∀ x, 0 ≤ f x) (A : RotationMatrix n) (hA : A.transpose = -A)
    (B : ℝ) (hB : ‖rotationMap A‖ ≤ B) (q : Config ι n) (x : ι) (i : Fin n) :
    |fderiv ℝ (rotScore (𝕜 := ℝ) β c g f A) (ambient q) (frame q (x, i))| ≤
      β * (2 * B * sourceWeight c f x) := by
  let v := rotationMap A (tang (q x) (basisVec i))
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans hB
  have hv : ‖v‖ ≤ 2 * B := calc
    _ ≤ ‖rotationMap A‖ * ‖tang (q x : Amb n) (basisVec i)‖ :=
      (rotationMap A).le_opNorm _
    _ ≤ B * 2 := mul_le_mul hB (tang_basis_norm_le _ _) (norm_nonneg _) hB₀
    _ = _ := mul_comm _ _
  have hq (y : ι) : |⟪v, (q y : Amb n)⟫_ℝ| ≤ 2 * B := by
    have h := norm_inner_le_norm (𝕜 := ℝ) v (q y : Amb n)
    simp only [Real.norm_eq_abs, show ‖(q y : Amb n)‖ = 1 by simp, mul_one] at h
    exact h.trans hv
  have hb : |⟪v, g x⟫_ℝ| ≤ 2 * B * 4 := by
    rw [← Real.norm_eq_abs]
    exact (norm_inner_le_norm (𝕜 := ℝ) v (g x)).trans
      (mul_le_mul hv (hg x) (norm_nonneg _) (by positivity))
  have hdiff (y : ι) : |f x - f y| ≤ f x + f y := by
    rw [abs_sub_le_iff]
    constructor <;> linarith [hf x, hf y]
  have hterm (y : ι) :
      |c x y * (f x - f y) * ⟪v, (q y : Amb n)⟫_ℝ| ≤
        2 * B * (c x y * (f x + f y)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (hc x y)]
    calc
      _ ≤ c x y * (f x + f y) * (2 * B) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hdiff y) (hc x y))
          (hq y) (abs_nonneg _) (by positivity [hc x y, hf x, hf y])
      _ = _ := mul_comm _ _
  have hsum : ∑ y, c x y * (f x + f y) ≤ 4 * f x + ∑ y, c x y * f y := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_right (hr x) (hf x)) _
  rw [rotScore_deriv_frame β c g hs f A hA, abs_neg, abs_mul, abs_of_nonneg hβ.le]
  apply mul_le_mul_of_nonneg_left _ hβ.le
  change |(∑ y, c x y * (f x - f y) * ⟪v, (q y : Amb n)⟫_ℝ) + f x * ⟪v, g x⟫_ℝ| ≤ _
  calc
    _ ≤ (∑ y, |c x y * (f x - f y) * ⟪v, (q y : Amb n)⟫_ℝ|) + f x * (2 * B * 4) := by
      apply le_trans (abs_add_le _ _)
      rw [abs_mul, abs_of_nonneg (hf x)]
      exact add_le_add (Finset.abs_sum_le_sum_abs _ _) (mul_le_mul_of_nonneg_left hb (hf x))
    _ ≤ (∑ y, 2 * B * (c x y * (f x + f y))) + f x * (2 * B * 4) :=
      add_le_add_left (Finset.sum_le_sum fun y _ => hterm y) _
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 * B by positivity)
      unfold sourceWeight
      linarith

theorem small_rotation_norm {ν : Measure (Config ι n)} [IsFiniteMeasure ν] [DecidableEq ι]
    {β : ℝ} (hβ : 0 < β) (s : ι → ℝ) (hs : ∀ x, 0 < s x)
    (D : Finset ι) (hD : ∀ x ∈ D, s x < 1) (A : RotationMatrix n)
    (hA : A.transpose = -A) (B : ℝ) (hB : ‖rotationMap A‖ ≤ B) :
    ‖cutOne (fun x => s x * (1 + s x)) (screenRotation ν β s D A)‖ ^ 2 ≤
      4 * (n : ℝ) * B ^ 2 * β * D.card * (ν Set.univ).toReal := by
  let f := indicatorProfile D
  let w := fun x => s x / √β
  let R := rotationForm (fun x => f x / w x) A
  rw [screenRotation_eq D hβ s A hA]
  have hR := ((SmoothFormClass.proof ℝ ι n 1 R w).2.2 ν).1
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans hB
  have hbound (q : Config ι n) (I : Idx ι n 1) :
      (s (I 0).1 * (1 + s (I 0).1) * R.val q I) ^ 2 ≤
        4 * B ^ 2 * β * f (I 0).1 := by
    let x := (I 0).1
    have hv : |rotationMap A (q x) (I 0).2| ≤ B := calc
      _ ≤ ‖rotationMap A (q x)‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖rotationMap A‖ * ‖(q x : Amb n)‖ := (rotationMap A).le_opNorm _
      _ ≤ B := by simpa using hB
    change (s x * (1 + s x) * (rotationForm _ A).val q I) ^ 2 ≤ _
    rw [rotationForm_val _ A hA]
    by_cases hx : x ∈ D
    · have h (q : Config ι n) :
          s x * (1 + s x) * rotArr (fun x => f x / w x) (fun _ => A) q I =
            (1 + s x) * √β * rotationMap A (q x) (I 0).2 := by
        change s x * (1 + s x) * (f x / (s x / √β) * rotationMap A (q x) (I 0).2) = _
        rw [show f x = 1 by simp [f, indicatorProfile, hx]]
        rw [one_div, inv_div]
        field_simp [(hs x).ne']
      rw [h q, show f x = 1 by simp [f, indicatorProfile, hx], mul_one]
      have hu : |(1 + s x) * √β * rotationMap A (q x) (I 0).2| ≤ 2 * √β * B := by
        rw [abs_mul, abs_of_nonneg (by positivity [hs x] : 0 ≤ (1 + s x) * √β)]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [hD x hx])
          (Real.sqrt_nonneg _)) hv (abs_nonneg _) (by positivity)
      have hh : |(1 + s x) * √β * rotationMap A (q x) (I 0).2| ^ 2 ≤
          (2 * √β * B) ^ 2 := by gcongr
      simpa only [sq_abs, mul_pow, Real.sq_sqrt hβ.le] using
        hh.trans_eq (by ring : (2 * √β * B) ^ 2 = 4 * B ^ 2 * (√β) ^ 2)
    · simp [rotArr, oneArr, f, indicatorProfile, x, hx]
  have h := cutOne_norm_le hR (fun x => s x * (1 + s x)) (fun x => 4 * B ^ 2 * β * f x) hbound
  have hf : ∑ x, f x = (D.card : ℝ) := by simp [f, indicatorProfile]
  rw [← Finset.mul_sum, hf] at h
  exact h.trans_eq (by ring)

/-- The score derivative is bounded in the cutoff norm by the total mass times
the cardinality of the slow set. -/
theorem small_gradient_norm {ν : Measure (Config ι n)} [IsFiniteMeasure ν] [DecidableEq ι]
    {β : ℝ} (hβ : 0 < β) (s : ι → ℝ) (hs : ∀ x, 0 < s x)
    (c : ι → ι → ℝ) (g : ι → Amb n) (hsym : ∀ x y, c x y = c y x)
    (hc : ∀ x y, 0 ≤ c x y) (hr : ∀ x, ∑ y, c x y ≤ 4) (hg : ∀ x, ‖g x‖ ≤ 4)
    (hadj : ∀ x y, c x y ≠ 0 → |s x - s y| ≤ 1 / 100)
    (A : RotationMatrix n) (hA : A.transpose = -A) (B : ℝ) (hB : ‖rotationMap A‖ ≤ B) :
    let D := Finset.univ.filter fun x => s x < 1
    let f := indicatorProfile D
    let w := fun x => s x / √β
    let S : SmoothFun ι n := ⟨rotScore (𝕜 := ℝ) β c g f A, rotScore_contDiff β c g f A⟩
    ‖cutOne (fun x => s x * (1 + s x)) (cls ν ((scoreForm S).ext w))‖ ^ 2 ≤
      82944 * (n : ℝ) * B ^ 2 * β * D.card * (ν Set.univ).toReal := by
  dsimp only
  let D := Finset.univ.filter fun x => s x < 1
  let f := indicatorProfile D
  let w := fun x => s x / √β
  let S : SmoothFun ι n := ⟨rotScore (𝕜 := ℝ) β c g f A, rotScore_contDiff β c g f A⟩
  let b := sourceWeight c f
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans hB
  have hf (x : ι) : f x ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases hx : x ∈ D <;> simp [f, indicatorProfile, hx]
  have hb (x : ι) := sourceWeight_range c f hc hr hf x
  have hbzero (x : ι) (hx : 2 < s x) : b x = 0 := by
    apply sourceWeight_eq_zero
    · simp [f, D, indicatorProfile, show ¬s x < 1 by linarith]
    · intro y hy
      have h := (abs_sub_le_iff.mp (hadj x y hy)).1
      simp [f, D, indicatorProfile, show ¬s y < 1 by linarith]
  have hZ := ((SmoothFormClass.proof ℝ ι n 0 (scoreForm S) w).2.2 ν).2.1
  have hbound (q : Config ι n) (I : Idx ι n 1) :
      (s (I 0).1 * (1 + s (I 0).1) * (scoreForm S).ext w q I) ^ 2 ≤
        6912 * B ^ 2 * β * b (I 0).1 := by
    let x := (I 0).1
    let F := fderiv ℝ S.toFun (ambient q) (frame q (I 0))
    have hF : |F| ≤ β * (2 * B * b x) :=
      rotScore_grad_abs hβ c g hsym hc hr hg f (fun y => (hf y).1) A hA B hB q x (I 0).2
    rw [scoreForm_ext]
    change (s x * (1 + s x) * (w x * F)) ^ 2 ≤ 6912 * B ^ 2 * β * b x
    have hmul : 0 ≤ s x * (1 + s x) * w x := by dsimp [w]; positivity [hs x]
    have hgrad : |s x * (1 + s x) * (w x * F)| ≤ 24 * √β * B * b x := by
      rw [← mul_assoc, abs_mul, abs_of_nonneg hmul]
      by_cases hx : s x ≤ 2
      · have hw' : s x * (1 + s x) * w x ≤ 12 / √β := by
          change s x * (1 + s x) * (s x / √β) ≤ _
          rw [← mul_div_assoc, div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr hβ)]
          calc
            _ ≤ (2 : ℝ) * (1 + 2) * 2 := by gcongr <;> positivity [hs x]
            _ = 12 := by norm_num
        calc
          _ ≤ (12 / √β) * (β * (2 * B * b x)) :=
            mul_le_mul hw' hF (abs_nonneg _) (by positivity)
          _ = 24 * (β / √β) * B * b x := by ring
          _ = _ := by
            have hh : β / √β = √β := by
              apply (div_eq_iff (Real.sqrt_pos.mpr hβ).ne').2
              rw [← pow_two, Real.sq_sqrt hβ.le]
            rw [hh]
      · rw [hbzero x (lt_of_not_ge hx), mul_zero]
        rw [hbzero x (lt_of_not_ge hx), mul_zero, mul_zero] at hF
        rw [le_antisymm hF (abs_nonneg _), mul_zero]
    have hsq : |s x * (1 + s x) * (w x * F)| ^ 2 ≤ (24 * √β * B * b x) ^ 2 := by
      gcongr
    rw [sq_abs, show (24 * √β * B * b x) ^ 2 =
      576 * B ^ 2 * (√β) ^ 2 * b x ^ 2 by ring, Real.sq_sqrt hβ.le] at hsq
    have hb' : b x ^ 2 ≤ 12 * b x := by
      nlinarith only [mul_nonneg (hb x).1 (sub_nonneg.mpr (hb x).2)]
    exact hsq.trans ((mul_le_mul_of_nonneg_left hb'
      (show 0 ≤ 576 * B ^ 2 * β by positivity)).trans_eq (by ring))
  have he := cutOne_norm_le hZ (fun x => s x * (1 + s x)) (fun x => 6912 * B ^ 2 * β * b x)
    hbound
  have hfcard : ∑ x, f x = (D.card : ℝ) := by simp [f, indicatorProfile]
  have hsum := sourceWeight_sum c f hsym hr (fun x => (hf x).1)
  change ∑ x, b x ≤ _ at hsum
  rw [hfcard] at hsum
  rw [← Finset.mul_sum] at he
  refine he.trans ?_
  calc
    _ ≤ (n : ℝ) * (6912 * B ^ 2 * β * (12 * D.card)) * (ν Set.univ).toReal := by gcongr
    _ = _ := by ring

end

end SigmaModel.ScreenEnergy

