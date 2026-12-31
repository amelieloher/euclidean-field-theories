module

public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.GradientAsymptotics

/-!
# Pointwise expansion of the Green energy

Squaring the signed gradient estimates gives the local expansion at
L2600–L2604, including the coefficient of the inverse-square term.
-/

public section

namespace SigmaModel.Bg.GreenBounds

private abbrev SignedAxis := Fin 2 × Bool

private noncomputable def energyDot (x : Lattice) (u : SignedAxis) : ℝ :=
  ∑ i, (signedStep u i : ℝ) * (x i : ℝ)

private theorem energyDot_eq (x : Lattice) (u : SignedAxis) :
    energyDot x u = (if u.2 then 1 else -1) * (x u.1 : ℝ) := by
  rcases u with ⟨i, b⟩
  fin_cases i <;> cases b <;> simp [energyDot, signedStep_apply]

private theorem energyDot_abs_le (x : Lattice) (u : SignedAxis) :
    |energyDot x u| ≤ latticeRadius x := by
  rw [energyDot_eq]
  cases h : u.2 <;> simpa [h] using abs_coord_le_latticeRadius x u.1

private theorem energyDot_sum (x : Lattice) : (∑ u : SignedAxis, energyDot x u) = 0 := by
  simp [Fintype.sum_prod_type, energyDot_eq]

private theorem energyDot_sum_sq (x : Lattice) :
    (∑ u : SignedAxis, energyDot x u ^ 2) = 2 * latticeRadius x ^ 2 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, energyDot_eq, ite_true,
    Bool.false_eq_true, ite_false, one_mul, neg_one_mul, neg_sq,
    latticeRadius_sq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem abs_sq_sub_sq_le {a b A B : ℝ} (ha : |a - b| ≤ A) (hb : |a| + |b| ≤ B) :
    |a ^ 2 - b ^ 2| ≤ A * B := by
  rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul]
  exact mul_le_mul ha ((abs_add_le _ _).trans hb) (abs_nonneg _) (by linarith [abs_nonneg (a - b)])

private theorem abs_product_sub_product_le {a b p d P D A E : ℝ}
    (hp : |p - a| ≤ P) (hd : |d| ≤ D) (ha : |a| ≤ A) (he : |d - b| ≤ E) :
    |p * d - a * b| ≤ P * D + A * E := by
  rw [show p * d - a * b = (p - a) * d + a * (d - b) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul hp hd (abs_nonneg _) ((abs_nonneg _).trans hp))
    (mul_le_mul ha he (abs_nonneg _) ((abs_nonneg _).trans ha))

private theorem sum_errors_bound (f : SignedAxis → ℝ) (b : ℝ) (h : ∀ u, |f u| ≤ b) :
    |∑ u, f u| ≤ 4 * b := by
  calc
    _ ≤ ∑ u, |f u| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : SignedAxis, b := Finset.sum_le_sum fun u _ => h u
    _ = _ := by simp [mul_comm]

private theorem energy_square_plane_error (r B c : ℝ) (hr : 0 < r) (hB : 1 ≤ B)
    (p a : SignedAxis → ℝ)
    (hp : ∀ u, |p u| ≤ 2 * B / r) (ha : ∀ u, |a u| ≤ 1 / r)
    (he : ∀ u, |p u - a u| ≤ B / r ^ 2) (hsq : (∑ u, a u ^ 2) = 2 * c ^ 2 / r ^ 2) :
    |(∑ u, p u ^ 2) - 2 * c ^ 2 / r ^ 2| ≤ 12 * B ^ 2 / r ^ 3 := by
  rw [← hsq, ← Finset.sum_sub_distrib]
  have h (u : SignedAxis) : |p u ^ 2 - a u ^ 2| ≤ 3 * B ^ 2 / r ^ 3 := by
    have hb : |p u| + |a u| ≤ 3 * B / r := by
      refine (add_le_add (hp u) (ha u)).trans ?_
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hr.le
    exact (abs_sq_sub_sq_le (he u) hb).trans_eq (by field_simp)
  exact (sum_errors_bound _ _ h).trans_eq (by ring)

private theorem energy_plane_upper (r B : ℝ)
    (p : SignedAxis → ℝ) (hp : ∀ u, |p u| ≤ 2 * B / r) :
    (∑ u, p u ^ 2) ≤ 16 * B ^ 2 / r ^ 2 := by
  calc
    _ ≤ ∑ _ : SignedAxis, (2 * B / r) ^ 2 := by
      apply Finset.sum_le_sum
      intro u _
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hp u) 2
    _ = _ := by simp [div_pow, mul_pow, mul_div_assoc]; ring

private theorem energy_change_bound (r s B : ℝ) (hr : 0 < r) (hs : 0 < s) (hrs : r ≤ s)
    (hB : 0 ≤ B) (p d : SignedAxis → ℝ) (hp : ∀ u, |p u| ≤ 2 * B / r)
    (hd : ∀ u, |d u| ≤ 2 * B * r / s ^ 2) :
    |(∑ u, (p u + d u) ^ 2) - ∑ u, p u ^ 2| ≤ 48 * B ^ 2 / s ^ 2 := by
  have he (u : SignedAxis) : |(p u + d u) ^ 2 - p u ^ 2| ≤ 12 * B ^ 2 / s ^ 2 := by
    have hD : |d u| ≤ 2 * B / s := by
      refine (hd u).trans ?_
      rw [div_le_div_iff₀ (by positivity) hs]
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrs
        (by positivity : 0 ≤ 2 * B)) hs.le
      simpa only [pow_two, mul_assoc] using h
    have hP : |2 * p u * d u| ≤ 8 * B ^ 2 / s ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul (hp u) (hd u) (abs_nonneg _) (by positivity)) (by norm_num)).trans_eq ?_
      field_simp
      ring
    have hS : |d u ^ 2| ≤ 4 * B ^ 2 / s ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hD 2
      simpa only [abs_pow, div_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using h
    rw [show (p u + d u) ^ 2 - p u ^ 2 = 2 * p u * d u + d u ^ 2 by ring]
    exact (abs_add_le _ _).trans ((add_le_add hP hS).trans_eq (by ring))
  rw [← Finset.sum_sub_distrib]
  exact (sum_errors_bound _ _ he).trans_eq (by ring)

private theorem energy_change_error (r s B c : ℝ) (hr : 0 < r) (hs : 0 < s)
    (hB : 1 ≤ B) (p d a b : SignedAxis → ℝ)
    (hp : ∀ u, |p u - a u| ≤ B / r ^ 2) (ha : ∀ u, |a u| ≤ 1 / r)
    (hd : ∀ u, |d u| ≤ 2 * B * r / s ^ 2) (he : ∀ u, |d u - b u| ≤ 4 * B ^ 2 * r ^ 2 / s ^ 3)
    (hmain : (∑ u, 2 * (a u * b u)) = -2 * c / s ^ 2) :
    |(∑ u, (p u + d u) ^ 2) - (∑ u, p u ^ 2) + 2 * c / s ^ 2| ≤
      32 * B ^ 2 * (1 / (s ^ 2 * r) + r / s ^ 3 + r ^ 2 / s ^ 4) := by
  have h (u : SignedAxis) :
      |(p u + d u) ^ 2 - p u ^ 2 - 2 * (a u * b u)| ≤
        4 * B ^ 2 / (s ^ 2 * r) + 8 * B ^ 2 * r / s ^ 3 + 4 * B ^ 2 * r ^ 2 / s ^ 4 := by
    have hcross := abs_product_sub_product_le (hp u) (hd u) (ha u) (he u)
    have hSq : |d u ^ 2| ≤ (2 * B * r / s ^ 2) ^ 2 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hd u) 2
    rw [show (p u + d u) ^ 2 - p u ^ 2 - 2 * (a u * b u) =
      2 * (p u * d u - a u * b u) + d u ^ 2 by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    refine (add_le_add (mul_le_mul_of_nonneg_left hcross (by norm_num)) hSq).trans_eq ?_
    field_simp
    ring
  have hh : (∑ u, (p u + d u) ^ 2) - (∑ u, p u ^ 2) + 2 * c / s ^ 2 =
      ∑ u, ((p u + d u) ^ 2 - p u ^ 2 - 2 * (a u * b u)) := by
    simp only [Finset.sum_sub_distrib, hmain]
    ring
  rw [hh]
  refine (sum_errors_bound _ _ h).trans ?_
  have hf : 0 ≤ B ^ 2 / (s ^ 2 * r) := by positivity
  have hg : 0 ≤ B ^ 2 * r ^ 2 / s ^ 4 := by positivity
  simp only [div_eq_mul_inv] at *
  nlinarith only [hf, hg]

private theorem square_change_error (r s B c P E : ℝ) (hr : 0 < r) (hs : 0 < s)
    (hc : 0 ≤ c) (hc₁ : c ≤ 1)
    (hP : 0 ≤ P) (hPb : P ≤ 16 * B ^ 2 / r ^ 2)
    (hPa : |P - 2 * c ^ 2 / r ^ 2| ≤ 12 * B ^ 2 / r ^ 3)
    (hE : |E| ≤ 48 * B ^ 2 / s ^ 2)
    (hEa : |E + 2 * c / s ^ 2| ≤
        32 * B ^ 2 * (1 / (s ^ 2 * r) + r / s ^ 3 + r ^ 2 / s ^ 4)) :
    |(P + E) ^ 2 - P ^ 2 + 8 * c ^ 3 / (s ^ 2 * r ^ 2)| ≤
      (3328 * B ^ 4 + 48 * B ^ 2) * (1 / (s ^ 2 * r ^ 3) + 1 / (s ^ 3 * r) + 1 / s ^ 4) := by
  let W : ℝ := 1 / (s ^ 2 * r ^ 3) + 1 / (s ^ 3 * r) + 1 / s ^ 4
  have hEq : (P + E) ^ 2 - P ^ 2 + 8 * c ^ 3 / (s ^ 2 * r ^ 2) =
      2 * P * (E + 2 * c / s ^ 2) +
        (-(4 * c / s ^ 2) * (P - 2 * c ^ 2 / r ^ 2) + E ^ 2) := by
    field_simp
    ring
  rw [hEq]
  refine (abs_add_le _ _).trans (add_le_add (le_refl _) (abs_add_le _ _)) |>.trans ?_
  simp only [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg hP, abs_of_nonneg (by positivity : 0 ≤ 4 * c / s ^ 2),
    abs_of_nonneg (sq_nonneg E)]
  have H₁ : 2 * P * |E + 2 * c / s ^ 2| ≤ (1024 * B ^ 4) * W := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hPb (by norm_num : (0 : ℝ) ≤ 2)) hEa
      (abs_nonneg _) (by positivity)
    exact h.trans_eq (by dsimp [W]; field_simp; ring)
  have H₂ : 4 * c / s ^ 2 * |P - 2 * c ^ 2 / r ^ 2| ≤ (48 * B ^ 2) * W := by
    have h := mul_le_mul (show 4 * c / s ^ 2 ≤ 4 / s ^ 2 by gcongr; linarith) hPa
      (abs_nonneg _) (by positivity)
    refine h.trans ?_
    calc
      _ = (48 * B ^ 2) * (1 / (s ^ 2 * r ^ 3)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        have h₁ : 0 ≤ 1 / (s ^ 3 * r) := by positivity
        have h₂ : 0 ≤ 1 / s ^ 4 := by positivity
        dsimp [W]
        linarith only [h₁, h₂]) (by positivity)
  have H₃ : E ^ 2 ≤ (2304 * B ^ 4) * W := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hE 2
    rw [sq_abs] at h
    refine h.trans ?_
    calc
      _ = (2304 * B ^ 4) * (1 / s ^ 4) := by rw [div_pow, ← pow_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        have h₁ : 0 ≤ 1 / (s ^ 2 * r ^ 3) := by positivity
        have h₂ : 0 ≤ 1 / (s ^ 3 * r) := by positivity
        dsimp [W]
        linarith only [h₁, h₂]) (by positivity)
  exact (add_le_add H₁ (add_le_add H₂ H₃)).trans_eq (by dsimp [W]; ring)

private theorem leading_energy_sums (x : Lattice) (r s c : ℝ)
    (hr : 0 < r) (hs : 0 < s) (hR : latticeRadius x = r) :
    let a (u : SignedAxis) := -c * energyDot x u / r ^ 2
    let b (u : SignedAxis) := energyDot x u / (2 * s ^ 2) + 1 / (4 * s ^ 2)
    (∑ u, a u ^ 2) = 2 * c ^ 2 / r ^ 2 ∧
      (∑ u, 2 * (a u * b u)) = -2 * c / s ^ 2 := by
  intro a b
  have hs₂ := energyDot_sum_sq x
  rw [hR] at hs₂
  refine ⟨?_, ?_⟩
  · calc
      _ = ∑ u : SignedAxis, (c ^ 2 / r ^ 4) * energyDot x u ^ 2 := by
        apply Finset.sum_congr rfl
        intro u _
        dsimp [a]
        field_simp
      _ = _ := by
        rw [← Finset.mul_sum, hs₂]
        field_simp
  · calc
      _ = ∑ u : SignedAxis, (-(c / (s ^ 2 * r ^ 2)) * energyDot x u ^ 2 -
          (c / (2 * s ^ 2 * r ^ 2)) * energyDot x u) := by
        apply Finset.sum_congr rfl
        intro u _
        dsimp [a, b]
        field_simp
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, energyDot_sum, hs₂,
          mul_zero, sub_zero]
        field_simp

private theorem gradient_energy_majorants (r s B c : ℝ) (hr : 1 ≤ r) (hs : 0 < s)
    (hrs : r ≤ s / 4) (hB : 1 ≤ B) (hc : 0 ≤ c) (hc₁ : c ≤ 1)
    (q p d : SignedAxis → ℝ) (hq : ∀ u, |q u| ≤ r)
    (hp : ∀ u, |p u + c * q u / r ^ 2| ≤ B / r ^ 2)
    (hd : ∀ u, |d u - (q u / (2 * s ^ 2) + 1 / (4 * s ^ 2))| ≤ B * (1 + r) ^ 2 / s ^ 3) :
    let a (u : SignedAxis) := -c * q u / r ^ 2
    let b (u : SignedAxis) := q u / (2 * s ^ 2) + 1 / (4 * s ^ 2)
    (∀ u, |a u| ≤ 1 / r) ∧ (∀ u, |p u| ≤ 2 * B / r) ∧
    (∀ u, |p u - a u| ≤ B / r ^ 2) ∧ (∀ u, |d u| ≤ 2 * B * r / s ^ 2) ∧
    (∀ u, |d u - b u| ≤ 4 * B ^ 2 * r ^ 2 / s ^ 3) := by
  intro a b
  have hr₀ : 0 < r := by linarith
  have hB₀ : 0 ≤ B := by linarith
  have ha (u : SignedAxis) : |a u| ≤ 1 / r := by
    dsimp [a]
    rw [abs_div, abs_mul, abs_neg, abs_of_nonneg hc, abs_of_nonneg (sq_nonneg r)]
    rw [div_le_div_iff₀ (by positivity) hr₀]
    have h := mul_le_mul_of_nonneg_left (hq u) hc
    have h' := mul_le_mul_of_nonneg_right hc₁ (by positivity : 0 ≤ r ^ 2)
    nlinarith only [mul_le_mul_of_nonneg_right h hr₀.le, h']
  have hPa (u : SignedAxis) : |p u - a u| ≤ B / r ^ 2 := by
    simpa only [a, neg_mul, neg_div, sub_neg_eq_add] using hp u
  have hP (u : SignedAxis) : |p u| ≤ 2 * B / r := by
    have h := abs_sub_le (p u) (a u) 0
    rw [sub_zero, sub_zero] at h
    refine h.trans ((add_le_add (hPa u) (ha u)).trans ?_)
    have hp' : B / r ^ 2 ≤ B / r :=
      div_le_div_of_nonneg_left hB₀ hr₀ (by nlinarith only [mul_nonneg hr₀.le (sub_nonneg.mpr hr)])
    exact (add_le_add hp' (div_le_div_of_nonneg_right hB hr₀.le)).trans_eq (by ring)
  have hb (u : SignedAxis) : |b u| ≤ r / s ^ 2 := by
    unfold b
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * s ^ 2),
      abs_of_nonneg (by positivity : 0 ≤ 1 / (4 * s ^ 2))]
    refine (add_le_add (div_le_div_of_nonneg_right (hq u) (by positivity)) (le_refl _)).trans ?_
    rw [show r / (2 * s ^ 2) + 1 / (4 * s ^ 2) = (r / 2 + 1 / 4) / s ^ 2 by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have he (u : SignedAxis) : |d u - b u| ≤ 4 * B * r ^ 2 / s ^ 3 := by
    refine (hd u).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + r) (show 1 + r ≤ 2 * r by linarith) 2
    rw [mul_pow] at hp
    exact (mul_le_mul_of_nonneg_left hp hB₀).trans_eq (by ring)
  have hD (u : SignedAxis) : |d u| ≤ 2 * B * r / s ^ 2 := by
    have h := abs_sub_le (d u) (b u) 0
    rw [sub_zero, sub_zero] at h
    refine h.trans ((add_le_add (he u) (hb u)).trans ?_)
    have h₁ : 4 * B * r ^ 2 / s ^ 3 ≤ B * r / s ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hh := mul_le_mul_of_nonneg_right (show 4 * r ≤ s by linarith only [hrs])
        (show 0 ≤ B * r * s ^ 2 by positivity)
      nlinarith only [hh]
    have h₂ : r / s ^ 2 ≤ B * r / s ^ 2 :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_left hr₀.le hB) (by positivity)
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  refine ⟨ha, hP, hPa, hD, fun u => (he u).trans ?_⟩
  have h := mul_le_mul_of_nonneg_right hB hB₀
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by simpa [pow_two] using h)
    (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg r)

/-- The pointwise energy-square expansion on the inner annulus, with the paper's coefficient. -/
theorem inner_energy_expansion :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : ℕ) [NeZero s], 3 ≤ s → ∀ x : Site s s,
      let r := latticeRadius (centeredSite x)
      1 ≤ r → r ≤ (s : ℝ) / 4 →
      let P := greenEnergy (reduceSite s s) (torusGreen : Site s s → ℝ) x
      let P₀ := greenEnergy id planeGreen (centeredSite x)
      |P ^ 2 - P₀ ^ 2 + 1 / (Real.pi ^ 3 * (s : ℝ) ^ 2 * r ^ 2)| ≤
        K * (1 / ((s : ℝ) ^ 2 * r ^ 3) + 1 / ((s : ℝ) ^ 3 * r) + 1 / (s : ℝ) ^ 4) := by
  obtain ⟨C, hC, hgrad⟩ := GreenGradientAsymptotics.proof
  let B := 1 + C
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hB₀ : 0 < B := by linarith
  let K := 3328 * B ^ 4 + 48 * B ^ 2
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro s _ hs x r hr hrs P P₀
  let z := centeredSite x
  let c : ℝ := (2 * Real.pi)⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hc₁ : c ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have hr₀ : 0 < r := by linarith
  have hs₀ : 0 < (s : ℝ) := by exact_mod_cast NeZero.pos s
  let gs (y : Lattice) := torusGreen (reduceSite s s y)
  let p (u : SignedAxis) := greenDiff [u] planeGreen z
  let d (u : SignedAxis) := greenDiff [u] (fun y => gs y - planeGreen y) z
  let a (u : SignedAxis) := -c * energyDot z u / r ^ 2
  let b (u : SignedAxis) := energyDot z u / (2 * (s : ℝ) ^ 2) + 1 / (4 * (s : ℝ) ^ 2)
  have hp (u : SignedAxis) : |p u + c * energyDot z u / r ^ 2| ≤ B / r ^ 2 := by
    have h := (hgrad u z hr).1
    change |p u + energyDot z u / (2 * Real.pi * r ^ 2)| ≤ C / r ^ 2 at h
    rw [show energyDot z u / (2 * Real.pi * r ^ 2) = c * energyDot z u / r ^ 2 by
      dsimp [c]
      field_simp [Real.pi_ne_zero]] at h
    exact h.trans (div_le_div_of_nonneg_right (by dsimp [B]; linarith) (by positivity))
  have hd (u : SignedAxis) : |d u - b u| ≤ B * (1 + r) ^ 2 / (s : ℝ) ^ 3 := by
    refine ((hgrad u z hr).2 s hs hrs).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (sq_nonneg _)
  obtain ⟨ha, hp', hPa, hd', hEa⟩ :=
    gradient_energy_majorants r s B c hr hs₀ hrs hB hc hc₁ _ p d (energyDot_abs_le z) hp hd
  obtain ⟨hA, hM⟩ := leading_energy_sums z r s c hr₀ hs₀ rfl
  have hP₀ : P₀ = ∑ u, p u ^ 2 := rfl
  have hP : P = ∑ u, (p u + d u) ^ 2 := by
    unfold P greenEnergy
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    dsimp only [p, d]
    rw [greenDiff_sub, ← add_sub_assoc, add_sub_cancel_left]
    simp only [greenDiff, gs, map_add, reduce_centeredSite, z]
  have hPbase : 0 ≤ P₀ := by rw [hP₀]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₁ := energy_plane_upper r B p hp'
  have h₂ := energy_square_plane_error r B c hr₀ hB p a hp' ha hPa hA
  have hE := energy_change_bound r s B hr₀ hs₀ (by linarith only [hrs, hs₀]) hB₀.le p d hp' hd'
  have hE' := energy_change_error r s B c hr₀ hs₀ hB p d a b hPa ha hd' hEa hM
  rw [← hP₀] at h₁ h₂
  rw [← hP₀, ← hP] at hE hE'
  have h := square_change_error r s B c P₀ (P - P₀) hr₀ hs₀ hc hc₁ hPbase h₁ h₂ hE hE'
  rw [← add_sub_assoc, add_sub_cancel_left] at h
  rw [show 8 * c ^ 3 / ((s : ℝ) ^ 2 * r ^ 2) = 1 / (Real.pi ^ 3 * (s : ℝ) ^ 2 * r ^ 2) by
    dsimp [c]
    field_simp [Real.pi_ne_zero]
    norm_num] at h
  exact h

end SigmaModel.Bg.GreenBounds
