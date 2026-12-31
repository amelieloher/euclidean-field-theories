module

public import SigmaModel.Proofs.Mob.TrialGradient.Cells

/-! Counting products under fine-cell averaging, L5533–L5539. -/

public section

namespace SigmaModel.MobTrialGradientProof

open CostTuples

noncomputable section

theorem profile_mean_eq {R s : ℕ} (a : Site R R) (c : Site R R → ℂ) :
    mobProfileMean c a s = ((s : ℝ)^2)⁻¹ • ∑ x : MobOffset s, c (mobSite a x) := by
  simp [mobProfileMean, mobAverage, mobSite]

theorem profile_mean_norm_le {R s : ℕ} (a : Site R R) (c : Site R R → ℂ)
    (hs : 0 < s) {M : ℝ} (_hM : 0 ≤ M) (h : ∀ x ∈ square a s, ‖c x‖ ≤ M) :
    ‖mobProfileMean c a s‖ ≤ M := by
  rw [profile_mean_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ ((s : ℝ)^2)⁻¹ * ∑ x : MobOffset s, ‖c (mobSite a x)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ((s : ℝ)^2)⁻¹ * ∑ _ : MobOffset s, M := by
      gcongr with x
      exact h _ (mem_square_coords.mpr ⟨_, x.1.isLt, _, x.2.isLt, rfl⟩)
    _ = M := by
      simp [Fintype.card_prod, ← pow_two, ← mul_assoc,
        inv_mul_cancel₀ (by positivity : (s : ℝ)^2 ≠ 0)]

theorem profile_mean_sub_le {R s : ℕ} (a : Site R R) (c : Site R R → ℂ)
    (hs : 0 < s) {v : ℂ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ x ∈ square a s, ‖c x - v‖ ≤ M) :
    ‖mobProfileMean c a s - v‖ ≤ M := by
  have he : mobProfileMean (fun x => c x - v) a s = mobProfileMean c a s - v := by
    simp only [profile_mean_eq, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, ← pow_two]
    rw [Nat.cast_pow, inv_mul_cancel₀ (by positivity : (s : ℝ)^2 ≠ 0), one_smul]
  rw [← he]
  exact profile_mean_norm_le a _ hs hM h

private theorem norm_sub_triangle {E : Type*} [NormedAddCommGroup E] (x y z : E) :
    ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

private theorem corner_oscillation {R s : ℕ} (a : Site R R) (c : Site R R → ℂ)
    {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x ∈ square a s, ∀ i : Fin 2, x + step R R i ∈ square a s →
      ‖c (x + step R R i) - c x‖ ≤ M) :
    ∀ x ∈ square a s, ‖c x - c a‖ ≤ 2 * (s-1 : ℕ) * M := by
  have hx (i j : ℕ) (hi : i+1 < s) (hj : j < s) :
      ‖c (squareCorner a (i+1) j) - c (squareCorner a i j)‖ ≤ M := by
    have he : squareCorner a i j + step R R 0 = squareCorner a (i+1) j := by
      simp [squareCorner, step, Nat.cast_add, add_assoc]
    rw [← he]
    apply h
    · exact mem_square_coords.mpr ⟨i, by omega, j, hj, rfl⟩
    · rw [he]
      exact mem_square_coords.mpr ⟨_, hi, _, hj, rfl⟩
  have hy (i j : ℕ) (hi : i < s) (hj : j+1 < s) :
      ‖c (squareCorner a i (j+1)) - c (squareCorner a i j)‖ ≤ M := by
    have he : squareCorner a i j + step R R 1 = squareCorner a i (j+1) := by
      simp [squareCorner, step, Nat.cast_add, add_assoc]
    rw [← he]
    apply h
    · exact mem_square_coords.mpr ⟨i, hi, j, by omega, rfl⟩
    · rw [he]
      exact mem_square_coords.mpr ⟨_, hi, _, hj, rfl⟩
  have hhor (i : ℕ) (hi : i < s) :
      ‖c (squareCorner a i 0) - c a‖ ≤ i * M := by
    induction i with
    | zero =>
      have he : squareCorner a 0 0 = a := by
        rw [squareCorner, Nat.cast_zero]
        exact add_zero a
      simp [he]
    | succ i ih =>
      have ht := norm_sub_triangle (c (squareCorner a (i+1) 0)) (c (squareCorner a i 0)) (c a)
      have he := hx i 0 hi (by omega)
      push_cast
      linarith [ih (by omega)]
  have hver (i j : ℕ) (hi : i < s) (hj : j < s) :
      ‖c (squareCorner a i j) - c (squareCorner a i 0)‖ ≤ j * M := by
    induction j with
    | zero => simp
    | succ j ih =>
      have ht := norm_sub_triangle (c (squareCorner a i (j+1))) (c (squareCorner a i j))
        (c (squareCorner a i 0))
      have he := hy i j hi hj
      push_cast
      linarith [ih (by omega)]
  intro x hx
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_square_coords.mp hx
  have ht := norm_sub_triangle (c (squareCorner a i j)) (c (squareCorner a i 0)) (c a)
  have hi' : (i : ℝ) ≤ (s-1 : ℕ) := by exact_mod_cast (show i ≤ s-1 by omega)
  have hj' : (j : ℝ) ≤ (s-1 : ℕ) := by exact_mod_cast (show j ≤ s-1 by omega)
  linarith [hhor i hi, hver i j hi hj, mul_le_mul_of_nonneg_right hi' hM,
    mul_le_mul_of_nonneg_right hj' hM]

theorem mean_oscillation {R s : ℕ} (a : Site R R) (c : Site R R → ℂ)
    (hs : 0 < s) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x ∈ square a s, ∀ i : Fin 2, x + step R R i ∈ square a s →
      ‖c (x + step R R i) - c x‖ ≤ M) :
    ∀ x ∈ square a s, ‖c x - mobProfileMean c a s‖ ≤ 4 * (s-1 : ℕ) * M := by
  have h1 := corner_oscillation a c hM h
  have h2 := profile_mean_sub_le a c hs (by positivity) h1
  intro x hx
  have h3 := norm_sub_triangle (c x) (c a) (mobProfileMean c a s)
  rw [norm_sub_rev] at h2
  linarith [h1 x hx]

theorem cell_sum {R s d : ℕ} (a : Site R R) (hs : 0 < s) (hd : 0 < d)
    (hR : s*d ≤ R) {E : Type*} [AddCommMonoid E] (f : Site R R → E) :
    ∑ x ∈ square a (s*d), f x =
      ∑ o : MobOffset d, ∑ x : MobOffset s, f (mobSite (cellCorner (s := s) a o) x) := by
  rw [← Finset.sum_attach (square a (s*d)) f, ← Finset.univ_eq_attach,
    ← (cellEquiv a hs hd hR).sum_comp, Fintype.sum_prod_type]
  rfl

theorem profile_count_bounds {R s d : ℕ} (a : Site R R) (hs : 0 < s) (hd : 0 < d)
    (hR : s*d ≤ R) (c : Site R R → ℂ) {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hval : ∀ x ∈ square a (s*d), ‖c x‖ ≤ K)
    (hedge : ∀ x ∈ square a (s*d), ∀ i : Fin 2, x + step R R i ∈ square a (s*d) →
      ‖c (x + step R R i) - c x‖ ≤ M) :
    let u := fun o : MobOffset d => (s : ℝ)^2 *
      ‖mobProfileMean c (cellCorner (s := s) a o) s‖^2
    (∀ o, u o ≤ (s : ℝ)^2 * K^2) ∧
    (∑ o, u o) ≤ ((s*d : ℕ) : ℝ)^2 * K^2 ∧
    |(∑ o, u o) - ∑ x ∈ square a (s*d), ‖c x‖^2| ≤
      ((s*d : ℕ) : ℝ)^2 * (8 * K * (s-1 : ℕ) * M) := by
  classical
  dsimp only
  let m (o : MobOffset d) := mobProfileMean c (cellCorner (s := s) a o) s
  have hsub (o : MobOffset d) := (child_squares hR hs a).1 o |>.1
  have hmean (o : MobOffset d) : ‖m o‖ ≤ K :=
    profile_mean_norm_le _ c hs hK (fun x hx => hval x (hsub o hx))
  have hw (o : MobOffset d) : (s : ℝ)^2 * ‖m o‖^2 ≤ (s : ℝ)^2 * K^2 := by
    gcongr
    exact hmean o
  refine ⟨hw, ?_, ?_⟩
  · calc
      _ ≤ ∑ _ : MobOffset d, (s : ℝ)^2 * K^2 := Finset.sum_le_sum fun o _ => hw o
      _ = _ := by simp [Fintype.card_prod]; ring
  · rw [cell_sum a hs hd hR, ← Finset.sum_sub_distrib]
    have hterm (o : MobOffset d) :
        |(s : ℝ)^2 * ‖m o‖^2 -
          ∑ x : MobOffset s, ‖c (mobSite (cellCorner (s := s) a o) x)‖^2| ≤
          (s : ℝ)^2 * (8 * K * (s-1 : ℕ) * M) := by
      have hosc := mean_oscillation (cellCorner (s := s) a o) c hs hM
        (fun x hx i hi => hedge x (hsub o hx) i (hsub o hi))
      rw [show (s : ℝ)^2 * ‖m o‖^2 = ∑ _ : MobOffset s, ‖m o‖^2 by
        simp [Fintype.card_prod, pow_two], ← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ x : MobOffset s, |‖m o‖^2 -
          ‖c (mobSite (cellCorner (s := s) a o) x)‖^2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : MobOffset s, 8 * K * (s-1 : ℕ) * M := by
          apply Finset.sum_le_sum
          intro x _
          let z := mobSite (cellCorner (s := s) a o) x
          have hz : z ∈ square (cellCorner (s := s) a o) s :=
            mem_square_coords.mpr ⟨_, x.1.isLt, _, x.2.isLt, rfl⟩
          have hdiff : |‖m o‖ - ‖c z‖| ≤ 4 * (s-1 : ℕ) * M :=
            (abs_norm_sub_norm_le (m o) (c z)).trans
              (by rw [norm_sub_rev]; exact hosc z hz)
          have hz' := hval z (hsub o hz)
          rw [show ‖m o‖ ^ 2 - ‖c z‖ ^ 2 =
            (‖m o‖ - ‖c z‖) * (‖m o‖ + ‖c z‖) by ring, abs_mul,
            abs_of_nonneg (by positivity : 0 ≤ ‖m o‖ + ‖c z‖)]
          have hh := mul_le_mul hdiff (show ‖m o‖ + ‖c z‖ ≤ 2*K by linarith [hmean o])
            (by positivity) (by positivity)
          nlinarith
        _ = _ := by simp [Fintype.card_prod, pow_two]
    calc
      _ ≤ ∑ o : MobOffset d, |(s : ℝ)^2 * ‖m o‖^2 -
          ∑ x : MobOffset s, ‖c (mobSite (cellCorner (s := s) a o) x)‖^2| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : MobOffset d, (s : ℝ)^2 * (8 * K * (s-1 : ℕ) * M) :=
        Finset.sum_le_sum fun o _ => hterm o
      _ = _ := by simp [Fintype.card_prod]; ring

end

end SigmaModel.MobTrialGradientProof
