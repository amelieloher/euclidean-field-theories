module

public import SigmaModel.Proofs.Mob.ResponseUpper.Localisation

/-! Quantitative summation of the translated response bounds, L5677–L5682. -/

public section

open MeasureTheory

namespace SigmaModel.MobResponseUpperTools

noncomputable section

variable {n R : ℕ} [NeZero R]

/-- Multiplication by a perturbation of one preserves an absolute error. -/
theorem mul_error {a e C D : ℝ} (_ha : 0 ≤ a) (ha' : a ≤ 1)
    (he : 0 ≤ e) (he' : e ≤ 1) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    (1 + C * e) * (a + D * e) ≤ a + (C + D + C * D) * e := by
  have h₁ := mul_le_mul_of_nonneg_left ha' (mul_nonneg hC he)
  have h₂ := mul_le_mul_of_nonneg_left he' (mul_nonneg (mul_nonneg hC hD) he)
  nlinarith only [h₁, h₂]

private theorem cutoff_ratios {s : ℕ} {S r D K e : ℝ}
    (hs : 0 < (s : ℝ)) (hr : 0 < r) (hD : 0 ≤ D) (_hK : 0 ≤ K)
    (_he : 0 ≤ e) (ht : r / s ≤ K * e) (ht' : 56 * r / s ≤ 1 / 2)
    (hS : (s : ℝ) ^ 2 - 56 * r * s ≤ S) :
    0 < S ∧ (s : ℝ) ^ 2 / S ≤ 1 + 112 * K * e ∧
      1 + 2 * (D * s / r / S) * r ^ 2 ≤ 1 + (4 * D * K) * e := by
  have ht'' : 56 * r ≤ (s : ℝ) / 2 := by
    have h := (div_le_iff₀ hs).mp ht'
    linarith
  have hhalf : (s : ℝ) ^ 2 / 2 ≤ S := by
    nlinarith only [hS, mul_le_mul_of_nonneg_right ht'' hs.le]
  have hS₀ : 0 < S := lt_of_lt_of_le (by positivity) hhalf
  have hh : (s : ℝ) ^ 2 / S ≤ 2 := (div_le_iff₀ hS₀).2 (by linarith)
  have hnorm : (s : ℝ) ^ 2 / S ≤ 1 + 112 * (r / s) := by
    have h₁ : ((s : ℝ) ^ 2 - S) / S ≤ 56 * r * s / S :=
      div_le_div_of_nonneg_right (by linarith) hS₀.le
    have h₂ : 56 * r * s / S = 56 * (r / s) * ((s : ℝ) ^ 2 / S) := by
      field_simp
    rw [h₂, sub_div, div_self hS₀.ne'] at h₁
    have h₃ := mul_le_mul_of_nonneg_left hh (show 0 ≤ 56 * (r / s) by positivity)
    linarith
  refine ⟨hS₀, hnorm.trans ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 112)]
  · have h₁ : 2 * (D * s / r / S) * r ^ 2 =
        2 * D * (r / s) * ((s : ℝ) ^ 2 / S) := by field_simp
    rw [h₁]
    have h₂ := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * D * (r / s) by positivity)
    have h₃ := mul_le_mul_of_nonneg_left ht (show 0 ≤ 4 * D by positivity)
    nlinarith only [h₂, h₃]

private theorem spin_wave_eq (hn : 3 ≤ n) {s : ℕ} (hs : 0 < s)
    (k : Site R R) (q : Config (Site R R) n) :
    spinWave k q =
      ∑ x, (((Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) * s / R : ℝ) : ℂ) *
        mobWaveProfile k s x) * ((q x : Amb n) ⟨0, by omega⟩ : ℂ) := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [spinWave, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [firstCoord, dite_eq_left (by omega), mobWaveProfile]
  push_cast
  field_simp

/-- Summing the local upper profile estimates with the normalised cutoff family. -/
theorem translate_response_bound (hn : 3 ≤ n) {β r B C D K : ℝ}
    (hβ : 0 < β) (hr : 1 ≤ r) (hB : 1 < B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hK : 0 ≤ K) {s : ℕ} (hs : 0 < s) (hsR : s ≤ R)
    (ζ : ℝ → ℝ) (hζ : IsMobWaveCutoff ζ) (k : Site R R)
    (ht : r / (s : ℝ) ≤ K * mobEpsilon B) (ht' : 56 * r / (s : ℝ) ≤ 1 / 2)
    (hedge : ∀ i : Fin 2, ∑ x : Site R R,
      (mobWaveCutoff ζ 0 s r (x + step R R i) - mobWaveCutoff ζ 0 s r x) ^ 2 ≤ D * s / r)
    (hupper : ∀ a : Site R R,
      responseMin (torusLaw β R R n)
        (fun q => ∑ x, ((mobWaveCutoff ζ a s r x : ℂ) * mobWaveProfile k s x) *
          (firstCoord (q x : Amb n) : ℂ)) (β / r ^ 2) / mobilityScale n β B ≤
      (((n : ℝ) - 1) / n) / (1 + r ^ 2 * torusSymbol k) + C * mobEpsilon B) :
    let e := mobEpsilon B
    let C₁ := 4 * D * K + 2 * C + (4 * D * K) * (2 * C)
    let C₂ := 112 * K + C₁ + (112 * K) * C₁
    responseMin (torusLaw β R R n) (spinWave k) (β / r ^ 2) / mobilityScale n β B ≤
      1 / (1 + r ^ 2 * torusSymbol k) + C₂ * e := by
  intro e C₁ C₂
  let θ := mobilityScale n β B
  let a := 1 / (1 + r ^ 2 * torusSymbol k)
  let d := ((n : ℝ) - 1) / n
  let S := ∑ x : Site R R, mobWaveCutoff ζ 0 s r x ^ 2
  let scale := Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) * s / R
  have hr₀ : 0 < r := by linarith
  have hs₀ : 0 < (s : ℝ) := by exact_mod_cast hs
  have he : 0 ≤ e := Real.rpow_nonneg (by linarith) _
  have he' : e ≤ 1 := by
    unfold e mobEpsilon
    exact Real.rpow_le_one_of_one_le_of_nonpos hB.le (by norm_num)
  have ha : 0 ≤ a := by dsimp [a, torusSymbol]; positivity
  have ha' : a ≤ 1 := by
    apply (div_le_one (by dsimp [torusSymbol]; positivity)).mpr
    have : 0 ≤ r ^ 2 * torusSymbol k := by unfold torusSymbol; positivity
    linarith
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < d := div_pos (by linarith) (by linarith)
  have hd' : d⁻¹ ≤ 2 := by
    dsimp [d]
    rw [inv_div]
    apply (div_le_iff₀ (by linarith : 0 < (n : ℝ) - 1)).mpr
    linarith
  have hθ : 0 < θ := Real.rpow_pos_of_pos (div_pos (by linarith) hβ) _
  obtain ⟨hS, hnorm, hloc⟩ := cutoff_ratios hs₀ hr₀ hD hK he ht ht'
    (cutoff_norm_lower (R := R) hζ hs hsR hr)
  let ν := torusLaw β R R n
  let j : Fin n := ⟨0, by omega⟩
  let M := fun y : Site R R => responseMin ν
    (fun q => ∑ x, ((mobWaveCutoff ζ y s r x : ℂ) * mobWaveProfile k s x) *
      ((q x : Amb n) j : ℂ)) (β / r ^ 2)
  have hM (y : Site R R) : M y ≤ θ * (d * a + C * e) := by
    have h := hupper y
    simp only [firstCoord, dite_eq_left (by omega : 0 < n)] at h
    rw [mul_comm θ]
    apply (div_le_iff₀ hθ).mp
    simpa only [M, ν, θ, d, a, e, j, div_eq_mul_inv, one_mul] using h
  have hsum : ∑ y, M y ≤ (R : ℝ) ^ 2 * (θ * (d * a + C * e)) := by
    refine (Finset.sum_le_sum fun y _ => hM y).trans_eq ?_
    simp [Fintype.card_prod, nsmul_eq_mul, pow_two]
  have h := wave_localisation hn hβ hr₀ hS hD s
    (fun y x => mobWaveCutoff ζ y s r x) (translate_sum ζ s r)
    (fun x i => (translate_edge_sum ζ s r x (step R R i)).trans_le (hedge i))
    j (mobWaveProfile k s) scale
  change responseMin ν (fun q => ∑ x, ((scale : ℂ) * mobWaveProfile k s x) *
    ((q x : Amb n) j : ℂ)) (β / r ^ 2) ≤
    scale ^ 2 / S * (1 + 2 * (D * s / r / S) * r ^ 2) * ∑ y, M y at h
  have hfun : (fun q : Config (Site R R) n => ∑ x,
      ((scale : ℂ) * mobWaveProfile k s x) * ((q x : Amb n) j : ℂ)) = spinWave k :=
    funext fun q => (spin_wave_eq hn hs k q).symm
  rw [hfun] at h
  have hscale : scale ^ 2 * (R : ℝ) ^ 2 = d⁻¹ * (s : ℝ) ^ 2 := by
    have hR : (R : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne R
    dsimp [scale, d]
    rw [div_pow, mul_pow, Real.sq_sqrt (div_nonneg (by linarith) (by linarith)), inv_div]
    field_simp
  have hsum' : responseMin ν (spinWave k) (β / r ^ 2) / θ ≤
      ((s : ℝ) ^ 2 / S) * (1 + 2 * (D * s / r / S) * r ^ 2) *
        (a + d⁻¹ * C * e) := by
    apply (div_le_iff₀ hθ).2
    refine h.trans ?_
    calc
      _ ≤ scale ^ 2 / S * (1 + 2 * (D * s / r / S) * r ^ 2) *
          ((R : ℝ) ^ 2 * (θ * (d * a + C * e))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by
        generalize 1 + 2 * (D * s / r / S) * r ^ 2 = A
        rw [show scale ^ 2 / S * A * ((R : ℝ) ^ 2 * (θ * (d * a + C * e))) =
          (scale ^ 2 * (R : ℝ) ^ 2) / S * A * (θ * (d * a + C * e)) by ring,
          hscale]
        field_simp [hd.ne']
  refine hsum'.trans ?_
  calc
    _ ≤ (1 + 112 * K * e) * (1 + 4 * D * K * e) * (a + 2 * C * e) := by
      gcongr
    _ = (1 + 112 * K * e) * ((1 + 4 * D * K * e) * (a + 2 * C * e)) := by ring
    _ ≤ (1 + 112 * K * e) * (a + C₁ * e) :=
      mul_le_mul_of_nonneg_left (mul_error ha ha' he he' (by positivity) (by positivity))
        (by positivity)
    _ ≤ _ := mul_error ha ha' he he' (by positivity) (by dsimp [C₁]; positivity)

end

end SigmaModel.MobResponseUpperTools

