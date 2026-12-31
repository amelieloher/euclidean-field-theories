module

public import SigmaModel.Proofs.Mob.UpperProfile.Geometry

/-! The commutator estimates and uniform momentum bounds, L5651–L5656. -/

public section

namespace SigmaModel.MobUpperProfile

open FiniteDifferences FiniteLaplacian

noncomputable section

/-- Difference in one lattice direction. -/
@[expose] def delta (a : Lattice) (f : Lattice → ℂ) (x : Lattice) : ℂ :=
  f (x + a) - f x

/-- Data for the cutoff commutator calculation. The cutoff is allowed to depend on the box,
and the wave is allowed any momentum. -/
structure WaveData where
  r : ℝ
  s : ℝ
  v : ℝ
  K : ℝ
  hr : 1 ≤ r
  hs : 0 < s
  hv : 0 ≤ v
  hK : 1 ≤ K
  χ : Lattice → ℂ
  W : Lattice → ℂ
  phase : Lattice → ℂ
  cutoff : ∀ x, ‖χ x‖ ≤ 1
  diffs : ∀ w : List Lattice, w.length ≤ 3 → (∀ a ∈ w, a ∈ unitShifts) →
    ∀ x, ‖differences χ w x‖ ≤ K / r ^ w.length
  wave : ∀ x a, W (x + a) = W x * phase a
  wave_norm : ∀ x, ‖W x‖ = s⁻¹
  phase_norm : ∀ a, ‖phase a‖ = 1
  phase_bound : ∀ i : Fin 2, ‖phase (unitStep i) - 1‖ ≤ v / r ∧
    ‖phase (-unitStep i) - 1‖ ≤ v / r
  symbol : ∑ i : Fin 2, (2 - phase (unitStep i) - phase (-unitStep i)) =
    ((v / r) ^ 2 : ℝ)

namespace WaveData

variable (d : WaveData)

@[expose] def α : ℝ := (1 + d.v ^ 2)⁻¹

@[expose] def g : Lattice → ℂ := d.χ * d.W

@[expose] def b (x : Lattice) : ℂ :=
  ((d.α * d.r ^ 2 : ℝ) : ℂ) *
    ∑ i : Fin 2, (2 * d.g x - d.g (x + unitStep i) - d.g (x - unitStep i))

@[expose] def c : Lattice → ℂ := d.g - d.b

/-- The dimensionless commutator, with its second difference in the cutoff exposed. -/
@[expose] def E (x : Lattice) : ℂ :=
  ∑ i : Fin 2,
    (delta (unitStep i) (delta (-unitStep i) d.χ) x -
      (d.phase (unitStep i) - 1) * delta (unitStep i) d.χ x -
      (d.phase (-unitStep i) - 1) * delta (-unitStep i) d.χ x)

@[expose] def H (x : Lattice) : ℂ := d.χ x - (d.r ^ 2 : ℂ) * d.E x

theorem r_pos : 0 < d.r := by have := d.hr; linarith
theorem K_nonneg : 0 ≤ d.K := by have := d.hK; linarith
theorem α_pos : 0 < d.α := by unfold α; positivity
theorem α_le_one : d.α ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg d.v])

theorem α_mul_square : d.α * (1 + d.v) ^ 2 ≤ 2 := by
  rw [α, inv_mul_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (d.v - 1)]

theorem α_mul_linear : d.α * (1 + d.v) ≤ 2 := by
  have h := d.α_mul_square
  have hv := d.hv
  have ha := d.α_pos
  nlinarith [mul_nonneg ha.le hv, mul_nonneg (mul_nonneg ha.le hv) hv]

theorem c_identity (x : Lattice) : d.c x = (d.α : ℂ) * d.W x * d.H x := by
  have he (i : Fin 2) :
      2 * d.g x - d.g (x + unitStep i) - d.g (x - unitStep i) =
        d.W x * ((2 - d.phase (unitStep i) - d.phase (-unitStep i)) * d.χ x +
          (delta (unitStep i) (delta (-unitStep i) d.χ) x -
            (d.phase (unitStep i) - 1) * delta (unitStep i) d.χ x -
            (d.phase (-unitStep i) - 1) * delta (-unitStep i) d.χ x)) := by
    simp only [g, Pi.mul_apply, delta, sub_eq_add_neg, d.wave, add_assoc, add_neg_cancel,
      add_zero]
    ring
  have hsum :
      (∑ i : Fin 2, (2 * d.g x - d.g (x + unitStep i) - d.g (x - unitStep i))) =
        d.W x * (((d.v / d.r) ^ 2 : ℝ) * d.χ x + d.E x) := by
    simp_rw [he, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, d.symbol, E]
  have h : d.α * (1 + d.v ^ 2) = 1 := inv_mul_cancel₀ (by positivity)
  have hc : (d.α : ℂ) * (1 + (d.v : ℂ) ^ 2) = 1 := by exact_mod_cast h
  have hr : (d.r : ℂ) ≠ 0 := by exact_mod_cast d.r_pos.ne'
  rw [c, Pi.sub_apply, b, hsum, H]
  simp only [g, Pi.mul_apply]
  push_cast
  field_simp
  linear_combination -d.W x * d.χ x * hc

private theorem unit_mem (i : Fin 2) : unitStep i ∈ unitShifts := by
  intro j
  rw [abs_le]
  exact unitStep_bound i j

private theorem neg_unit_mem (i : Fin 2) : -unitStep i ∈ unitShifts := by
  intro j
  simpa [Pi.neg_apply, abs_neg] using unit_mem i j

theorem first_diff (a : Lattice) (ha : a ∈ unitShifts) (x : Lattice) :
    ‖delta a d.χ x‖ ≤ d.K / d.r := by
  simpa [delta, differences] using d.diffs [a] (by simp) (by simp [ha]) x

theorem second_diff (a b : Lattice) (ha : a ∈ unitShifts) (hb : b ∈ unitShifts)
    (x : Lattice) : ‖delta a (delta b d.χ) x‖ ≤ d.K / d.r ^ 2 := by
  simpa [delta, differences] using d.diffs [a, b] (by simp) (by simp [ha, hb]) x

theorem third_diff (a b c : Lattice) (ha : a ∈ unitShifts) (hb : b ∈ unitShifts)
    (hc : c ∈ unitShifts) (x : Lattice) :
    ‖delta a (delta b (delta c d.χ)) x‖ ≤ d.K / d.r ^ 3 := by
  simpa [delta, differences] using d.diffs [a, b, c] (by simp) (by simp [ha, hb, hc]) x

theorem E_bound (x : Lattice) : ‖d.E x‖ ≤ 4 * d.K * (1 + d.v) / d.r ^ 2 := by
  have h (i : Fin 2) : ‖delta (unitStep i) (delta (-unitStep i) d.χ) x -
      (d.phase (unitStep i) - 1) * delta (unitStep i) d.χ x -
      (d.phase (-unitStep i) - 1) * delta (-unitStep i) d.χ x‖ ≤
      (d.K / d.r ^ 2 + (d.v / d.r * (d.K / d.r))) + (d.v / d.r * (d.K / d.r)) := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sub_le _ _).trans (add_le_add
        (d.second_diff _ _ (unit_mem i) (neg_unit_mem i) _) ?_)
      rw [norm_mul]
      exact mul_le_mul (d.phase_bound i).1 (d.first_diff _ (unit_mem i) _)
        (norm_nonneg _) (div_nonneg d.hv d.r_pos.le)
    · rw [norm_mul]
      exact mul_le_mul (d.phase_bound i).2 (d.first_diff _ (neg_unit_mem i) _)
        (norm_nonneg _) (div_nonneg d.hv d.r_pos.le)
  unfold E
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show (d.K / d.r ^ 2 + (d.v / d.r * (d.K / d.r))) + (d.v / d.r * (d.K / d.r)) =
    (d.K + 2 * d.v * d.K) / d.r ^ 2 by field_simp; ring]
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right (pow_pos d.r_pos _)]
  push_cast
  nlinarith [d.K_nonneg]

theorem E_diff_bound (a : Lattice) (ha : a ∈ unitShifts) (x : Lattice) :
    ‖delta a d.E x‖ ≤ 4 * d.K * (1 + d.v) / d.r ^ 3 := by
  have he : delta a d.E x = ∑ i : Fin 2,
      (delta a (delta (unitStep i) (delta (-unitStep i) d.χ)) x -
        (d.phase (unitStep i) - 1) * delta a (delta (unitStep i) d.χ) x -
        (d.phase (-unitStep i) - 1) * delta a (delta (-unitStep i) d.χ) x) := by
    unfold E
    rw [delta, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [delta]
    ring
  have h (i : Fin 2) :
      ‖delta a (delta (unitStep i) (delta (-unitStep i) d.χ)) x -
        (d.phase (unitStep i) - 1) * delta a (delta (unitStep i) d.χ) x -
        (d.phase (-unitStep i) - 1) * delta a (delta (-unitStep i) d.χ) x‖ ≤
        (d.K / d.r ^ 3 + d.v / d.r * (d.K / d.r ^ 2)) + d.v / d.r * (d.K / d.r ^ 2) := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sub_le _ _).trans (add_le_add
        (d.third_diff _ _ _ ha (unit_mem i) (neg_unit_mem i) _) ?_)
      rw [norm_mul]
      exact mul_le_mul (d.phase_bound i).1 (d.second_diff _ _ ha (unit_mem i) _)
        (norm_nonneg _) (div_nonneg d.hv d.r_pos.le)
    · rw [norm_mul]
      exact mul_le_mul (d.phase_bound i).2 (d.second_diff _ _ ha (neg_unit_mem i) _)
        (norm_nonneg _) (div_nonneg d.hv d.r_pos.le)
  rw [he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show (d.K / d.r ^ 3 + d.v / d.r * (d.K / d.r ^ 2)) + d.v / d.r * (d.K / d.r ^ 2) =
    (d.K + 2 * d.v * d.K) / d.r ^ 3 by field_simp; ring]
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right (pow_pos d.r_pos _)]
  push_cast
  nlinarith [d.K_nonneg]

theorem H_bound (x : Lattice) : ‖d.H x‖ ≤ (1 + 5 * d.K) * (1 + d.v) := by
  rw [H]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg d.r_pos.le]
  have h := add_le_add (d.cutoff x) (mul_le_mul_of_nonneg_left (d.E_bound x) (sq_nonneg d.r))
  refine h.trans ?_
  rw [show d.r ^ 2 * (4 * d.K * (1 + d.v) / d.r ^ 2) =
    4 * d.K * (1 + d.v) by field_simp [d.r_pos.ne']]
  nlinarith [d.K_nonneg, d.hv, mul_nonneg d.K_nonneg d.hv]

theorem H_diff_bound (a : Lattice) (ha : a ∈ unitShifts) (x : Lattice) :
    ‖delta a d.H x‖ ≤ (1 + 5 * d.K) * (1 + d.v) / d.r := by
  have he : delta a d.H x = delta a d.χ x - (d.r ^ 2 : ℂ) * delta a d.E x := by
    simp only [delta, H]
    ring
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg d.r_pos.le]
  have h := add_le_add (d.first_diff a ha x)
    (mul_le_mul_of_nonneg_left (d.E_diff_bound a ha x) (sq_nonneg d.r))
  refine h.trans ?_
  rw [show d.r ^ 2 * (4 * d.K * (1 + d.v) / d.r ^ 3) =
    4 * d.K * (1 + d.v) / d.r by field_simp]
  rw [← add_div, div_le_div_iff_of_pos_right d.r_pos]
  nlinarith [d.K_nonneg, d.hv, mul_nonneg d.K_nonneg d.hv]

theorem c_bound (x : Lattice) : ‖d.c x‖ ≤ 2 * (1 + 5 * d.K) / d.s := by
  rw [c_identity, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg d.α_pos.le,
    d.wave_norm]
  refine (mul_le_mul_of_nonneg_left (d.H_bound x)
    (mul_nonneg d.α_pos.le (inv_nonneg.mpr d.hs.le))).trans ?_
  calc
    _ = ((1 + 5 * d.K) / d.s) * (d.α * (1 + d.v)) := by ring
    _ ≤ ((1 + 5 * d.K) / d.s) * 2 :=
      mul_le_mul_of_nonneg_left d.α_mul_linear (div_nonneg (by linarith [d.hK]) d.hs.le)
    _ = _ := by ring

theorem c_diff_bound (i : Fin 2) (x : Lattice) :
    ‖delta (unitStep i) d.c x‖ ≤ 2 * (1 + 5 * d.K) / (d.s * d.r) := by
  let a := unitStep i
  have he : delta a d.c x = (d.α : ℂ) * d.W x *
      (d.phase a * delta a d.H x + (d.phase a - 1) * d.H x) := by
    simp only [delta, c_identity, d.wave]
    ring
  change ‖delta a d.c x‖ ≤ _
  rw [he, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg d.α_pos.le,
    d.wave_norm]
  have h1 : ‖d.phase a * delta a d.H x‖ ≤ (1 + 5 * d.K) * (1 + d.v) / d.r := by
    rw [norm_mul, d.phase_norm, one_mul]
    exact d.H_diff_bound a (unit_mem i) x
  have h2 : ‖(d.phase a - 1) * d.H x‖ ≤ d.v / d.r * ((1 + 5 * d.K) * (1 + d.v)) := by
    rw [norm_mul]
    exact mul_le_mul (d.phase_bound i).1 (d.H_bound x)
      (norm_nonneg _) (div_nonneg d.hv d.r_pos.le)
  have h := (norm_add_le _ _).trans (add_le_add h1 h2)
  refine (mul_le_mul_of_nonneg_left h
    (mul_nonneg d.α_pos.le (inv_nonneg.mpr d.hs.le))).trans ?_
  calc
    _ = ((1 + 5 * d.K) / (d.s * d.r)) * (d.α * (1 + d.v) ^ 2) := by ring
    _ ≤ ((1 + 5 * d.K) / (d.s * d.r)) * 2 :=
      mul_le_mul_of_nonneg_left d.α_mul_square
        (div_nonneg (by linarith [d.hK]) (mul_nonneg d.hs.le d.r_pos.le))
    _ = _ := by ring

theorem g_bound (x : Lattice) : ‖d.g x‖ ≤ d.s⁻¹ := by
  rw [g, Pi.mul_apply, norm_mul, d.wave_norm]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (d.cutoff x) (inv_nonneg.mpr d.hs.le)

theorem b_bound (x : Lattice) : ‖d.b x‖ ≤ (3 + 10 * d.K) / d.s := by
  have he : d.b x = d.g x - d.c x := by simp [c]
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add (d.g_bound _) (d.c_bound _)).trans_eq (by ring))

theorem g_diff_bound (i : Fin 2) (x : Lattice) :
    ‖delta (unitStep i) d.g x‖ ≤ (1 + d.K) * (1 + d.v) / (d.s * d.r) := by
  let a := unitStep i
  have he : delta a d.g x = d.W x *
      (d.phase a * delta a d.χ x + (d.phase a - 1) * d.χ x) := by
    simp only [delta, g, Pi.mul_apply, d.wave]
    ring
  change ‖delta a d.g x‖ ≤ _
  rw [he, norm_mul, d.wave_norm]
  have h1 : ‖d.phase a * delta a d.χ x‖ ≤ d.K / d.r := by
    rw [norm_mul, d.phase_norm, one_mul]
    exact d.first_diff a (unit_mem i) x
  have h2 : ‖(d.phase a - 1) * d.χ x‖ ≤ d.v / d.r * 1 := by
    rw [norm_mul]
    exact mul_le_mul (d.phase_bound i).1 (d.cutoff x)
      (norm_nonneg _) (div_nonneg d.hv d.r_pos.le)
  have h := (norm_add_le _ _).trans (add_le_add h1 h2)
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr d.hs.le)).trans ?_
  rw [mul_one, ← add_div]
  rw [inv_mul_eq_div, div_div, mul_comm d.r d.s]
  exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg d.K_nonneg d.hv,
    d.K_nonneg, d.hv]) (mul_nonneg d.hs.le d.r_pos.le)

theorem edge_scaled (i : Fin 2) (x : Lattice) :
    d.α ^ 2 * d.r ^ 2 * ‖delta (unitStep i) d.g x‖ ^ 2 ≤
      4 * (1 + d.K) ^ 2 / d.s ^ 2 := by
  have he := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (d.g_diff_bound i x) 2)
    (mul_nonneg (sq_nonneg d.α) (sq_nonneg d.r))
  refine he.trans ?_
  calc
    _ = ((1 + d.K) / d.s) ^ 2 * (d.α * (1 + d.v)) ^ 2 := by
      field_simp [d.r_pos.ne', d.hs.ne']
    _ ≤ ((1 + d.K) / d.s) ^ 2 * 2 ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (mul_nonneg d.α_pos.le (by linarith [d.hv])) d.α_mul_linear 2) (sq_nonneg _)
    _ = _ := by ring

end WaveData

theorem planeCutoff_norm {ζ : ℝ → ℝ} (hζ : IsMobWaveCutoff ζ)
    (s : ℕ) (r : ℝ) (x : Lattice) : ‖(planeCutoff ζ s r x : ℂ)‖ ≤ 1 := by
  have h (t u : ℝ) : 0 ≤ ζ t * ζ u ∧ ζ t * ζ u ≤ 1 := by
    obtain ⟨ht, ht'⟩ := cutoff_range hζ t
    obtain ⟨hu, hu'⟩ := cutoff_range hζ u
    exact ⟨mul_nonneg ht hu, by simpa using mul_le_mul ht' hu' hu zero_le_one⟩
  unfold planeCutoff
  obtain ⟨h0, h0'⟩ := h ((x 0 + 1 : ℝ) / r) ((s - x 0 : ℝ) / r)
  obtain ⟨h1, h1'⟩ := h ((x 1 + 1 : ℝ) / r) ((s - x 1 : ℝ) / r)
  rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg h0 h1)]
  simpa using mul_le_mul h0' h1' h1 zero_le_one

private theorem differences_ofReal (f : Lattice → ℝ) (w : List Lattice) (x : Lattice) :
    differences (fun y => (f y : ℂ)) w x = ((differences f w x : ℝ) : ℂ) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => simp only [differences, ih, Complex.ofReal_sub]

/-- Instantiate the commutator data with the paper's cutoff and its wave. -/
@[expose] def waveData {R : ℕ} [NeZero R] {ζ : ℝ → ℝ} (hζ : IsMobWaveCutoff ζ)
    {K : ℝ} (hK : 1 ≤ K)
    (hd : ∀ s : ℕ, ∀ r : ℝ, 1 ≤ r → ∀ w : List Lattice, w.length ≤ 3 →
      (∀ a ∈ w, a ∈ unitShifts) → ∀ x,
        ‖differences (planeCutoff ζ s r) w x‖ ≤ K * (4 / r) ^ w.length)
    (o : Lattice) (s : ℕ) (hs : 0 < s) {r : ℝ} (hr : 1 ≤ r) (k : Site R R) :
    WaveData where
  r := r
  s := s
  v := r * Real.sqrt (torusSymbol k)
  K := 64 * K
  hr := hr
  hs := by exact_mod_cast hs
  hv := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  hK := by linarith
  χ := fun x => (planeCutoff ζ s r (x - o) : ℂ)
  W := fun x => mobWaveProfile k s ((Periods.square R R).proj x)
  phase := fun a => wavePhase k ((Periods.square R R).proj a)
  cutoff := fun x => planeCutoff_norm hζ s r (x - o)
  diffs := by
    intro w hw hws x
    have hr' : 0 < r := by linarith
    simp_rw [sub_eq_add_neg, differences_ofReal, differences_translate, Complex.norm_real]
    refine (hd s r hr w hw hws (x + -o)).trans ?_
    rw [div_pow, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (pow_nonneg hr'.le _)
    rw [mul_comm 64]
    exact mul_le_mul_of_nonneg_left (by
      calc
        (4 : ℝ) ^ w.length ≤ 4 ^ (3 : ℕ) := pow_le_pow_right₀ (by norm_num) hw
        _ = 64 := by norm_num) (by linarith)
  wave := by
    intro x a
    rw [map_add]
    change (s : ℂ)⁻¹ * wavePhase k (_ + _) = (s : ℂ)⁻¹ * wavePhase k _ * _
    rw [wavePhase_add]
    ring
  wave_norm := by
    intro x
    change ‖(s : ℂ)⁻¹ * wavePhase k _‖ = _
    rw [norm_mul, norm_inv, wavePhase_norm, mul_one, Complex.norm_natCast]
  phase_norm := fun _ => wavePhase_norm _ _
  phase_bound := by
    intro i
    have hp : 0 < r := by linarith
    rw [proj_unitStep, map_neg, proj_unitStep, wavePhase_difference_neg,
      mul_div_cancel_left₀ _ hp.ne']
    exact ⟨wavePhase_difference_bound k i, wavePhase_difference_bound k i⟩
  symbol := by
    have hp : 0 < r := by linarith
    simp only [proj_unitStep, map_neg, wavePhase_laplace, mul_div_cancel_left₀ _ hp.ne']
    congr 1
    exact (Real.sq_sqrt (by unfold torusSymbol; positivity)).symm

theorem waveData_alpha {R : ℕ} [NeZero R] {ζ : ℝ → ℝ} (hζ : IsMobWaveCutoff ζ)
    {K : ℝ} (hK : 1 ≤ K) (hd) (o : Lattice) (s : ℕ) (hs : 0 < s)
    {r : ℝ} (hr : 1 ≤ r) (k : Site R R) :
    (waveData hζ hK hd o s hs hr k).α = (1 + r ^ 2 * torusSymbol k)⁻¹ := by
  rw [WaveData.α]
  change (1 + (r * Real.sqrt (torusSymbol k)) ^ 2)⁻¹ = _
  rw [mul_pow, Real.sq_sqrt (by unfold torusSymbol; positivity)]

end

end SigmaModel.MobUpperProfile
