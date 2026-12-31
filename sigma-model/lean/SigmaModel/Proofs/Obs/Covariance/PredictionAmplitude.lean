module

public import SigmaModel.Proofs.Obs.FreeStep.AliasSum
public import SigmaModel.Proofs.Drift.Schur.WaveAmplitude
public import SigmaModel.Proofs.Obs.Energy.Geometry
public import SigmaModel.Proofs.Bg.Lattice.Poisson.LatticeSummability

/-! Summation by parts and alias summability for Prediction (L849–L861, L6683–L6697). -/

public section

open Filter
open scoped Matrix

namespace SigmaModel.ObsPrediction

open FreeStep DriftSchur

private theorem weight_support {g : StepGrid} (hg : g.IsLawful)
    (x : Lattice) (hx : g.weight x ≠ 0) : x ∈ g.block ∧ latticeSize x ≤ 4 * g.side := by
  have hi : g.index x = 0 := by
    by_contra h
    exact hx (by simp [StepGrid.weight, StepGrid.rawWeight, h])
  exact ⟨(ObsGrid.mem_block_iff_index hg x).mpr hi,
    (latticeSize_le_twice_euclNorm x).trans (by
      have h := ObsEnergy.block_diameter hg hi
      linarith)⟩

private theorem amplitude_bumpWave {g : StepGrid} (hg : g.IsLawful) (p : Fin 2 → ℂ) :
    amplitude g p = bumpWave g.weight p := by
  rw [amplitude, bumpWave, tsum_eq_sum (s := g.block), Bg.blockAmplitude]
  · exact Finset.sum_coe_sort g.block (fun x => (g.weight x : ℂ) * Bg.latticeWave p x)
  · intro x hx
    have hz : g.weight x = 0 := by
      by_contra hn
      exact hx (weight_support hg x hn).1
    simp [hz]

private theorem component_max (q : Fin 2 → ℝ) : ∃ i, |q i| = ‖q‖ := by
  by_cases h : |q 0| ≤ |q 1|
  · use 1
    apply le_antisymm
    · exact norm_le_pi_norm q 1
    · apply (pi_norm_le_iff_of_nonneg (abs_nonneg (q 1))).mpr
      intro j
      fin_cases j
      · exact h
      · exact le_rfl
  · use 0
    apply le_antisymm
    · exact norm_le_pi_norm q 0
    · apply (pi_norm_le_iff_of_nonneg (abs_nonneg (q 0))).mpr
      intro j
      fin_cases j
      · exact le_rfl
      · exact le_of_not_ge h

private theorem amplitude_base {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    {p : Fin 2 → ℂ} (hp : ∀ i, |(p i).im| ≤ (g.side : ℝ)⁻¹) :
    ‖amplitude g p‖ ≤ Real.exp 4 := by
  have hL : 0 < (g.side : ℝ) := by exact_mod_cast hg.lawful.side_pos
  have h (x : g.block) : ‖(g.weight x : ℂ) * Bg.latticeWave p x‖ ≤
      Real.exp 4 * g.weight x := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (weight_nonneg hg x), mul_comm (g.weight x)]
    by_cases hz : g.weight x = 0
    · rw [hz, mul_zero, mul_zero]
    · apply mul_le_mul_of_nonneg_right _ (weight_nonneg hg x)
      refine (waveNormBound hp x).trans (Real.exp_le_exp.mpr ?_)
      rw [inv_mul_eq_div, div_le_iff₀ hL]
      exact (weight_support hg.lawful x hz).2
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => h x).trans_eq
    (by rw [← Finset.mul_sum, ObsEnergy.grid_weight_sum hg, mul_one]))

/-- Sampled bump amplitudes in the reduced fine cube, with any fixed decay power. -/
theorem amplitude_decay (A : ℕ → ℝ) (j : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {g : StepGrid}, g.IsRegular A → ∀ {p : Fin 2 → ℂ},
      (∀ i, |(p i).im| ≤ (g.side : ℝ)⁻¹) → (∀ i, |(p i).re| ≤ Real.pi) →
      ‖amplitude g p‖ ≤ B / (1 + (g.side : ℝ) * ‖fun i => (p i).re‖) ^ j := by
  let K := Real.exp (4 + j) * max 0 (A j) * Real.pi ^ j
  refine ⟨2 ^ j * max (Real.exp 4) K, by
    have := (Real.exp_pos 4).trans_le (le_max_left (Real.exp 4) K)
    positivity, ?_⟩
  intro g hg p hp hq
  let L := (g.side : ℝ)
  let q (i : Fin 2) := (p i).re
  let s := L * ‖q‖
  let Z := amplitude g p
  have hL : 0 < L := by dsimp [L]; exact_mod_cast hg.lawful.side_pos
  have hs : 0 ≤ s := mul_nonneg hL.le (norm_nonneg _)
  have hbase : ‖Z‖ ≤ Real.exp 4 := amplitude_base hg hp
  have hR (x : Lattice) (hx : 4 * L < latticeSize x) : g.weight x = 0 := by
    by_contra hf
    exact hx.not_ge (weight_support hg.lawful x hf).2
  obtain ⟨i, hi⟩ := component_max q
  have hdiff (t : Finset Lattice) :
      (∑ x ∈ t, |latticeDiff (List.replicate j i) g.weight x|) ≤ max 0 (A j) / L ^ j :=
    (by simpa [L] using hg.diff_le (List.replicate j i) t :
      (∑ x ∈ t, |latticeDiff (List.replicate j i) g.weight x|) ≤ A j / L ^ j).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  have h1 := bumpWaveDifferenceBound hR (inv_pos.mpr hL).le hp i j hdiff
  rw [← amplitude_bumpWave hg.lawful p] at h1
  have hL₁ : 1 ≤ L := by
    dsimp [L]
    exact_mod_cast hg.lawful.side_pos
  have ht : L⁻¹ * (4 * L + j) ≤ 4 + j := by
    rw [inv_mul_eq_div, div_le_iff₀ hL]
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sub_nonneg.mpr hL₁)]
  have hl := wave_neg_step_lower (hq i)
  change |q i| / Real.pi ≤ _ at hl
  rw [hi] at hl
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ ‖q‖ / Real.pi) hl j
  have hprod : (‖q‖ / Real.pi) ^ j * ‖Z‖ ≤ Real.exp (4 + j) * (max 0 (A j) / L ^ j) :=
    ((mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans h1).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht) (by positivity))
  have hbig : s ^ j * ‖Z‖ ≤ K := by
    have h := mul_le_mul_of_nonneg_right hprod (by positivity : 0 ≤ (L * Real.pi) ^ j)
    calc
      _ = ((‖q‖ / Real.pi) ^ j * ‖Z‖) * (L * Real.pi) ^ j := by
        dsimp [s]
        rw [div_pow, mul_pow, mul_pow]
        field_simp
      _ ≤ _ := h
      _ = K := by dsimp [K]; rw [mul_pow]; field_simp
  apply (le_div_iff₀ (pow_pos (by linarith : 0 < 1 + s) j)).mpr
  by_cases hsmall : s ≤ 1
  · have hpow' := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + s)
      (show 1 + s ≤ 2 by linarith) j
    calc
      _ ≤ Real.exp 4 * 2 ^ j := mul_le_mul hbase hpow' (by positivity) (Real.exp_pos _).le
      _ ≤ _ := by rw [mul_comm (Real.exp 4)]; gcongr; exact le_max_left _ _
  · have hpow' := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + s)
      (show 1 + s ≤ 2 * s by linarith) j
    calc
      _ ≤ ‖Z‖ * (2 * s) ^ j := mul_le_mul_of_nonneg_left hpow' (norm_nonneg _)
      _ = 2 ^ j * (s ^ j * ‖Z‖) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbig.trans (le_max_right _ _)) (by positivity)

/-- Centered alias indices are distinct, so inverse powers of their reduced frequency
have a uniform sum. -/
theorem alias_profile_sum :
    ∃ U : ℝ, 0 < U ∧ ∀ {g : StepGrid}, g.IsLawful →
      ∀ {D : Finset Lattice}, Bg.IsDigitSet g.matᵀ D →
      ∀ {p : Fin 2 → ℂ}, (∀ i, |(p i).re| ≤ 4) →
      ∀ (q : D → Fin 2 → ℂ) (n : D → Lattice),
        (∀ a : D, Bg.aliasMomentum g.mat p a = q a + periodShift (n a)) →
      (∑ a : D, ((1 + (g.side : ℝ) * ‖fun i => (q a i).re‖) ^ 4)⁻¹) ≤ U := by
  classical
  let f (z : Lattice) := if z = 0 then 1 else (‖z‖ ^ 4)⁻¹
  have hf : Summable f := by
    apply (Bg.PoissonBounds.summable_inverse_norm_pow 4 (by norm_num)).congr_cofinite
    filter_upwards [eventually_cofinite_ne (0 : Lattice)] with z hz
    simp [f, hz]
  have hf₀ (z : Lattice) : 0 ≤ f z := by
    dsimp [f]
    split <;> positivity
  have hfs : 0 ≤ ∑' z, f z := tsum_nonneg hf₀
  refine ⟨1 + ∑' z, f z, by linarith, ?_⟩
  intro g hg D hD p hp q n he
  let u (a : D) := a.val - g.matᵀ *ᵥ n a
  have hu : Function.Injective u := by
    intro a b hab
    have h : g.matᵀ *ᵥ n b + a.val = g.matᵀ *ᵥ n a + b.val := by
      calc
        _ = u a + g.matᵀ *ᵥ n a + g.matᵀ *ᵥ n b := by dsimp [u]; abel
        _ = u b + g.matᵀ *ᵥ n a + g.matᵀ *ᵥ n b := by rw [hab]
        _ = _ := by dsimp [u]; abel
    have h' := hD.injective (a₁ := (a,n b)) (a₂ := (b,n a)) h
    exact congrArg Prod.fst h'
  let w (a : D) := (g.side : ℝ) * ‖fun i => (q a i).re‖
  have hw (a : D) : 0 ≤ w a := by dsimp [w]; positivity
  have hcoord (a : D) (i : Fin 2) : |(u a i : ℝ)| ≤ 1 + w a := by
    have hred (j : Fin 2) :
        (Bg.aliasMomentum g.mat p a j).re = (q a j).re + (n a j : ℝ) * (2 * Real.pi) := by
      have h := congrArg Complex.re (congrFun (he a) j)
      simpa [periodShift, mul_comm (2 * Real.pi)] using h
    have hr := real_relation_after_shift hg p a.val (n a) (fun j => (q a j).re) hred i
    have hm := mat_transpose_abs_bound hg (fun j => (q a j).re) i
    have ht := abs_sub (∑ j, (g.mat j i : ℝ) * (q a j).re) (p i).re
    rw [hr, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at ht
    rw [← hr] at ht
    have hm' : |∑ j, (g.mat j i : ℝ) * (q a j).re| ≤ 2 * w a := by
      simpa only [w, mul_assoc] using hm
    have H := mul_le_mul_of_nonneg_right
      (show 2 ≤ 2 * Real.pi by linarith [Real.pi_gt_three]) (hw a)
    apply le_of_mul_le_mul_left _ Real.two_pi_pos
    change 2 * Real.pi * |(u a i : ℝ)| ≤ 2 * Real.pi * (1 + w a)
    change |(u a i : ℝ)| * (2 * Real.pi) ≤ _ at ht
    nlinarith only [ht, hm', hp i, Real.pi_gt_three, H]
  have hnorm (a : D) : ‖u a‖ ≤ 1 + w a := by
    apply (pi_norm_le_iff_of_nonneg (by linarith [hw a])).mpr
    intro i
    simpa only [Int.norm_eq_abs] using hcoord a i
  have hpoint (a : D) : ((1 + w a) ^ 4)⁻¹ ≤ f (u a) := by
    by_cases h : u a = 0
    · rw [show f (u a) = 1 by simp [f,h]]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [hw a] : 1 ≤ 1 + w a))
    · simpa only [f, h, ite_false] using
        inv_anti₀ (pow_pos (norm_pos_iff.mpr h) 4)
          (pow_le_pow_left₀ (norm_nonneg _) (hnorm a) 4)
  refine (Finset.sum_le_sum fun a _ => hpoint a).trans ?_
  have hs : (∑ a : D, f (u a)) = ∑ z ∈ Finset.univ.image u, f z :=
    (Finset.sum_image (s := Finset.univ) (f := f) (fun a _ b _ h => hu h)).symm
  rw [hs]
  exact (hf.sum_le_tsum _ (fun z _ => hf₀ z)).trans (by linarith)

/-- The scaled forward difference of a wave is controlled by its reduced frequency. -/
theorem scaled_wave_diff {L : ℝ} (hL : 1 ≤ L) {p : Fin 2 → ℂ}
    (hp : ∀ i, |(p i).re| ≤ Real.pi) (hi : ∀ i, |(p i).im| ≤ L⁻¹) (i : Fin 2) :
    L * ‖Bg.latticeWave p (unitStep i) - 1‖ ≤
      Real.exp 5 * (1 + L * ‖fun j => (p j).re‖) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have he : Bg.latticeWave p (unitStep i) = Complex.exp (Complex.I * p i) := by
    have h : ∑ j, p j * ((unitStep i) j : ℂ) = p i := by
      rw [Finset.sum_eq_single i]
      · simp [unitStep]
      · intro j _ hj
        simp [unitStep, Pi.single_eq_of_ne hj]
      · simp
    rw [Bg.latticeWave, h]
  have hz : ‖p i‖ ≤ 5 :=
    (Complex.norm_le_abs_re_add_abs_im _).trans
      (by linarith [hp i, hi i, Real.pi_lt_d2, (inv_le_one₀ hLp).mpr hL])
  have hzi : L * ‖p i‖ ≤ 1 + L * ‖fun j => (p j).re‖ := by
    have h := (Complex.norm_le_abs_re_add_abs_im (p i)).trans
      (add_le_add (norm_le_pi_norm (fun j => (p j).re) i) (hi i))
    have ht := mul_le_mul_of_nonneg_left h hLp.le
    rw [mul_add, mul_inv_cancel₀ hLp.ne'] at ht
    linarith
  have ht := Complex.norm_exp_sub_sum_le_norm_mul_exp (Complex.I * p i) 1
  rw [norm_mul, Complex.norm_I, one_mul, pow_one, Finset.sum_range_one, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, ← he] at ht
  calc
    _ ≤ L * (‖p i‖ * Real.exp ‖p i‖) := mul_le_mul_of_nonneg_left ht hLp.le
    _ = (L * ‖p i‖) * Real.exp ‖p i‖ := by ring
    _ ≤ _ := by
      rw [mul_comm (Real.exp 5)]
      exact mul_le_mul hzi (Real.exp_le_exp.mpr hz) (Real.exp_pos _).le
        (by positivity)

end SigmaModel.ObsPrediction
