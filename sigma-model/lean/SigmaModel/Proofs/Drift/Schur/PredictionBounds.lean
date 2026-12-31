module

public import SigmaModel.Proofs.Drift.Schur.AliasGeometry
public import SigmaModel.Proofs.Drift.Schur.SchurSymbols
public import SigmaModel.Proofs.Drift.Schur.WaveAmplitude

/-!
# Bounds for the prediction and its first differences in Fourier space

On a single block, the fine wave factors are bounded. A fine difference
costs its centred alias frequency divided by the side, as in L2334.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftSchur

open FreeStep

private theorem wave_step (p : Fin 2 → ℂ) (i : Fin 2) :
    Bg.latticeWave p (unitStep i) = Complex.exp (Complex.I * p i) := by
  have he : ∑ j, p j * ((unitStep i) j : ℂ) = p i := by
    rw [Finset.sum_eq_single i]
    · simp [unitStep]
    · intro j _ hj
      simp [unitStep, Pi.single_eq_of_ne hj]
    · simp
  rw [Bg.latticeWave, he]

private theorem diffWave_le {L : ℕ} (hL : 0 < (L : ℝ))
    (z : Fin 2 → ℂ) (i : Fin 2) {s : ℝ} (hz : ‖z i‖ ≤ 5) (hs : ‖z i‖ ≤ s / L) :
    (L : ℝ) * ‖Bg.latticeWave z (unitStep i) - 1‖ ≤ s * Real.exp 5 := by
  have he := Complex.norm_exp_sub_sum_le_norm_mul_exp (Complex.I * z i) 1
  rw [norm_mul, Complex.norm_I, one_mul, pow_one, Finset.sum_range_one, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, ← wave_step] at he
  calc
    _ ≤ (L : ℝ) * (‖z i‖ * Real.exp ‖z i‖) := mul_le_mul_of_nonneg_left he hL.le
    _ ≤ (L : ℝ) * ((s / L) * Real.exp 5) := mul_le_mul_of_nonneg_left
      (mul_le_mul hs (Real.exp_le_exp.mpr hz) (Real.exp_pos _).le
        ((norm_nonneg _).trans hs)) hL.le
    _ = _ := by field_simp

theorem predictionAliasBoxBounds (U P β m : ℝ) (hU : 0 < U) (hP : 0 < P)
    (hβ : 0 < β) (hm : 0 < m) :
    ∃ M : ℝ, 0 < M ∧
      ∀ {φ : ℝ → ℝ} {L : ℕ} (_hg : (ordinaryGrid φ L).IsLawful) {κ : Lattice → ℝ}
        {p : Fin 2 → ℂ}, (∀ i, |(p i).re| ≤ 4) → (∀ i, |(p i).im| ≤ 1) →
      let g := ordinaryGrid φ L
      (∑ l : g.block, ‖aliasMinus g p l‖) ≤ U →
      ‖aliasDispersion g κ p 0‖ ≤ P →
      m ≤ ‖aliasDenominator g κ p‖ →
      (∀ l ∈ g.block.erase 0, ∃ z : Fin 2 → ℂ, ∃ n : Lattice,
        Bg.aliasMomentum g.mat p l = z + momentumPeriod n ∧
        (∀ i, |(z i).re| ≤ Real.pi) ∧ (∀ i, |(z i).im| ≤ (L : ℝ)⁻¹) ∧
        1 ≤ (L : ℝ) * ‖fun i => (z i).re‖ ∧
        β * ((L : ℝ) * ‖fun i => (z i).re‖) ^ 2 ≤ ‖aliasDispersion g κ p l‖) →
      ∀ x ∈ g.block, ‖predictionAlias g κ x p‖ ≤ M ∧
        ∀ i, (L : ℝ) * ‖predictionAlias g κ (x + unitStep i) p -
          predictionAlias g κ x p‖ ≤ M := by
  let K₀ := Real.exp 2 * (1 + P / β)
  let K₁ := Real.exp 2 * Real.exp 5 * (5 + 2 * P / β)
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  have hK₁ : 0 < K₁ := by dsimp [K₁]; positivity
  refine ⟨max K₀ K₁ / m * U, by
    have := hK₀.trans_le (le_max_left K₀ K₁)
    positivity, ?_⟩
  intro φ L hg κ p hp him g hA hD hden hoff x hx
  have hL := hg.side_pos
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hA' : (∑ l ∈ g.block, ‖aliasMinus g p l‖) ≤ U := by
    rw [← Finset.sum_coe_sort g.block (fun l => ‖aliasMinus g p l‖)]
    exact hA
  let k := Bg.aliasMomentum g.mat p
  have him' (l : Lattice) (i : Fin 2) : |(k l i).im| ≤ (L : ℝ)⁻¹ := by
    rw [show (k l i).im = (p i).im / L by
      change (Bg.aliasMomentum (ordinaryGrid φ L).mat p l i).im = _
      rw [ordinaryAlias_apply φ (L := L) hL]
      simp [momentumPeriod, Complex.mul_im, ← Complex.ofReal_natCast, Complex.div_ofReal_im],
      abs_div, abs_of_pos hLr, ← one_div]
    exact div_le_div_of_nonneg_right (him i) hLr.le
  have hx' := (ObsGrid.ordinary_mem_block φ hL x).mp hx
  have hsize : latticeSize x ≤ 2 * (L : ℝ) := by
    have h (i : Fin 2) : |(x i : ℝ)| ≤ L := by
      rw [abs_of_nonneg (by exact_mod_cast (hx' i).1)]
      exact le_of_lt (by exact_mod_cast (hx' i).2)
    rw [latticeSize, Fin.sum_univ_two, two_mul]
    exact add_le_add (h 0) (h 1)
  have hwave (l : Lattice) : ‖Bg.latticeWave (k l) x‖ ≤ Real.exp 2 := by
    refine (waveNormBound (him' l) x).trans (Real.exp_le_exp.mpr ?_)
    rw [inv_mul_eq_div, div_le_iff₀ hLr]
    exact hsize
  have hW₀ l (hl : l ∈ g.block.erase 0) :
      ‖aliasDispersion g κ p 0‖ * ‖Bg.latticeWave (k l) x‖ ≤
        K₀ * ‖aliasDispersion g κ p l‖ := by
    obtain ⟨z, n, he, hq, hi, hw, hlower⟩ := hoff l hl
    have hlower' : β ≤ ‖aliasDispersion g κ p l‖ :=
      (le_mul_of_one_le_right hβ.le (by nlinarith [hw])).trans hlower
    calc
      _ ≤ P * Real.exp 2 := mul_le_mul hD (hwave l) (norm_nonneg _) hP.le
      _ = (Real.exp 2 * (P / β)) * β := by field_simp
      _ ≤ _ := mul_le_mul (by dsimp [K₀]; nlinarith [Real.exp_pos 2]) hlower' hβ.le hK₀.le
  constructor
  · have h0 : ‖Bg.latticeWave (k 0) x‖ ≤ K₀ := (hwave 0).trans
      (le_mul_of_one_le_right (Real.exp_pos _).le (by linarith [div_pos hP hβ]))
    have H := aliasTrial_norm_le hm hden (fun l => Bg.latticeWave (k l) x) h0 hW₀
    exact (H.trans (mul_le_mul_of_nonneg_left hA' (div_nonneg hK₀.le hm.le))).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _) hm.le) hU.le)
  · intro i
    let w l := (L : ℂ) * (Bg.latticeWave (k l) x * (Bg.latticeWave (k l) (unitStep i) - 1))
    have hn (l : Lattice) : ‖w l‖ = ‖Bg.latticeWave (k l) x‖ *
        ((L : ℝ) * ‖Bg.latticeWave (k l) (unitStep i) - 1‖) := by
      simp only [w, norm_mul, Complex.norm_natCast]
      ring
    have hk₀ : ‖k 0 i‖ ≤ 5 / L := by
      change ‖Bg.aliasMomentum (ordinaryGrid φ L).mat p 0 i‖ ≤ _
      rw [ordinaryAlias_apply φ (L := L) hL]
      simp only [momentumPeriod, Pi.zero_apply, Int.cast_zero, mul_zero, add_zero]
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right
        ((Complex.norm_le_abs_re_add_abs_im _).trans (by linarith [hp i, him i])) hLr.le
    have hw₀ : ‖w 0‖ ≤ K₁ := by
      have ht := diffWave_le hLr (k 0) i
        (hk₀.trans ((div_le_iff₀ hLr).mpr (by linarith))) hk₀
      rw [hn]
      refine (mul_le_mul (hwave 0) ht (by positivity) (Real.exp_pos _).le).trans ?_
      unfold K₁
      calc
        _ = (Real.exp 2 * Real.exp 5) * 5 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (show 0 ≤ 2 * P / β by positivity)) (by positivity)
    have hW₁ l (hl : l ∈ g.block.erase 0) :
        ‖aliasDispersion g κ p 0‖ * ‖w l‖ ≤ K₁ * ‖aliasDispersion g κ p l‖ := by
      obtain ⟨z, n, he, hq, hi, hw, hlower⟩ := hoff l hl
      let s := (L : ℝ) * ‖fun j => (z j).re‖
      have hinv : (L : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hLr).mpr hL₁
      have hz : ‖z i‖ ≤ 5 := (Complex.norm_le_abs_re_add_abs_im _).trans
        (by linarith [hq i, hi i, Real.pi_lt_d2, hinv])
      have hzi : ‖z i‖ ≤ (2 * s) / L := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add
          (norm_le_pi_norm (fun j => (z j).re) i) (hi i)).trans ?_)
        rw [le_div_iff₀ hLr]
        dsimp [s]
        field_simp
        linarith only [hw]
      have ht := diffWave_le hLr z i hz hzi
      have he' : k l = z + momentumPeriod n := he
      rw [hn, he']
      simp only [wave_periodic_shift]
      have hh := hwave l
      rw [he', wave_periodic_shift] at hh
      calc
        _ ≤ P * (Real.exp 2 * (2 * s * Real.exp 5)) :=
          mul_le_mul hD (mul_le_mul hh ht (by positivity) (Real.exp_pos _).le)
            (by positivity) hP.le
        _ = (Real.exp 2 * Real.exp 5 * (2 * P / β)) * (β * (s * s)) / s := by
          field_simp
        _ ≤ K₁ * ‖aliasDispersion g κ p l‖ := by
          have hs : 0 < s := zero_lt_one.trans_le hw
          have hK : Real.exp 2 * Real.exp 5 * (2 * P / β) ≤ K₁ := by
            dsimp [K₁]
            gcongr
            exact le_add_of_nonneg_left (by norm_num)
          refine (div_le_self (by positivity) hw).trans ?_
          exact mul_le_mul hK (by simpa only [pow_two] using hlower)
            (by positivity) hK₁.le
    have H := aliasTrial_norm_le hm hden w hw₀ hW₁
    have hdiff : ((L : ℂ) * (predictionAlias g κ (x + unitStep i) p - predictionAlias g κ x p)) =
        ∑ l ∈ g.block, schurTrial (g.block.erase 0) 0 (aliasDispersion g κ p)
          (aliasPlus g p) (aliasMinus g p) l * w l := by
      unfold predictionAlias
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [wave_add_site]
      dsimp [w, k]
      ring
    rw [← hdiff, norm_mul, Complex.norm_natCast] at H
    exact (H.trans (mul_le_mul_of_nonneg_left hA' (div_nonneg hK₁.le hm.le))).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _) hm.le) hU.le)

end SigmaModel.DriftSchur

