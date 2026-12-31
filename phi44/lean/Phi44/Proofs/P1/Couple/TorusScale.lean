module

public import Phi44.Defs.S8b.Waves
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The cutoff length and the distinguished scale on the finite torus,
paper lines 3336–3339. -/

namespace Phi44.Proofs

private theorem scalar_dispersion_comparison {p : ℝ} (hp : |p| ≤ Real.pi) :
    p ^ 2 / 4 ≤ 2 * (1 - Real.cos p) ∧ 2 * (1 - Real.cos p) ≤ p ^ 2 := by
  have hh : |p / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right hp (by norm_num)
  have hc : (1 / 2 : ℝ) ≤ 2 / Real.pi := (le_div_iff₀ Real.pi_pos).2
    (by linarith only [Real.pi_div_two_le_two])
  have hlo : |p / 2| / 2 ≤ |Real.sin (p / 2)| :=
    (show |p / 2| / 2 ≤ (2 / Real.pi) * |p / 2| by
      simpa only [div_eq_mul_inv, mul_comm, one_mul] using
        mul_le_mul_of_nonneg_right hc (abs_nonneg (p / 2))).trans
      (Real.mul_abs_le_abs_sin hh)
  have hhi : |Real.sin (p / 2)| ≤ |p / 2| := Real.abs_sin_le_abs
  have hlo' := pow_le_pow_left₀ (by positivity) hlo 2
  have hhi' := pow_le_pow_left₀ (abs_nonneg _) hhi 2
  rw [div_pow, sq_abs, div_pow, sq_abs] at hlo'
  rw [sq_abs, sq_abs, div_pow] at hhi'
  have he := Real.cos_two_mul' (p / 2)
  rw [show 2 * (p / 2) = p by ring] at he
  constructor <;> nlinarith only [hlo', hhi', he, Real.sin_sq_add_cos_sq (p / 2)]

/-- Comparison of the lattice dispersion and the squared centered momentum
on a finite torus. The upper bound by sixteen also covers the base scale. -/
public theorem coupling_torus_dispersion {N : ℕ} [NeZero N] (j : TorusSite N) :
    momNorm j ^ 2 / 4 ≤ omegaSymbol (torusMomentum j) ∧
      omegaSymbol (torusMomentum j) ≤ momNorm j ^ 2 ∧
      omegaSymbol (torusMomentum j) ≤ 16 := by
  let p (i : Fin 4) := 2 * Real.pi * ((j i).valMinAbs : ℝ) / (N : ℝ)
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have hcos (i : Fin 4) : Real.cos (torusMomentum j i) = Real.cos (p i) := by
    have hv := ZMod.val_eq_ite_valMinAbs (j i)
    split_ifs at hv with hi
    · simp only [Nat.cast_zero, add_zero] at hv
      have hh : ((j i).val : ℝ) = ((j i).valMinAbs : ℝ) := by exact_mod_cast hv
      rw [torusMomentum, hh]
    · have hh : ((j i).val : ℝ) = ((j i).valMinAbs : ℝ) + N := by exact_mod_cast hv
      have he : torusMomentum j i = p i + 2 * Real.pi := by
        unfold torusMomentum p
        rw [hh]
        field_simp [hN.ne']
      rw [he, Real.cos_add_two_pi]
  have hnorm (i : Fin 4) : |p i| ≤ Real.pi := by
    have hi := (j i).valMinAbs_mem_Ioc
    have hlo : -(N : ℝ) < ((j i).valMinAbs : ℝ) * 2 := by exact_mod_cast hi.1
    have hhi : ((j i).valMinAbs : ℝ) * 2 ≤ N := by exact_mod_cast hi.2
    rw [abs_le]
    constructor
    · change -Real.pi ≤ 2 * Real.pi * ((j i).valMinAbs : ℝ) / N
      apply (le_div_iff₀ hN).2
      nlinarith only [mul_le_mul_of_nonneg_left hlo.le Real.pi_pos.le]
    · change 2 * Real.pi * ((j i).valMinAbs : ℝ) / N ≤ Real.pi
      apply (div_le_iff₀ hN).2
      nlinarith only [mul_le_mul_of_nonneg_left hhi Real.pi_pos.le]
  have hs : momNorm j ^ 2 = ∑ i, p i ^ 2 := Real.sq_sqrt (by positivity)
  rw [hs, omegaSymbol]
  simp_rw [hcos]
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => (scalar_dispersion_comparison (hnorm i)).1
  · exact Finset.sum_le_sum fun i _ => (scalar_dispersion_comparison (hnorm i)).2
  · calc
      _ ≤ ∑ _ : Fin 4, (4 : ℝ) := Finset.sum_le_sum fun i _ =>
        by linarith only [Real.neg_one_le_cos (p i)]
      _ = 16 := by norm_num

/-- The inverse square root of the dispersion with the finite-depth cutoff
is comparable to the length of the distinguished scale. If there are later
levels, the dispersion without the cutoff already controls their carry. -/
public theorem coupling_cutoff_length {b M : ℕ} (hb : 3 ≤ b) {r ω : ℝ} (hr : 0 ≤ r)
    (hω : r ^ 2 / 4 ≤ ω) (hω' : ω ≤ r ^ 2) (hωmax : ω ≤ 16) :
    let m := if r = 0 then M else min (momentumLevel b r) M
    let ℓ := (b : ℝ) ^ m
    let ρ := (Real.sqrt (ω + ((b : ℝ) ^ M)⁻¹ ^ 2))⁻¹
    0 < ρ ∧ ℓ ≤ 5 * ρ ∧ ρ ≤ 2 * b * ℓ ∧
      (m < M → 0 < ω ∧ ω⁻¹ ≤ (2 * b * ℓ) ^ 2) ∧
      (∀ i, 0 < i → i ≤ m → (b : ℝ) ^ i * r ≤ 1) := by
  intro m ℓ ρ
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hb₂ : 2 ≤ b := by omega
  have hω₀ : 0 ≤ ω := le_trans (by positivity) hω
  have hℓ : 0 < ℓ := by dsimp only [ℓ]; positivity
  have hℓM : 0 < (b : ℝ) ^ M := pow_pos hb₀ _
  have hmM : m ≤ M := by dsimp only [m]; split <;> omega
  have hlength : ℓ ≤ (b : ℝ) ^ M := pow_le_pow_right₀ hb₁ hmM
  let d := ω + ((b : ℝ) ^ M)⁻¹ ^ 2
  have hd : 0 < d := add_pos_of_nonneg_of_pos hω₀ (by positivity)
  have hρ : 0 < ρ := inv_pos.mpr (Real.sqrt_pos.mpr hd)
  have hsmall (i : ℕ) (hi : 0 < i) (him : i ≤ m) : (b : ℝ) ^ i * r ≤ 1 := by
    by_cases hz : r = 0
    · simp [hz]
    have hr₀ := lt_of_le_of_ne hr (Ne.symm hz)
    have hilevel : i ≤ momentumLevel b r := by
      have hh : m ≤ momentumLevel b r := by simp only [m, hz, ite_false, min_le_left]
      exact him.trans hh
    have hr' : r < (b : ℝ)⁻¹ := by
      by_contra! h
      rw [momentumLevel_eq_zero b h] at hilevel
      omega
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb₁ hilevel) hr).trans
      (momentumLevel_mul_lt_one hb₂ hr₀ hr').le
  have hmass : (((b : ℝ) ^ M)⁻¹) ^ 2 ≤ ℓ⁻¹ ^ 2 :=
    pow_le_pow_left₀ (by positivity) (inv_anti₀ hℓ hlength) 2
  have hωupper : ω ≤ 16 * ℓ⁻¹ ^ 2 := by
    by_cases hm : m = 0
    · simpa only [ℓ, hm, pow_zero, inv_one, one_pow, mul_one] using hωmax
    have h := hsmall m (Nat.pos_of_ne_zero hm) le_rfl
    change ℓ * r ≤ 1 at h
    have hle : r ≤ ℓ⁻¹ := by
      rw [← one_div]
      exact (le_div_iff₀ hℓ).2 (by simpa only [mul_comm] using h)
    exact hω'.trans ((pow_le_pow_left₀ hr hle 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by norm_num)))
  have hlo : ℓ ≤ 5 * ρ := by
    have hdle : d ≤ (5 * ℓ⁻¹) ^ 2 := by
      dsimp only [d]
      nlinarith only [hmass, hωupper, sq_nonneg ℓ⁻¹]
    have hsq := Real.sqrt_le_sqrt hdle
    rw [Real.sqrt_sq (by positivity : 0 ≤ 5 * ℓ⁻¹)] at hsq
    have h := mul_le_mul_of_nonneg_right hsq hℓ.le
    rw [mul_assoc, inv_mul_cancel₀ hℓ.ne', mul_one] at h
    change ℓ ≤ 5 * (Real.sqrt d)⁻¹
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.sqrt_pos.mpr hd)).2 (by simpa only [mul_comm] using h)
  have hlarge (hm : m < M) : 0 < ω ∧ ω⁻¹ ≤ (2 * b * ℓ) ^ 2 := by
    have hz : r ≠ 0 := by
      intro hz
      have he : m = M := by simp only [m, hz, ite_true]
      omega
    have hr₀ := lt_of_le_of_ne hr (Ne.symm hz)
    have he : m = momentumLevel b r := by
      have hh : m = min (momentumLevel b r) M := by simp only [m, hz, ite_false]
      omega
    have h := (momentumLevel_spec hb₂ hr₀).1
    rw [← he] at h
    change (b : ℝ)⁻¹ ≤ ℓ * r at h
    have hk : (2 * (b : ℝ) * ℓ)⁻¹ ≤ r / 2 := by
      rw [← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have hh := mul_le_mul_of_nonneg_left h hb₀.le
      rw [mul_inv_cancel₀ hb₀.ne'] at hh
      nlinarith only [hh]
    have hωpos : 0 < ω := (show 0 < r ^ 2 / 4 by positivity).trans_le hω
    refine ⟨hωpos, ?_⟩
    have hs := pow_le_pow_left₀ (by positivity) hk 2
    rw [inv_pow] at hs
    have hs' : ((2 * (b : ℝ) * ℓ) ^ 2)⁻¹ ≤ ω := hs.trans
      ((show (r / 2) ^ 2 = r ^ 2 / 4 by ring).trans_le hω)
    simpa only [inv_inv] using inv_anti₀ (by positivity) hs'
  have hupper : ρ ≤ 2 * b * ℓ := by
    have hcomp : ((2 * (b : ℝ) * ℓ)⁻¹) ^ 2 ≤ d := by
      by_cases hm : m < M
      · obtain ⟨hpos, hu⟩ := hlarge hm
        rw [inv_pow]
        have hv : ((2 * (b : ℝ) * ℓ) ^ 2)⁻¹ ≤ ω := by
          simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hpos) hu
        exact hv.trans (le_add_of_nonneg_right (by positivity))
      · have he : m = M := by omega
        have hle : ℓ ≤ 2 * (b : ℝ) * ℓ :=
          le_mul_of_one_le_left hℓ.le (by linarith)
        exact (pow_le_pow_left₀ (by positivity) (inv_anti₀ hℓ hle) 2).trans
          (by dsimp only [ℓ, d]; rw [he]; exact le_add_of_nonneg_left hω₀)
    have hsq := Real.sqrt_le_sqrt hcomp
    rw [Real.sqrt_sq (by positivity : 0 ≤ (2 * (b : ℝ) * ℓ)⁻¹)] at hsq
    simpa only [inv_inv] using inv_anti₀ (by positivity) hsq
  exact ⟨hρ, hlo, hupper, hlarge, hsmall⟩

end Phi44.Proofs
