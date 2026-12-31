module

public import KPZ.Proofs.Sec07.Covariance.Planar
import KPZ.Proofs.Sec07.Covariance.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! A uniformly positive contribution from the low modes in Lemma 7.3. -/

noncomputable section

open scoped ENNReal

namespace KPZ.Covariance

public theorem angularStep_pos {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) :
    0 < 2 * Real.pi / l.toReal :=
  div_pos (by positivity) (ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne)

public theorem angularStep_le_eight {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) :
    2 * Real.pi / l.toReal ≤ 8 := by
  have hL : 1 ≤ l.toReal := by simpa using ENNReal.toReal_mono hlt.ne hl
  have hp := Real.pi_lt_four
  rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one hL)]
  linarith

private theorem lowMode_count {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) :
    ∃ S : Finset (Fin 2 → ℤ),
      l.toReal ^ 2 / (4 * Real.pi) ≤ S.card ∧
      ∀ m ∈ S, 1 ≤ angularFrequency l m 0 ∧ ‖angularFrequency l m‖ ≤ 12 := by
  classical
  let L := l.toReal
  let h := 2 * Real.pi / L
  have hh : 0 < h := angularStep_pos hl hlt
  have h8 : h ≤ 8 := angularStep_le_eight hl hlt
  have hL : 1 ≤ L := by simpa using ENNReal.toReal_mono hlt.ne hl
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let n := ⌊L⌋₊
  let p := ⌊1 / h⌋₊ + 1
  let f (z : Fin n × Fin p) : Fin 2 → ℤ :=
    ![⌈1 / h⌉ + (z.1.val : ℤ), (z.2.val : ℤ)]
  have hf : Function.Injective f := by
    intro a b hab
    apply Prod.ext
    · apply Fin.ext
      have h0 := congrFun hab 0
      change ⌈1 / h⌉ + (a.1.val : ℤ) = ⌈1 / h⌉ + (b.1.val : ℤ) at h0
      exact_mod_cast add_left_cancel h0
    · apply Fin.ext
      have h1 := congrFun hab 1
      change (a.2.val : ℤ) = (b.2.val : ℤ) at h1
      exact_mod_cast h1
  refine ⟨Finset.univ.map ⟨f, hf⟩, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Nat.cast_mul]
    have hn₁ : 1 ≤ n := Nat.le_floor (by simpa using hL)
    have hn₂ : L < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hn : L / 2 ≤ (n : ℝ) := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
      linarith
    have hp : L / (2 * Real.pi) ≤ (p : ℝ) := by
      have hp₀ : 1 / h ≤ (p : ℝ) := by
        simpa [p] using (Nat.lt_floor_add_one (1 / h)).le
      simpa only [h, one_div_div] using hp₀
    calc
      _ = (L / 2) * (L / (2 * Real.pi)) := by ring
      _ ≤ _ := mul_le_mul hn hp (by positivity) (by positivity)
  · intro m hm
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hm
    let k := angularFrequency l (f z)
    have h0 : k 0 = h * ((⌈1 / h⌉ : ℝ) + (z.1.val : ℝ)) := by
      change h * (↑(⌈1 / h⌉ + (z.1.val : ℤ)) : ℝ) = _
      push_cast
      rfl
    have h1 : k 1 = h * (z.2.val : ℝ) := by
      change h * (↑((z.2.val : ℤ)) : ℝ) = _
      push_cast
      rfl
    have hlo : 1 ≤ k 0 := by
      rw [h0, mul_comm, ← div_le_iff₀ hh]
      exact (Int.le_ceil _).trans (le_add_of_nonneg_right (by positivity))
    have hu : k 0 ≤ 1 + 2 * Real.pi := by
      have hz : (z.1.val : ℝ) + 1 ≤ L := by
        have hzn : z.1.val + 1 ≤ n := z.1.isLt
        exact (by exact_mod_cast hzn : (z.1.val : ℝ) + 1 ≤ n).trans (Nat.floor_le hL₀.le)
      have hhL : h * L = 2 * Real.pi := div_mul_cancel₀ _ (ne_of_gt hL₀)
      have hab : (⌈1 / h⌉ : ℝ) + z.1.val ≤ 1 / h + L := by
        linarith only [Int.ceil_lt_add_one (1 / h), hz]
      rw [h0]
      calc
        _ ≤ h * (1 / h + L) := mul_le_mul_of_nonneg_left hab hh.le
        _ = _ := by rw [mul_add, hhL, mul_one_div_cancel hh.ne']
    have hv : 0 ≤ k 1 ∧ k 1 ≤ 1 := by
      rw [h1, mul_comm, ← le_div_iff₀ hh]
      exact ⟨by positivity, (by exact_mod_cast (Nat.le_of_lt_succ z.2.isLt) :
        (z.2.val : ℝ) ≤ (⌊1 / h⌋₊ : ℕ)).trans (Nat.floor_le (by positivity))⟩
    refine ⟨hlo, nonneg_le_nonneg_of_sq_le_sq (by norm_num) ?_⟩
    change ‖k‖ * ‖k‖ ≤ _
    rw [← sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h90 : k 0 ≤ 9 := by linarith only [hu, Real.pi_lt_four]
    have hs0 := pow_le_pow_left₀ (zero_le_one.trans hlo) h90 2
    have hs1 := pow_le_pow_left₀ hv.1 hv.2 2
    simp only [Real.norm_eq_abs, sq_abs]
    linarith only [hs0, hs1]

private def bumpFloor : ℝ := Real.cos (12 / 8) ^ 6 * Real.cos (12 / 32) ^ 4

private theorem bumpFloor_pos : 0 < bumpFloor := by
  have hp := Real.pi_gt_three
  have h1 : 0 < Real.cos (12 / 8) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h2 : 0 < Real.cos (12 / 32) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  unfold bumpFloor
  positivity

private theorem lowMode_weight (η : Mollifier) (ψ : MatrixBump) {d : ℝ}
    (hd : 0 ≤ d) (hd₁ : d ≤ 1) {k : Plane} (hk : 1 ≤ k 0) (hk₁₂ : ‖k‖ ≤ 12) :
    bumpFloor ≤ spectralWeight η ψ d k := by
  have hp := Real.pi_gt_three
  have hη : Real.cos (12 / 8) ≤ cosineTransform η (d • k) := by
    refine cosineTransform_lower η η.support_subset ?_ (by linarith)
    rw [norm_smul, Real.norm_of_nonneg hd]
    have := mul_le_of_le_one_left (norm_nonneg k) hd₁
    linarith only [this, hk₁₂]
  have hψ : Real.cos (12 / 32) ≤ cosineTransform ψ.val k :=
    cosineTransform_lower ψ.val ψ.property (by linarith only [hk₁₂]) (by linarith)
  have hcη : 0 ≤ Real.cos (12 / 8) := (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).le
  have hcψ : 0 ≤ Real.cos (12 / 32) := (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).le
  have hkn : 1 ≤ ‖k‖ := hk.trans ((le_abs_self _).trans (PiLp.norm_apply_le k 0))
  have hk2 : 1 ≤ k 0 ^ 2 * ‖k‖ ^ 2 := by
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk) (one_le_pow₀ hkn)
  unfold spectralWeight planarWeight bumpFloor
  calc
    _ ≤ cosineTransform η (d • k) ^ 6 * cosineTransform ψ.val k ^ 4 :=
      mul_le_mul (pow_le_pow_left₀ hcη hη _) (pow_le_pow_left₀ hcψ hψ _) (by positivity) (by positivity)
    _ ≤ _ := by
      calc
        _ ≤ (k 0 ^ 2 * ‖k‖ ^ 2) * (cosineTransform η (d • k) ^ 6 *
            cosineTransform ψ.val k ^ 4) := le_mul_of_one_le_left (by positivity) hk2
        _ = _ := by ring

/-- The same positive lower bound works for the covariance at zero, and for minus its
first derivative on the entire lag interval in the statement. -/
public theorem lowMode_lower :
    ∃ b : ℝ, 0 < b ∧
      ∀ (η : Mollifier) (ψ : MatrixBump) (d : ℝ), 0 ≤ d → d ≤ 1 →
      ∀ (l : ℝ≥0∞), 1 ≤ l → l < ⊤ → ∀ s ∈ Set.Icc (0 : ℝ) 2, ∀ j ≤ 1,
      let a := fun m => spectralWeight η ψ d (angularFrequency l m) *
        heatRate (angularFrequency l m) ^ j * Real.exp (-heatRate (angularFrequency l m) * s)
      Summable a → b ≤ (l.toReal ^ 2)⁻¹ * ∑' m, a m := by
  let B := bumpFloor * (1 / 2) * Real.exp (-144)
  have hB : 0 < B := by unfold B; positivity [bumpFloor_pos]
  refine ⟨B / (4 * Real.pi), by positivity, ?_⟩
  intro η ψ d hd hd₁ l hl hlt s hs j hj a ha
  obtain ⟨S, hS, hSm⟩ := lowMode_count hl hlt
  have hL := ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne
  have hterm (m : Fin 2 → ℤ) (hm : m ∈ S) : B ≤ a m := by
    let k := angularFrequency l m
    obtain ⟨hk, hk₁₂⟩ := hSm m hm
    have hkn : 1 ≤ ‖k‖ := hk.trans ((le_abs_self _).trans (PiLp.norm_apply_le k 0))
    have hq : 1 / 2 ≤ heatRate k := by
      unfold heatRate
      nlinarith only [pow_le_pow_left₀ zero_le_one hkn 2]
    have hq' : heatRate k ≤ 72 := by
      unfold heatRate
      nlinarith only [pow_le_pow_left₀ (norm_nonneg k) hk₁₂ 2]
    have hr : 1 / 2 ≤ heatRate k ^ j := by
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · norm_num
      · simpa only [pow_one] using hq
    have he : Real.exp (-144) ≤ Real.exp (-heatRate k * s) := by
      apply Real.exp_le_exp.mpr
      have hprod := mul_le_mul hq' hs.2 hs.1 (by norm_num : (0 : ℝ) ≤ 72)
      linarith
    exact mul_le_mul (mul_le_mul (lowMode_weight η ψ hd hd₁ hk hk₁₂) hr
      (by norm_num) (spectralWeight_nonneg _ _ _ _)) he (Real.exp_pos _).le
      (mul_nonneg (spectralWeight_nonneg _ _ _ _) (pow_nonneg (heatRate_nonneg _) _))
  have hfin : (S.card : ℝ) * B ≤ ∑' m, a m := by
    calc
      _ = ∑ m ∈ S, B := by simp
      _ ≤ ∑ m ∈ S, a m := Finset.sum_le_sum hterm
      _ ≤ _ := ha.sum_le_tsum S (fun m _ => mul_nonneg
        (mul_nonneg (spectralWeight_nonneg _ _ _ _) (pow_nonneg (heatRate_nonneg _) _))
        (Real.exp_pos _).le)
  calc
    B / (4 * Real.pi) = (l.toReal ^ 2)⁻¹ * (l.toReal ^ 2 / (4 * Real.pi) * B) := by
      field_simp [hL.ne', Real.pi_ne_zero]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hS hB.le).trans hfin) (by positivity)

end KPZ.Covariance
