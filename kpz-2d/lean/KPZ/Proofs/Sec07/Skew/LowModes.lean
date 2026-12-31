module

public import KPZ.Proofs.Sec07.Skew.SpectralCoefficient
import KPZ.Proofs.Sec07.Covariance.LowModes
import KPZ.Proofs.Sec07.Covariance.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds

/-! The two rectangles from Section 7.2 and Step 3 of the proof of Lemma 7.4.
The lattice count retains both coordinate bounds needed for pairs of modes. -/

open Set
open scoped ENNReal InnerProductSpace

namespace KPZ.Skew

open Covariance (angularStep_pos cosineTransform_lower)

public theorem skew_lowMode_count {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) :
    ∃ S : Finset (Fin 2 → ℤ),
      l.toReal ^ 2 / (4 * Real.pi) ≤ S.card ∧
      ∀ m ∈ S, 1 ≤ angularFrequency l m 0 ∧ angularFrequency l m 0 ≤ 1 + 2 * Real.pi ∧
        angularFrequency l m 1 ∈ Set.Icc 0 1 := by
  classical
  let L := l.toReal
  let h := 2 * Real.pi / L
  have hh : 0 < h := angularStep_pos hl hlt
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
    exact ⟨hlo, hu, hv⟩

private theorem boxNorm (k : Plane) (h0 : k 0 ∈ Icc 0 (2 + 2 * Real.pi))
    (h1 : k 1 ∈ Icc 0 (2 + 2 * Real.pi)) : ‖k‖ ≤ 12 := by
  apply nonneg_le_nonneg_of_sq_le_sq (by norm_num)
  rw [← sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  have h0' : k 0 ≤ 83/10 := by linarith only [h0.2, Real.pi_lt_d2]
  have h1' : k 1 ≤ 83/10 := by linarith only [h1.2, Real.pi_lt_d2]
  nlinarith only [pow_le_pow_left₀ h0.1 h0' 2, pow_le_pow_left₀ h1.1 h1' 2]

private theorem cosine_floor (η : Mollifier) (ψ : MatrixBump) {d : ℝ} (hd : d ∈ Icc 0 1)
    {k : Plane} (hk : ‖k‖ ≤ 12) :
    Real.cos (3/2) ≤ cosineTransform η (d • k) ∧ Real.cos (3/8) ≤ cosineTransform ψ.val k := by
  have hp := Real.pi_gt_three
  refine ⟨cosineTransform_lower η η.support_subset ?_ (by linarith), ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hd.1]
    have h := mul_le_of_le_one_left (norm_nonneg k) hd.2
    linarith only [h, hk]
  · exact cosineTransform_lower ψ.val ψ.property (by linarith only [hk]) (by linarith)

private theorem inner_eq_coords (p q : Plane) :
    ⟪p,q⟫_ℝ = p 0 * q 0 + p 1 * q 1 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  ring

/-- Each pair of low modes in the prescribed two rectangles supplies a
uniformly positive cyclic weight. -/
public theorem cyclicWeight_low_modes :
    ∃ B : ℝ, 0 < B ∧ ∀ (η : Mollifier) (ψ : MatrixBump) (d : ℝ), d ∈ Icc 0 1 →
      ∀ p q : Plane, p 0 ∈ Icc 1 (1 + 2 * Real.pi) → p 1 ∈ Icc 0 1 →
        q 1 ∈ Icc 1 (1 + 2 * Real.pi) → q 0 ∈ Icc 0 1 →
        B ≤ cyclicWeight η ψ d (-(p+q)) p q := by
  let R := Real.cos (3/2) ^ 4
  let S := Real.cos (3/8) ^ 6
  have hp := Real.pi_gt_three
  have hC : 0 < Real.cos (3/2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hD : 0 < Real.cos (3/8) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hR : 0 < R := by unfold R; positivity
  have hS : 0 < S := by unfold S; positivity
  refine ⟨(2*S / (3*432)) * R^2, by positivity, ?_⟩
  intro η ψ d hd p q hp0 hp1 hq1 hq0
  let k := -(p+q)
  have he (r : Plane) (i : Fin 2) : r i ≤ ‖r‖ :=
    (le_abs_self _).trans (PiLp.norm_apply_le r i)
  have hpl := hp0.1.trans (he p 0)
  have hql := hq1.1.trans (he q 1)
  have hkl : 1 ≤ ‖k‖ := by
    dsimp only [k]
    rw [norm_neg]
    apply le_trans _ (he (p+q) 0)
    change 1 ≤ p 0 + q 0
    linarith only [hp0.1, hq0.1]
  have hpu : ‖p‖ ≤ 12 := boxNorm p ⟨by linarith only [hp0.1], by linarith only [hp0.2]⟩
    ⟨hp1.1, by linarith only [hp1.2, hp]⟩
  have hqu : ‖q‖ ≤ 12 := boxNorm q ⟨hq0.1, by linarith only [hq0.2, hp]⟩
    ⟨by linarith only [hq1.1], by linarith only [hq1.2]⟩
  have hku : ‖k‖ ≤ 12 := by
    dsimp only [k]
    rw [norm_neg]
    apply boxNorm
    · change 0 ≤ p 0 + q 0 ∧ p 0 + q 0 ≤ _
      constructor <;> linarith only [hp0.1, hp0.2, hq0.1, hq0.2]
    · change 0 ≤ p 1 + q 1 ∧ p 1 + q 1 ≤ _
      constructor <;> linarith only [hp1.1, hp1.2, hq1.1, hq1.2]
  obtain ⟨hηq, hψq⟩ := cosine_floor η ψ hd hqu
  obtain ⟨hηk, hψk⟩ := cosine_floor η ψ hd hku
  have hψp := (cosine_floor η ψ hd hpu).2
  have hBump : S ≤ bumpProduct ψ k p q := by
    unfold S bumpProduct
    rw [show Real.cos (3/8) ^ 6 = (Real.cos (3/8) ^ 3) ^ 2 by ring]
    apply pow_le_pow_left₀ (by positivity)
    rw [pow_succ, pow_two]
    exact mul_le_mul (mul_le_mul hψk hψp hD.le (hD.le.trans hψk))
      hψq hD.le (mul_nonneg (hD.le.trans hψk) (hD.le.trans hψp))
  have hpq : 0 ≤ ⟪p,q⟫_ℝ := by
    rw [inner_eq_coords]
    exact add_nonneg (mul_nonneg (zero_le_one.trans hp0.1) hq0.1)
      (mul_nonneg hp1.1 (zero_le_one.trans hq1.1))
  have hkγ : contractedPair η d p q ≤ 0 := by
    unfold contractedPair cutoffFactor
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpq) (sq_nonneg _)) (sq_nonneg _)
  have hqk : 1 ≤ -⟪q,k⟫_ℝ := by
    dsimp only [k]
    rw [inner_neg_right, neg_neg, inner_add_right, real_inner_comm p q, real_inner_self_eq_norm_sq]
    linarith only [hpq, one_le_pow₀ hql (n := 2)]
  have hpγ : R ≤ contractedPair η d q k := by
    unfold contractedPair cutoffFactor R
    calc
      _ = Real.cos (3/2) ^ 2 * Real.cos (3/2) ^ 2 := by ring
      _ ≤ cosineTransform η (d • q) ^ 2 * cosineTransform η (d • k) ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ hC.le hηq 2) (pow_le_pow_left₀ hC.le hηk 2) (sq_nonneg _) (sq_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) hqk
  have hγ : R^2 ≤ (contractedPair η d p q - contractedPair η d q k)^2 := by
    rw [← neg_sub, neg_sq]
    exact pow_le_pow_left₀ hR.le (by linarith only [hpγ, hkγ]) 2
  have hsum : totalFrequencySq k p q ≤ 432 := by
    unfold totalFrequencySq
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hku 2,
      pow_le_pow_left₀ (norm_nonneg _) hpu 2, pow_le_pow_left₀ (norm_nonneg _) hqu 2]
  have hM : 0 < totalFrequencySq k p q := by
    unfold totalFrequencySq
    positivity [zero_lt_one.trans_le hkl]
  have hmass : 1 ≤ ‖k‖ ^ 2 * ‖p‖ ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hkl) (one_le_pow₀ hpl)
  change _ ≤ cyclicWeight η ψ d k p q
  unfold cyclicWeight
  dsimp only
  have hfront : 2 * S / (3 * 432) ≤ 2 * bumpProduct ψ k p q / (3 * totalFrequencySq k p q) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hsum]) |>.trans
      (div_le_div_of_nonneg_right (by linarith only [hBump]) (by positivity))
  refine mul_le_mul hfront ?_ (sq_nonneg _) (by unfold bumpProduct; positivity)
  have hsingle := hγ.trans (le_mul_of_one_le_left (sq_nonneg
    (contractedPair η d p q - contractedPair η d q k)) hmass)
  exact hsingle.trans ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))

end KPZ.Skew
