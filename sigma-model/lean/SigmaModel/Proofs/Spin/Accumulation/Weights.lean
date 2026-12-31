module

public import SigmaModel.Proofs.Spin.Means.Scales
public import SigmaModel.Statements.Spin.Scales

/-! Weight estimates for `SpinVarianceAccumulation`, L3747 and L3767–L3779. -/

public section

namespace SigmaModel.SpinAccumulation

open Real SpinPredictionBounds

theorem nu_range {n : ℕ} (hn : 3 ≤ n) :
    1/2 ≤ spinNu n 1 ∧ spinNu n 1 ≤ 1 := by
  rw [(spin_exponents n hn 1 1 zero_lt_one zero_lt_one).1]
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h : 0 ≤ ((n:ℝ)-2)⁻¹ := inv_nonneg.mpr (by linarith)
  have h' : ((n:ℝ)-2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  constructor <;> linarith

/-- For an exponent between zero and one the deviation from one contracts. -/
theorem rpow_deviation {r p : ℝ} (hr : 0 < r) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    |r^p-1| ≤ |r-1| := by
  by_cases h : 1 ≤ r
  · rw [abs_of_nonneg (sub_nonneg.mpr (one_le_rpow h hp)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact sub_le_sub_right ((rpow_le_rpow_of_exponent_le h hp').trans_eq (rpow_one _)) _
  · have hr' : r ≤ 1 := le_of_not_ge h
    rw [abs_of_nonpos (sub_nonpos.mpr (rpow_le_one hr.le hr' hp)),
      abs_of_nonpos (sub_nonpos.mpr hr')]
    exact neg_le_neg (sub_le_sub_right
      ((rpow_one r).symm.le.trans (rpow_le_rpow_of_exponent_ge hr hr' hp')) _)

/-- The relative amplitude errors and the one-step stiffness discrepancy
give the coefficient replacement estimate. -/
theorem weight_arithmetic {B B' b A M ν x y : ℝ}
    (hB : 0 < B) (hB' : 0 < B') (hb : B'/2 ≤ b)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hlarge : 2*A ≤ B') (hclose : |b-B'| ≤ M)
    (hν : 1/2 ≤ ν) (hν' : ν ≤ 1)
    (hx : |x-1| ≤ A/B') (hy : |y-1| ≤ A/B') :
    let t := (B'/B)^ν
    |t*x| ≤ 2*t ∧ |t*x-t| ≤ t*A/B' ∧
    |(t*x)*(t*y)/b-1/B| ≤
      t^2*(6*A+2*M)/B'^2 + |B'-B|/B^2 ∧
    |t^2/b-1/B| ≤ t^2*(2*M)/B'^2 + |B'-B|/B^2 := by
  intro t
  have ht : 0 < t := rpow_pos_of_pos (div_pos hB' hB) _
  have hbpos : 0 < b := lt_of_lt_of_le (half_pos hB') hb
  have hsmall : A/B' ≤ 1/2 := (div_le_iff₀ hB').2 (by linarith)
  have hx' : |x| ≤ 2 := by
    calc
      _ = |(x-1)+1| := by congr 1; ring
      _ ≤ |x-1|+|(1:ℝ)| := abs_add_le _ _
      _ ≤ 2 := by rw [abs_one]; linarith
  have hy' : |y| ≤ 2 := by
    calc
      _ = |(y-1)+1| := by congr 1; ring
      _ ≤ |y-1|+|(1:ℝ)| := abs_add_le _ _
      _ ≤ 2 := by rw [abs_one]; linarith
  have hxy : |x*y-1| ≤ 3*A/B' := by
    rw [show x*y-1 = (x-1)*y+(y-1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul hx hy' (abs_nonneg _) (div_nonneg hA hB'.le)
    exact (add_le_add this hy).trans_eq (by ring)
  have hrec : |1/b-1/B'| ≤ 2*M/B'^2 := by
    rw [show 1/b-1/B' = (B'-b)/(b*B') by field_simp,
      abs_div,abs_sub_comm B' b,abs_of_pos (mul_pos hbpos hB')]
    apply (div_le_iff₀ (mul_pos hbpos hB')).2
    calc
      _ ≤ M := hclose
      _ = (2*M/B')*(B'/2) := by field_simp
      _ ≤ (2*M/B')*b := by gcongr
      _ = 2*M/B'^2*(b*B') := by field_simp
  have hco : |x*y/b-1/B'| ≤ (6*A+2*M)/B'^2 := by
    rw [show x*y/b-1/B' = (x*y-1)/b+(1/b-1/B') by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_of_pos hbpos]
    have hh : |x*y-1|/b ≤ 6*A/B'^2 := by
      calc
        _ ≤ (3*A/B')/(B'/2) := div_le_div₀ (by positivity) hxy (half_pos hB') hb
        _ = _ := by ring
    exact (add_le_add hh hrec).trans_eq (by ring)
  have hbase : |t^2/B'-1/B| ≤ |B'-B|/B^2 := by
    have he : t^2/B' = (B'/B)^(2*ν-1)/B := by
      dsimp [t]
      rw [← rpow_natCast, ← rpow_mul (by positivity)]
      push_cast
      rw [mul_comm ν 2]
      conv_lhs => rw [show 2*ν = (2*ν-1)+1 by ring, rpow_add (div_pos hB' hB), rpow_one]
      field_simp
    rw [he,← sub_div,abs_div,abs_of_pos hB]
    have h := rpow_deviation (div_pos hB' hB) (show 0 ≤ 2*ν-1 by linarith)
      (show 2*ν-1 ≤ 1 by linarith)
    refine (div_le_div_of_nonneg_right h hB.le).trans_eq ?_
    rw [show B'/B-1 = (B'-B)/B by field_simp,abs_div,abs_of_pos hB]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_mul,abs_of_pos ht,mul_comm 2]
    exact mul_le_mul_of_nonneg_left hx' ht.le
  · rw [show t*x-t = t*(x-1) by ring, abs_mul, abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left hx ht.le).trans_eq (by ring)
  · rw [show t*x*(t*y)/b-1/B =
      t^2*(x*y/b-1/B')+(t^2/B'-1/B) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (sq_nonneg t)]
    exact (add_le_add (mul_le_mul_of_nonneg_left hco (sq_nonneg t)) hbase).trans_eq (by ring)
  · rw [show t^2/b-1/B = t^2*(1/b-1/B')+(t^2/B'-1/B) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (sq_nonneg t)]
    exact (add_le_add (mul_le_mul_of_nonneg_left hrec (sq_nonneg t)) hbase).trans_eq (by ring)

/-- Ratio of the two exact amplitudes. -/
theorem amplitude_ratio {n : ℕ} {β B B' : ℝ} (hβ : 0 < β) (hB : 0 < B)
    (hB' : 0 < B') :
    spinAmplitude n 1 β B' / spinAmplitude n 1 β B = (B'/B)^spinNu n 1 := by
  unfold spinAmplitude
  rw [← Real.div_rpow (by positivity) (by positivity)]
  congr 1
  field_simp

end SigmaModel.SpinAccumulation
