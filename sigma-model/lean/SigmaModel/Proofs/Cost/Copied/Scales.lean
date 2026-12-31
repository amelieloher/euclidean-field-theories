module

public import SigmaModel.Proofs.Cost.Budget.CopiedScaleSum
public import SigmaModel.Proofs.Spin.Prediction.Scales
public import SigmaModel.Statements.Cost.Copied

/-! Collar and numerical scale estimates for CostCopiedBound, L4938 and L4942–L4951. -/

public section

open Filter
namespace SigmaModel.CostCopied

/-- The logarithmic ranges of all earlier levels are a small fraction of the
half-width collar at the last level. -/
theorem collar_scales {L : ℕ} (hL : 2 ≤ L) {C K : ℝ} (hC : 0 ≤ C) (hK : 0 < K) :
    ∃ B₀ : ℝ, 1 < B₀ ∧ ∀ (B : ℕ → ℝ) (m l : ℕ), l ≤ m → B₀ ≤ B m →
      B m ≤ B l → B l - B m ≤ C * (m - l : ℕ) →
      K * (L : ℝ) ^ l * (1 + Real.log (B l)) ^ 30 ≤ (L : ℝ) ^ m * B m / 8 := by
  let f (a : ℕ) := (1 / (L : ℝ)) ^ a * (1 + C * ((a : ℝ) + 1)) ^ (1 : ℝ)
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hf : Summable f := CostBudget.summable_geometric_affine_rpow
    (by positivity) (by rw [div_lt_iff₀ (by positivity)]; linarith) hC (by norm_num)
  let M := max 1 (∑' a, f a)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  let ε := (8 * K * M * (2 : ℝ) ^ 30)⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hlog := Tools.eventually_log_rpow_le 30 (a := 1) (ε := ε) (by norm_num) hε
  have hlog1 := Real.tendsto_log_atTop.eventually_ge_atTop 1
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp (hlog.and hlog1)
  refine ⟨max 2 b₀, by linarith [le_max_left (2 : ℝ) b₀], ?_⟩
  intro B m l hl hb hm hdiff
  have hb1 : 1 ≤ B m := by linarith [le_max_left (2 : ℝ) b₀]
  have hbl1 := hb1.trans hm
  have hB : 0 < B m := by linarith
  have hlB : 0 < B l := by linarith
  obtain ⟨hlogB, hlogB1⟩ := hb₀ (B l) ((le_max_right 2 b₀).trans (hb.trans hm))
  rw [Real.rpow_one, show (30 : ℝ) = (30 : ℕ) by norm_num,
    Real.rpow_natCast] at hlogB
  have hσ : (1 + Real.log (B l)) ^ 30 ≤ (2 : ℝ) ^ 30 * (ε * B l) := by
    calc
      _ ≤ (2 * Real.log (B l)) ^ 30 := by gcongr; linarith
      _ ≤ _ := by rw [mul_pow]; gcongr
  have hratio : B l / B m ≤ 1 + C * (((m - l : ℕ) : ℝ) + 1) := by
    rw [div_le_iff₀ hB]
    nlinarith [mul_nonneg hC (show 0 ≤ B m - 1 by linarith),
      mul_nonneg (mul_nonneg hC (Nat.cast_nonneg (α := ℝ) (m - l)))
        (show 0 ≤ B m - 1 by linarith)]
  have hterm : (L : ℝ) ^ l * B l ≤ (L : ℝ) ^ m * B m * M := by
    have hf' : f (m - l) ≤ M := (hf.le_tsum _ (fun j _ => by dsimp [f]; positivity)).trans
      (le_max_right _ _)
    have hpow : (L : ℝ) ^ l / (L : ℝ) ^ m = (1 / (L : ℝ)) ^ (m - l) := by
      rw [one_div_pow, pow_sub₀ _ (by positivity) hl]
      field_simp
    have hq : ((L : ℝ) ^ l * B l) / ((L : ℝ) ^ m * B m) ≤ f (m - l) := by
      rw [mul_div_mul_comm, hpow]
      dsimp [f]
      rw [Real.rpow_one]
      gcongr
    exact (div_le_iff₀ (by positivity)).mp (hq.trans hf') |>.trans_eq (mul_comm _ _)
  calc
    _ ≤ K * (L : ℝ) ^ l * ((2 : ℝ) ^ 30 * (ε * B l)) := by gcongr
    _ = K * (2 : ℝ) ^ 30 * ε * ((L : ℝ) ^ l * B l) := by ring
    _ ≤ K * (2 : ℝ) ^ 30 * ε * ((L : ℝ) ^ m * B m * M) := by gcongr
    _ = _ := by dsimp [ε]; field_simp

/-- Two logarithmic collars, each at most one eighth of the last area scale,
fit inside its half-width collar, including the ceilings. -/
theorem collar_ceil {x y z : ℝ} (hz : 8 ≤ z) (hx : x ≤ z / 8) (hy : y ≤ z / 8) :
    ⌈y⌉₊ ≤ ⌈z / 2⌉₊ ∧ x ≤ ((⌈z / 2⌉₊ - ⌈y⌉₊ : ℕ) : ℝ) := by
  have hceil : ⌈y⌉₊ ≤ ⌈z / 2⌉₊ := Nat.ceil_mono (by linarith)
  have hu : (⌈y⌉₊ : ℝ) ≤ max y 0 + 1 := by
    have h := Nat.ceil_mono (le_max_left y 0)
    exact (Nat.cast_le.mpr h).trans (Nat.ceil_lt_add_one (le_max_right y 0)).le
  have hl := Nat.le_ceil (z / 2)
  refine ⟨hceil, ?_⟩
  rw [Nat.cast_sub hceil]
  have hh : max y 0 ≤ z / 8 := max_le hy (by linarith)
  linarith

/-- Normalize the pair and error term in L4942 by the microscopic area scale
and the square root of the stopping-level temperature. -/
theorem normalized_terms {L β r x y Cs K : ℝ} {l j : ℕ}
    (hL : 0 < L) (hβ : 0 < β) (hr : 0 < r) (hx : 0 < x) (hy : 0 < y) :
    (Real.sqrt β / r) *
      ((L ^ l) ^ 2 * (x / β) * x ^ Cs *
        (L ^ j / L ^ l * (1 + Real.log x) ^ 30 / x * (x / y) ^ K)) =
      L ^ j * Real.sqrt (y / β) *
        (L ^ l * x ^ Cs * (1 + Real.log x) ^ 30 /
          (r * Real.sqrt y) * (x / y) ^ K) ∧
    (L ^ l * Real.sqrt (x / β)) * (L ^ j / L ^ l * x ^ (-10 : ℝ)) =
      L ^ j * Real.sqrt (y / β) * (Real.sqrt (x / y) * x ^ (-10 : ℝ)) := by
  have hsβ := Real.sq_sqrt hβ.le
  have hsβ' := Real.sqrt_pos.mpr hβ
  have hsy := Real.sqrt_pos.mpr hy
  rw [Real.sqrt_div hy.le, Real.sqrt_div hx.le, Real.sqrt_div hx.le]
  constructor
  · field_simp
    rw [hsβ]
  · field_simp

/-- Sum the individual label estimates using the scalar sum of L4942–L4951. -/
theorem sum_budget {L : ℕ} {β r C₁ C₂ Cs K D : ℝ} {B : ℕ → ℝ} {J k j : ℕ}
    (hL : 2 ≤ L) (hβ : 0 < β) (hr : 0 < r) (hk : k ≤ J)
    (hC₁ : 0 ≤ C₁)
    (hB : ∀ i ≤ k, 1 ≤ B i)
    (hsum : (∑ l ∈ Finset.range k,
        ((L : ℝ) ^ l * B l ^ Cs * (1 + Real.log (B l)) ^ 30 /
          (r * Real.sqrt (B k)) * (B l / B k) ^ K +
        Real.sqrt (B l / B k) * B l ^ (-10 : ℝ))) ≤ D * B k ^ (-7 : ℝ)) :
    (∑ i : Fin J, (Real.sqrt β / r *
      (if i.val < k then C₂ * ((L : ℝ) ^ i.val) ^ 2 * (B i / β) * B i ^ Cs *
        ((L : ℝ) ^ j / (L : ℝ) ^ i.val * (1 + Real.log (B i)) ^ 30 / B i *
          (B i / B k) ^ K) else 0) +
      (if i.val < k then C₁ * ((L : ℝ) ^ i.val * Real.sqrt (B i / β)) *
        ((L : ℝ) ^ j / (L : ℝ) ^ i.val * B i ^ (-10 : ℝ)) else 0))) ≤
      (max C₁ C₂ * D) * (L : ℝ) ^ j * Real.sqrt (B k / β) * B k ^ (-7 : ℝ) := by
  have hL' : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  let f (i : ℕ) := (L : ℝ) ^ i * B i ^ Cs * (1 + Real.log (B i)) ^ 30 /
    (r * Real.sqrt (B k)) * (B i / B k) ^ K
  let g (i : ℕ) := Real.sqrt (B i / B k) * B i ^ (-10 : ℝ)
  let M := max C₁ C₂ * ((L : ℝ) ^ j * Real.sqrt (B k / β))
  have hm : 0 ≤ M := by dsimp [M]; positivity
  calc
    _ ≤ ∑ i : Fin J, if i.val < k then M * (f i + g i) else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i.val < k
      · have hx : 0 < B i := by linarith [hB i hi.le]
        have hy : 0 < B k := by linarith [hB k le_rfl]
        obtain ⟨e₁, e₂⟩ := normalized_terms hL' hβ hr hx hy
          (Cs := Cs) (K := K) (l := i.val) (j := j)
        simp only [hi, ite_true]
        rw [show Real.sqrt β / r * (C₂ * ((L : ℝ) ^ i.val) ^ 2 * (B i / β) *
            B i ^ Cs * ((L : ℝ) ^ j / (L : ℝ) ^ i.val * (1 + Real.log (B i)) ^ 30 /
              B i * (B i / B k) ^ K)) =
            C₂ * (Real.sqrt β / r * (((L : ℝ) ^ i.val) ^ 2 * (B i / β) *
              B i ^ Cs * ((L : ℝ) ^ j / (L : ℝ) ^ i.val * (1 + Real.log (B i)) ^ 30 /
                B i * (B i / B k) ^ K))) by ring, e₁, mul_assoc C₁, e₂]
        dsimp [M, f, g]
        rw [mul_add, ← mul_assoc C₁, ← mul_assoc C₂]
        gcongr <;> first | exact le_max_left _ _ | exact le_max_right _ _
      · simp [hi]
    _ = M * ∑ i ∈ Finset.range k, (f i + g i) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then M * (f i + g i) else 0)]
      rw [← Finset.sum_filter]
      have he : (Finset.range J).filter (fun i => i < k) = Finset.range k := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [he, Finset.mul_sum]
    _ ≤ _ := by
      have ht := mul_le_mul_of_nonneg_left hsum hm
      change M * (∑ i ∈ Finset.range k, (f i + g i)) ≤ _ at ht
      exact ht.trans_eq (by dsimp [M]; ring)

end SigmaModel.CostCopied
