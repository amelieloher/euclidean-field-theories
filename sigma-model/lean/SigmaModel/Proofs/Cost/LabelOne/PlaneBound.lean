module

public import SigmaModel.Proofs.Cost.LabelOne.Telescope

/-! Summing the exterior and error terms of L4913 in a fixed coordinate plane. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostLabelOne

open FormCalc

variable {n L J k : ℕ} {φ : ℝ → ℝ} {t : ℕ → ℕ} [∀ i, NeZero (t i)]
  {β r m p : ℝ} {Q : Finset (Site (t 0) (t 0))} {C : ℝ}

local notation "g" => (fun _ : ℕ => ordinaryGrid φ L)
local notation "Ω" => Config (Site (t 0) (t 0)) n
local notation "ν" => torusLaw β (t 0) (t 0) n

/-- The constant in the linear estimate for remaining stiffness ratios. -/
@[expose] noncomputable def scaleConstant (n L : ℕ) : ℝ :=
  Real.sqrt (max 1 (((n : ℝ) - 2) * Real.log L / (2 * Real.pi - 1)))

private theorem scaleConstant_ge (n L : ℕ) : 1 ≤ scaleConstant n L := by
  simp [scaleConstant]

/-- The squared estimate with a coefficient bound converts to a linear estimate. -/
theorem abs_le_of_sq_bound {a b : ℝ} (hb : 0 ≤ b) (h : |a| ^ 2 ≤ b ^ 2) :
    |a| ≤ b := by nlinarith [abs_nonneg a]

/-- The finite sum of the fields in one plane gives the original field. -/
private theorem field_telescope (P : PlaneData n L J k φ t β p m Q C) (τ : Bg.RotPlane n) :
    planeField τ P.f = fun η I =>
      planeField τ P.err η I + ∑ l : Fin (k + 1), planeField τ (P.delta l) η I := by
  classical
  funext η I
  simp only [planeField_apply, PlaneData.err, Pi.sub_apply, ← Finset.sum_mul, ← add_mul]
  congr 1
  rw [Fin.sum_univ_castSucc]
  have hs : (∑ l : Fin k, P.delta (l.castSucc : Fin (k + 1)).val (I 0).1 η) =
      ∑ l ∈ Finset.range k, (P.avg l (I 0).1 η - P.avg (l + 1) (I 0).1 η) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro l _
    simp [PlaneData.delta, ne_of_lt l.isLt]
  rw [hs]
  simp only [Fin.val_last, PlaneData.delta, ite_true]
  have ht := telescope (fun l => P.avg l (I 0).1 η) k
  linarith

/-- Per-plane sum, with the norm of the parent coefficients still expressed on microscopic sites. -/
theorem plane_bound (P : PlaneData n L J k φ t β p m Q C) (hC : 0 ≤ C)
    (hn : 3 ≤ n) (hL : 2 ≤ L) (hR : 3 ≤ t 0) (hβ : 0 < β) (hr : 0 < r)
    (hX : (rectChain t t).IsCompatible g J) (hk : k ≤ J)
    (hm : 1 < m) (hmp : m < p)
    (S : OneTest n (t 0) β r m Q) (τ : Bg.RotPlane n)
    (B : ℕ → ℝ) (hB : ∀ l ≤ k, 1 ≤ B l)
    (hrem : ∀ l ≤ k, IsRemaining n β ((L : ℝ) ^ l) (B l))
    (h0 : B 0 = β) (h : ℕ → ℝ) (hh : ∀ l ≤ k, 0 < h l ∧ h l ≤ r)
    (hDiv : ∀ l ≤ k, L ^ l ∣ t 0)
    (htrace : ∀ l ≤ k, ∀ o : Site (t 0) (t 0),
      eLpNorm (traceRatio (n := n) β (h l) o (L ^ l)) (ENNReal.ofReal p) ν ≤
        ENNReal.ofReal (2 * (B l / β))) :
    |costBoxPairing β Q S.v (planeField τ P.f) S.V| ≤
      Real.sqrt (2 * ((n : ℝ) - 1)) * scaleConstant n L * (1 + 10 * C) *
        Real.sqrt (B k / β) * Real.sqrt (∑ x, P.N x ^ 2) := by
  classical
  let W := Real.sqrt (∑ x, P.N x ^ 2)
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hW2 : W ^ 2 = ∑ x, P.N x ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hn0 : 0 < n := by omega
  let : IsProbabilityMeasure ν := isProbabilityMeasure_torusLaw hn0 β (t 0) (t 0)
  have hd : 0 ≤ (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hL0 : 0 < L := by omega
  let A := Real.sqrt (2 * ((n : ℝ) - 1)) * scaleConstant n L * Real.sqrt (B k / β) * W
  have hA : 0 ≤ A := by
    dsimp [A]
    have : 0 ≤ scaleConstant n L := (zero_le_one.trans (scaleConstant_ge n L))
    positivity
  have hp2 : 2 ≤ ENNReal.ofReal (coefficientOrder p m) := by
    calc
      (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      _ ≤ _ := ENNReal.ofReal_le_ofReal (coefficientOrder_ge hm hmp)
  have hD (l : ℕ) (hl : l ≤ k) := delta_bounds P hn0 hL0 hX hk hm hmp l hl
  let factor (l : ℕ) : ℝ := if l = k then 1 else 9 * C * (1 + ((k - l : ℕ) : ℝ))⁻¹ ^ 3
  have hfactor (l : ℕ) : 0 ≤ factor l := by
    dsimp [factor]
    split <;> positivity
  have hLayer (l : ℕ) (hl : l ≤ k) :
      |costBoxPairing β Q S.v (planeField τ (P.delta l)) S.V| ≤
        A * (if l = k then 1 else 9 * C * (1 + ((k - l : ℕ) : ℝ))⁻¹ ^ 2) := by
    have hs := layer_bound hL hX hn hR hβ hr S hm hmp l (hl.trans hk) (hDiv l hl)
      (h l) (B l / β) (hh l hl).1 (hh l hl).2 (div_nonneg (by linarith [hB l hl]) hβ.le)
      (htrace l hl) τ (P.delta l) (hD l hl) (delta_const P hL0 hX hk l hl)
      (delta_zero P hL0 hX hk l hl)
    have hsum : ∑ x, lpNorm (P.delta l x) (ENNReal.ofReal (coefficientOrder p m)) ν ^ 2 ≤
        factor l ^ 2 * W ^ 2 := by
      rw [hW2, Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => by
        rw [← mul_pow]
        exact pow_le_pow_left₀ lpNorm_nonneg (delta_norm P hn0 hm hmp hC l hl x) 2
    have hsq : |costBoxPairing β Q S.v (planeField τ (P.delta l)) S.V| ^ 2 ≤
        (Real.sqrt (2 * ((n : ℝ) - 1)) * Real.sqrt (B l / β) * factor l * W) ^ 2 := by
      apply hs.trans
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * ((n : ℝ) - 1)),
        Real.sq_sqrt (div_nonneg (by linarith [hB l hl]) hβ.le)]
      calc
        _ ≤ (2 * ((n : ℝ) - 1) * (B l / β)) * (factor l ^ 2 * W ^ 2) := by
          exact mul_le_mul_of_nonneg_left hsum (by
            have hBl : 0 ≤ B l := by linarith [hB l hl]
            positivity)
        _ = _ := by ring
    have hlin := abs_le_of_sq_bound (by positivity) hsq
    have hratio := sqrt_strength_ratio hn hL hβ (hB k le_rfl) hl
      (hrem k le_rfl) (hrem l hl)
    change Real.sqrt (B l / β) ≤ scaleConstant n L * Real.sqrt (B k / β) *
      (1 + ((k - l : ℕ) : ℝ)) at hratio
    apply hlin.trans
    calc
      _ ≤ Real.sqrt (2 * ((n : ℝ) - 1)) *
          (scaleConstant n L * Real.sqrt (B k / β) * (1 + ((k - l : ℕ) : ℝ))) *
          factor l * W := by gcongr
      _ = _ := by
        by_cases he : l = k
        · simp only [he, factor, A, ite_true, Nat.sub_self, Nat.cast_zero, add_zero, mul_one]
          ring
        · simp only [factor, ite_eq_right he, A]
          have hz : (1 + ((k - l : ℕ) : ℝ)) ≠ 0 := by positivity
          field_simp
  have hErr : |costBoxPairing β Q S.v (planeField τ P.err) S.V| ≤ A * C := by
    have hs := error_bound P hn hm hmp hC S τ
    rw [← hW2] at hs
    have hsq : |costBoxPairing β Q S.v (planeField τ P.err) S.V| ^ 2 ≤
        (Real.sqrt ((n : ℝ) - 1) * (C * (1 + (k : ℝ))⁻¹ ^ 3) * W) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hd]
      exact hs
    have hlin := abs_le_of_sq_bound (by positivity) hsq
    have hratio := sqrt_strength_ratio hn hL hβ (hB k le_rfl) (Nat.zero_le k)
      (hrem k le_rfl) (hrem 0 (Nat.zero_le k))
    rw [h0, div_self hβ.ne', Real.sqrt_one, Nat.sub_zero] at hratio
    change 1 ≤ scaleConstant n L * Real.sqrt (B k / β) * (1 + (k : ℝ)) at hratio
    have hInv : (1 + (k : ℝ))⁻¹ ^ 3 ≤ scaleConstant n L * Real.sqrt (B k / β) := by
      have hpos : 0 < 1 + (k : ℝ) := by positivity
      have hi : (1 + (k : ℝ))⁻¹ ≤ scaleConstant n L * Real.sqrt (B k / β) :=
        (inv_le_iff_one_le_mul₀ hpos).2 (by simpa [mul_comm] using hratio)
      have hi' : (1 + (k : ℝ))⁻¹ ≤ 1 :=
        (inv_le_one₀ hpos).2 (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hge : 0 ≤ (1 + (k : ℝ))⁻¹ := by positivity
      have hsq : (1 + (k : ℝ))⁻¹ ^ 2 ≤ 1 := by nlinarith
      exact (by nlinarith [mul_le_mul_of_nonneg_left hsq hge] :
        (1 + (k : ℝ))⁻¹ ^ 3 ≤ (1 + (k : ℝ))⁻¹).trans hi
    calc
      _ ≤ Real.sqrt ((n : ℝ) - 1) * (C * (1 + (k : ℝ))⁻¹ ^ 3) * W := hlin
      _ ≤ Real.sqrt (2 * ((n : ℝ) - 1)) *
          (C * (scaleConstant n L * Real.sqrt (B k / β))) * W := by
        gcongr
        linarith
      _ = _ := by dsimp [A]; ring
  let U (i : Fin (k + 2)) : Ω → Idx (Site (t 0) (t 0)) n 1 → ℝ :=
    Fin.cases (planeField τ P.err)
    (fun l => planeField τ (P.delta l.val)) i
  have hUm (i : Fin (k + 2)) : Measurable (U i) := by
    refine Fin.cases ?_ (fun l => ?_) i
    · exact planeField_measurable τ P.err (fun x => (P.moment x).1.sub
        (avg_bounds P hn0 hm hmp 0 x).1)
    · exact planeField_measurable τ _ (fun x => (hD l.val (by omega) x).1)
  have hUL (i : Fin (k + 2)) : MemLp (fun η => arr (U i η)) 2 ν := by
    refine Fin.cases ?_ (fun l => ?_) i
    · exact planeField_memLp τ P.err (fun x => ((P.moment x).2.1.sub
        (avg_bounds P hn0 hm hmp 0 x).2.2.1).mono_exponent hp2)
    · exact planeField_memLp τ _ (fun x => ((hD l.val (by omega) x).2.1).mono_exponent hp2)
  have hsum := S.sum_pair hn0 U hUm hUL
  have he : (fun η I => ∑ i, U i η I) = planeField τ P.f := by
    rw [field_telescope]
    funext η I
    rw [Fin.sum_univ_succ]
    rfl
  rw [he, Fin.sum_univ_succ, Fin.sum_univ_castSucc] at hsum
  simp only [U, Fin.cases_zero, Fin.cases_succ, Fin.val_last, Fin.val_castSucc] at hsum
  have hTail : ∑ l : Fin k,
      |costBoxPairing β Q S.v (planeField τ (P.delta (l : ℕ))) S.V| ≤ A * (9 * C) := by
    calc
      _ ≤ ∑ l : Fin k, A * (9 * C * (1 + ((k - l.val : ℕ) : ℝ))⁻¹ ^ 2) :=
        Finset.sum_le_sum fun l _ => by simpa [ne_of_lt l.isLt] using hLayer l.val l.isLt.le
      _ = A * (9 * C) * ∑ l : Fin k, (1 + ((k - l.val : ℕ) : ℝ))⁻¹ ^ 2 := by
        simp_rw [Finset.mul_sum, mul_assoc]
      _ ≤ _ := by
        have hb := inverse_square_sum k
        rw [← Fin.sum_univ_eq_sum_range] at hb
        simpa using mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ A * (9 * C))
  have hTop : |costBoxPairing β Q S.v (planeField τ (P.delta k)) S.V| ≤ A := by
    simpa using hLayer k le_rfl
  have hsum' := hsum.trans (add_le_add hErr (add_le_add hTail hTop))
  dsimp [A, W] at hsum'
  convert hsum' using 1
  ring

end SigmaModel.CostLabelOne
