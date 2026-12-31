module

public import SigmaModel.Proofs.Cost.ExteriorTwo.RotationMoment
public import SigmaModel.Proofs.Cost.ExteriorTwo.CellPairs
public import SigmaModel.Proofs.Cost.Budget.SeriesTools

/-! A common integrable majorant of the separated inverse bounds, L4853–L4865. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostExteriorTwo

open FormCalc CostTraceLow Real

variable {n R N L l : ℕ} [NeZero R] {Q : Finset (Site R R)}

noncomputable section

/-- A scalar majorant of the finite tensor telescope. -/
def pairBudget (S : CellPairs R N (L ^ l) Q) (β : ℝ)
    (A : Fin 2 → Matrix (Fin n) (Fin n) ℝ) (z : S.Pair) (η : Config (Site R R) n) : ℝ :=
  (1 + L) * ∑ m ∈ Finset.range (l + 1), ((L : ℝ) ^ m)⁻¹ *
    ∑ j : Fin 2, ‖boxPair β ((L : ℝ) ^ (l - m)) (S.parts z j)
      (rotationOn (S.E (S.index z j)) (A j)) η‖ ^ 2 +
      ((L : ℝ) ^ l)⁻¹ * (9 * n * ((L : ℝ) ^ l) ^ 2)

private theorem parts_card (S : CellPairs R N (L ^ l) Q) (z : S.Pair) (j : Fin 2) :
    (S.parts z j).card ≤ 9 * (L ^ l) ^ 2 := by
  unfold CellPairs.parts CellPairs.Y square
  refine Finset.card_image_le.trans ?_
  simp only [Finset.card_product, Finset.card_range]
  exact le_of_eq (by ring)

/-- The majorant dominates the tensor budget, using the arithmetic mean in each tensor term. -/
theorem tensorBudget_le_pairBudget (hn : 0 < n) (hL : 2 ≤ L)
    (S : CellPairs R N (L ^ l) Q) {β : ℝ} (_hβ : 0 < β)
    (A : Fin 2 → Matrix (Fin n) (Fin n) ℝ) (hA : ∀ j, (A j).transpose = -A j)
    (hN : ∀ j, soNormSq (A j) ≤ 1) (z : S.Pair) (η : Config (Site R R) n) :
    let φ (j : Fin 2) := boxCls β (S.parts z j) (supportedField (S.E (S.index z j)) (A j)) η
    tensorBudget (φ 0) (φ 1) ((L : ℝ) ^ l / Real.sqrt β) (L : ℝ) l ≤
      pairBudget S β A z η := by
  intro φ
  have hpos : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hspeed (m : ℕ) (hm : m ≤ l) :
      ((L : ℝ) ^ l / Real.sqrt β) / (L : ℝ) ^ m =
        (L : ℝ) ^ (l - m) / Real.sqrt β := by
    rw [div_div, mul_comm (Real.sqrt β), ← div_div]
    congr 1
    rw [div_eq_mul_inv, ← pow_sub₀ (L : ℝ) hpos.ne' hm]
  have hcost (j : Fin 2) (m : ℕ) (hm : m ≤ l) :
      minCost (fun _ : S.parts z j => ((L : ℝ) ^ l / Real.sqrt β) / (L : ℝ) ^ m)
        (φ j) = ‖boxPair β ((L : ℝ) ^ (l - m)) (S.parts z j)
          (rotationOn (S.E (S.index z j)) (A j)) η‖ ^ 2 := by
    simp only [hspeed m hm, φ, supportedField_eq_rotationOn, boxPair, minCost]
  have hnorm (j : Fin 2) : ‖φ j‖ ^ 2 ≤ 9 * (n : ℝ) * ((L : ℝ) ^ l) ^ 2 := by
    have h := supportedRotation_norm_sq_le hn β (S.parts z j) (S.E (S.index z j))
      (A j) (hA j) (hN j) η
    have hc : ((S.parts z j).card : ℝ) ≤ 9 * ((L : ℝ) ^ l) ^ 2 := by
      exact_mod_cast parts_card S z j
    refine h.trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n)]
  unfold tensorBudget pairBudget
  rw [mul_comm (2 : ℝ) (1 + (L : ℝ)), mul_assoc]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 1 + (L : ℝ))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm' : m ≤ l := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    rw [Fin.sum_univ_two, hcost 0 m hm', hcost 1 m hm']
    let x := ‖boxPair β ((L : ℝ) ^ (l - m)) (S.parts z 0)
      (rotationOn (S.E (S.index z 0)) (A 0)) η‖ ^ 2
    let y := ‖boxPair β ((L : ℝ) ^ (l - m)) (S.parts z 1)
      (rotationOn (S.E (S.index z 1)) (A 1)) η‖ ^ 2
    change 2 * (((L : ℝ) ^ m)⁻¹ * √(x * y)) ≤ ((L : ℝ) ^ m)⁻¹ * (x + y)
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hx : 0 ≤ x := sq_nonneg _
    have hy : 0 ≤ y := sq_nonneg _
    have hsqrt : √(x * y) ≤ (x + y) / 2 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (x - y)]⟩
    linarith
  · have hh : ‖φ 0‖ * ‖φ 1‖ ≤ 9 * (n : ℝ) * ((L : ℝ) ^ l) ^ 2 := by
      have h₀ := hnorm 0
      have h₁ := hnorm 1
      nlinarith only [sq_nonneg (‖φ 0‖ - ‖φ 1‖), h₀, h₁]
    exact mul_le_mul_of_nonneg_left hh (by positivity)

/-- Uniform constant in the polynomially weighted geometric sum. -/
def scaleGrowthConstant (n L : ℕ) : ℝ := ((n : ℝ) - 2) * log L / (2 * π - 1)

theorem scaleGrowthConstant_nonneg {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) :
    0 ≤ scaleGrowthConstant n L := by
  unfold scaleGrowthConstant
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hd : 0 < 2 * π - 1 := by linarith [pi_gt_three]
  exact div_nonneg (mul_nonneg (by linarith) (log_nonneg (by linarith))) hd.le

/-- A constant depending only on the parameters preceding the finite history. -/
def pairBudgetConstant (n L : ℕ) (Cstar : ℝ) : ℝ :=
  2 * (1 + L) * ((n : ℝ) - 1) *
    (∑' m : ℕ, ((L : ℝ) ^ m)⁻¹ *
      (1 + scaleGrowthConstant n L * ((m : ℝ) + 1)) ^ (Cstar + 1)) +
    9 * n * (1 + scaleGrowthConstant n L)

theorem pairBudgetConstant_nonneg (hn : 3 ≤ n) (hL : 2 ≤ L) (Cstar : ℝ) :
    0 ≤ pairBudgetConstant n L Cstar := by
  have hc := scaleGrowthConstant_nonneg hn hL
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  unfold pairBudgetConstant
  positivity

/-- Finite weighted pairs and a constant remainder admit a summed moment bound. -/
private theorem aggregate_moment {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {r : ℝ≥0∞} (hr : 1 ≤ r)
    (I : Finset ℕ) (a w : ℕ → ℝ) (f : ℕ → Fin 2 → Ω → ℝ)
    (C D b B : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hb : 0 ≤ b)
    (hB : b ≤ B) (ha : ∀ m, 0 ≤ a m) (hw : ∀ m, 0 ≤ w m)
    (hws : Summable fun m => a m * w m)
    (hcost : ∀ m ∈ I, ∀ j, eLpNorm (f m j) r ν ≤ ENNReal.ofReal (C * w m)) :
    eLpNorm (fun η => D * ∑ m ∈ I, a m * ∑ j, f m j η + b) r ν ≤
      ENNReal.ofReal (D * (2 * C * ∑' m, a m * w m) + B) := by
  have hterm (m : ℕ) (hm : m ∈ I) :
      eLpNorm (fun η => a m * ∑ j, f m j η) r ν ≤
        ENNReal.ofReal (2 * C * (a m * w m)) := by
    have h := finite_moment hr Finset.univ (f m) (fun _ => C * w m)
      (fun _ _ => mul_nonneg hC (hw m)) (fun j _ => hcost m hm j)
    have hh := scaled_moment (ha m) h
    refine hh.trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    ring
  have hsum := finite_moment hr I (fun m η => a m * ∑ j, f m j η)
    (fun m => 2 * C * (a m * w m))
    (fun m _ => mul_nonneg (by positivity) (mul_nonneg (ha m) (hw m))) hterm
  have hsum' := scaled_moment hD hsum
  let F (η : Ω) := D * ∑ m ∈ I, a m * ∑ j, f m j η
  change eLpNorm (F + fun _ => b) r ν ≤ _
  have hbnd : eLpNorm (fun _ : Ω => b) r ν ≤ ENNReal.ofReal B := by
    rw [eLpNorm_const b (ne_of_gt (zero_lt_one.trans_le hr))
      (IsProbabilityMeasure.ne_zero ν), measure_univ, ENNReal.one_rpow, mul_one,
      Real.enorm_eq_ofReal hb]
    exact ENNReal.ofReal_le_ofReal hB
  refine (eLpNorm_add_le hr).trans ((add_le_add hsum' hbnd).trans ?_)
  · have hsum₀ : 0 ≤ D * ∑ m ∈ I, 2 * C * (a m * w m) :=
      mul_nonneg hD (Finset.sum_nonneg fun m _ =>
        mul_nonneg (by positivity) (mul_nonneg (ha m) (hw m)))
    rw [← ENNReal.ofReal_add hsum₀ (hb.trans hB)]
    apply ENNReal.ofReal_le_ofReal
    simp only [← Finset.mul_sum]
    have hf := hws.sum_le_tsum I (fun m _ => mul_nonneg (ha m) (hw m))
    exact add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hf (show 0 ≤ 2 * C by positivity)) hD) le_rfl

private theorem pair_term_moment (hn : 3 ≤ n) (hL : 2 ≤ L)
    (S : CellPairs R N (L ^ l) Q) (hR : L ^ l ∣ R)
    (β : ℝ) (hβ : 0 < β) (B : ℕ → ℝ) (p₀ Cstar s : ℝ)
    (hp₀ : 0 ≤ p₀) (hC : 0 ≤ Cstar) (hs : 1 ≤ s) (hBl : 1 ≤ B l)
    (hrem : ∀ i ≤ l, IsRemaining n β ((L : ℝ) ^ i) (B i))
    (hmom : ∀ i ≤ l, ∀ a : Site R R,
      eLpNorm (traceRatio (n := n) β ((L : ℝ) ^ i * B i ^ (-p₀)) a (L ^ i))
        (ENNReal.ofReal s) (torusLaw β R R n) ≤ ENNReal.ofReal (B i ^ Cstar * (B i / β)))
    (A : Fin 2 → Matrix (Fin n) (Fin n) ℝ) (hA : ∀ j, (A j).transpose = -A j)
    (hN : ∀ j, soNormSq (A j) ≤ 1) (z : S.Pair) :
    ∀ m ∈ Finset.range (l + 1), ∀ j : Fin 2,
      eLpNorm (fun η => ‖boxPair β ((L : ℝ) ^ (l - m)) (S.parts z j)
        (rotationOn (S.E (S.index z j)) (A j)) η‖ ^ 2)
        (ENNReal.ofReal s) (torusLaw β R R n) ≤
      ENNReal.ofReal (((n : ℝ) - 1) * (((L : ℝ) ^ l) ^ 2 * (B l / β) * B l ^ Cstar) *
        (1 + scaleGrowthConstant n L * ((m : ℝ) + 1)) ^ (Cstar + 1)) := by
  let c := scaleGrowthConstant n L
  let u : ℝ := (L : ℝ) ^ l
  let T := u ^ 2 * (B l / β) * B l ^ Cstar
  have hBn (i : ℕ) (hi : i ≤ l) : 1 ≤ B i :=
    hBl.trans (remaining_growth hn hL hBl hi (hrem l le_rfl) (hrem i hi)).1
  have hc : 0 ≤ c := scaleGrowthConstant_nonneg hn hL
  have hn₀ : 0 ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith
  have hb : 0 < B l := by linarith
  have hT : 0 ≤ T := by dsimp [T, u]; positivity
  intro m hm j
  have hm' : m ≤ l := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  have hh := rotation_pair_moment hn hL hR β hβ B p₀ Cstar s hp₀ hC hs hBn hmom
    (S.parts z j) (S.origin (S.index z j)) (S.E_subset_Y _) (A j) (hA j) (hN j) m hm'
  refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
  have hscale := trace_scale_growth hn hL hβ hBl hm' hC
    (hrem l le_rfl) (hrem (l - m) (by omega))
  change B (l - m) ^ Cstar * (B (l - m) / β) ≤
    B l ^ Cstar * (B l / β) * (1 + c * (m : ℝ)) ^ (Cstar + 1) at hscale
  have hpow : (1 + c * (m : ℝ)) ^ (Cstar + 1) ≤
      (1 + c * ((m : ℝ) + 1)) ^ (Cstar + 1) := by gcongr; linarith
  calc
    _ ≤ ((n : ℝ) - 1) * u ^ 2 *
        (B l ^ Cstar * (B l / β) * (1 + c * (m : ℝ)) ^ (Cstar + 1)) :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = ((n : ℝ) - 1) * T * (1 + c * (m : ℝ)) ^ (Cstar + 1) := by dsimp [T]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (mul_nonneg hn₀ hT)

/-- The majorant has the uniform required moment on the microscopic Gibbs law. -/
theorem pairBudget_moment (hn : 3 ≤ n) (hL : 2 ≤ L)
    (S : CellPairs R N (L ^ l) Q) (hR : L ^ l ∣ R)
    (β : ℝ) (hβ : 0 < β) (B : ℕ → ℝ) (p₀ Cstar s : ℝ)
    (hp₀ : 0 ≤ p₀) (hC : 0 ≤ Cstar) (hs : 1 ≤ s) (hBl : 1 ≤ B l)
    (hrem : ∀ i ≤ l, IsRemaining n β ((L : ℝ) ^ i) (B i))
    (hmom : ∀ i ≤ l, ∀ a : Site R R,
      eLpNorm (traceRatio (n := n) β ((L : ℝ) ^ i * B i ^ (-p₀)) a (L ^ i))
        (ENNReal.ofReal s) (torusLaw β R R n) ≤ ENNReal.ofReal (B i ^ Cstar * (B i / β)))
    (A : Fin 2 → Matrix (Fin n) (Fin n) ℝ) (hA : ∀ j, (A j).transpose = -A j)
    (hN : ∀ j, soNormSq (A j) ≤ 1) (z : S.Pair) :
    eLpNorm (pairBudget S β A z) (ENNReal.ofReal s) (torusLaw β R R n) ≤
      ENNReal.ofReal (pairBudgetConstant n L Cstar * ((L : ℝ) ^ l) ^ 2 *
        (B l / β) * B l ^ Cstar) := by
  let ν := torusLaw β R R n
  let r := ENNReal.ofReal s
  let c := scaleGrowthConstant n L
  let u : ℝ := (L : ℝ) ^ l
  let T := u ^ 2 * (B l / β) * B l ^ Cstar
  let a (m : ℕ) := ((L : ℝ) ^ m)⁻¹
  let w (m : ℕ) := (1 + c * ((m : ℝ) + 1)) ^ (Cstar + 1)
  let f (m : ℕ) (j : Fin 2) (η : Config (Site R R) n) :=
    ‖boxPair β ((L : ℝ) ^ (l - m)) (S.parts z j)
      (rotationOn (S.E (S.index z j)) (A j)) η‖ ^ 2
  have hb : 0 < B l := by linarith
  have hc : 0 ≤ c := scaleGrowthConstant_nonneg hn hL
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hL₀ : (0 : ℝ) < L := by linarith
  have hn₀ : 0 ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith
  have hT : 0 ≤ T := by dsimp [T, u]; positivity
  have hr : 1 ≤ r := ENNReal.one_le_ofReal.mpr hs
  have hws : Summable fun m => a m * w m := by
    simpa only [a, w, inv_pow] using CostBudget.summable_geometric_affine_rpow
      (inv_pos.mpr hL₀) (inv_lt_one_of_one_lt₀ hL') hc (by linarith : 0 ≤ Cstar + 1)
  have hrest : ((L : ℝ) ^ l)⁻¹ * (9 * (n : ℝ) * u ^ 2) ≤ 9 * n * (1 + c) * T := by
    have hh := remainder_scale_growth hn hL hβ hBl (hrem l le_rfl)
    change ((L : ℝ) ^ l)⁻¹ ≤ (1 + c) * (B l / β) at hh
    have hpow : 1 ≤ B l ^ Cstar := Real.one_le_rpow hBl hC
    calc
      _ ≤ ((1 + c) * (B l / β)) * (9 * (n : ℝ) * u ^ 2) :=
        mul_le_mul_of_nonneg_right hh (by positivity)
      _ = 9 * n * (1 + c) * (u ^ 2 * (B l / β)) := by ring
      _ ≤ _ := by
        dsimp [T]
        nlinarith only [mul_le_mul_of_nonneg_left hpow
          (by positivity : 0 ≤ 9 * n * (1 + c) * (u ^ 2 * (B l / β)))]
  have : IsProbabilityMeasure ν := isProbabilityMeasure_torusLaw (by omega) β R R
  have hcost := pair_term_moment hn hL S hR β hβ B p₀ Cstar s hp₀ hC hs hBl hrem hmom
    A hA hN z
  have hh := aggregate_moment (ν := ν) hr (Finset.range (l + 1)) a w f
    (((n : ℝ) - 1) * T) (1 + (L : ℝ)) (((L : ℝ) ^ l)⁻¹ * (9 * (n : ℝ) * u ^ 2))
    (9 * n * (1 + c) * T) (by positivity) (by positivity) (by positivity)
    hrest (fun _ => by dsimp [a]; positivity) (fun _ => by dsimp [w]; positivity)
    hws hcost
  refine hh.trans_eq ?_
  congr 1
  dsimp [pairBudgetConstant, T, c, w, a, u]
  ring

end

end SigmaModel.CostExteriorTwo
