module

public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
public import SigmaModel.Proofs.Cost.Tuples.Geometry
public import SigmaModel.Proofs.Point.Positive.Proof
public import SigmaModel.Proofs.Point.Susceptibility.Scales
public import SigmaModel.Proofs.Range.SlowWave.Pairings

/-!
# SlowAverageSpin (P2:L141, P2:L862; Paper 1, L149–L154)

At the time `4 ε² T_β` every pair of sites of the square is within the diffusion length `2 ε r_β`. So Theorem F at
degree one bounds the correlation of the average from below. Its susceptibility bound and the positivity of the
correlations bound the variance from above.
-/

public section

open MeasureTheory
open SigmaModel.PointSusceptibilityTools

namespace SigmaModel

namespace SlowWave

/-- Two sites of a square of side `m` have distance at most `2m` (L149). -/
theorem siteDist_square {R m : ℕ} {o x y : Site R R} (hx : x ∈ square o m) (hy : y ∈ square o m) :
    siteDist x y ≤ 2 * m := by
  obtain ⟨i, hi, j, hj, rfl⟩ := CostTuples.mem_square_coords.mp hx
  obtain ⟨i', hi', j', hj', rfl⟩ := CostTuples.mem_square_coords.mp hy
  let v : Bg.Lattice := ![(i' : ℤ) - i, (j' : ℤ) - j]
  have hv : Bg.reduceSite R R v =
      CostTuples.squareCorner o i' j' - CostTuples.squareCorner o i j := by
    refine Prod.ext ?_ ?_ <;> simp [v, Bg.reduceSite, CostTuples.squareCorner]
  have h := (Bg.TorusPaths.proof R R (CostTuples.squareCorner o i j)
    (CostTuples.squareCorner o i' j')).2.2.2.2.2.2.2.1 v hv
  simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  omega

/-- A relative error at most one half, for a remaining stiffness `B ≥ 1` (L151). -/
theorem relative_lower {p β C B v : ℝ} (hp : 0 ≤ p) (hβ : 0 < β) (hB : 1 ≤ B) (hC : 2 * C ≤ B)
    (h : |v - (B / β) ^ p| ≤ C / B * (B / β) ^ p) : β ^ (-p) / 2 ≤ v := by
  have hBp : 0 < B := by linarith
  have hw : β ^ (-p) ≤ (B / β) ^ p := by
    rw [Real.rpow_neg hβ.le, ← Real.inv_rpow hβ.le, inv_eq_one_div]
    exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hB hβ.le) hp
  have hc : C / B * (B / β) ^ p ≤ 1 / 2 * (B / β) ^ p :=
    mul_le_mul_of_nonneg_right ((div_le_iff₀ hBp).mpr (by linarith)) (by positivity)
  linarith [(abs_le.mp h).1]

/-- The mean over pairs at time zero is at most the susceptibility over the number of sites (L152). -/
theorem pairs_upper {R n : ℕ} [NeZero R] (hn : 3 ≤ n) {a β : ℝ} (ha : 0 < a) (hβ : 0 < β)
    (hR : 3 ≤ R) (hRa : a * rBeta n β ≤ R) {χ : ℝ}
    (hχ : ∑ y : Site R R, corrHarmonic (torusLaw β R R n) 1 0 0 y ≤ χ) (Q : Finset (Site R R)) :
    ∑ x ∈ Q, ∑ y ∈ Q, corrHarmonic (torusLaw β R R n) 1 0 x y ≤ Q.card * χ := by
  have := isProbabilityMeasure_torusLaw (by omega : 0 < n) β R R
  have hpos := PointPositive.proof n hn a β ha hβ 1 le_rfl R (torusLaw β R R n) (.torus R hR hRa)
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun x _ => ?_
  calc
    _ ≤ ∑ y, corrHarmonic (torusLaw β R R n) 1 0 x y :=
      Finset.sum_le_univ_sum_of_nonneg fun y => hpos x y
    _ = ∑ y, corrHarmonic (torusLaw β R R n) 1 0 0 y := by
      rw [← Equiv.sum_comp (Equiv.addLeft x)]
      refine Finset.sum_congr rfl fun y _ => ?_
      have h := corr_translate hn hβ hR 0 x 0 y
      rwa [add_zero] at h
    _ ≤ χ := hχ

end SlowWave

open SlowWave

/-- `SlowAverageSpin.Stmt` from Theorem F of Paper 1. -/
theorem SlowAverageSpin.proof_of (hF : TheoremF.Stmt) : SlowAverageSpin.Stmt := by
  intro n hn a ha
  obtain ⟨⟨C₁, B₀, _, hrel⟩, c₂, C₂, β₂, _, hβ₂, hsum, _⟩ := hF n hn a ha 1 le_rfl
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < harmonicExponent n 1 := by
    unfold harmonicExponent
    exact div_pos (mul_pos (by norm_num) (by push_cast; linarith)) (by linarith)
  let H := max 1 (max B₀ (2 * C₁))
  have hH : 1 ≤ H := le_max_left _ _
  have hHB : B₀ ≤ H := (le_max_left B₀ (2 * C₁)).trans (le_max_right _ _)
  have hHC : 2 * C₁ ≤ H := (le_max_right B₀ (2 * C₁)).trans (le_max_right _ _)
  let ε := min (a / 4) (Real.exp (-logLength n H) / 2)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεa : ε ≤ a / 4 := min_le_left _ _
  have hεH : 2 * ε ≤ Real.exp (-logLength n H) := by
    linarith [min_le_right (a / 4) (Real.exp (-logLength n H) / 2)]
  let C := max C₂ 1
  have hC : 0 < C := one_pos.trans_le (le_max_right _ _)
  let β₀ := max β₂ (max 1 (max (((n : ℝ) - 2) / ε) (((n : ℝ) - 2) / (a / 3))))
  refine ⟨ε ^ 2 / (8 * C), ε, β₀, by positivity, hε, by linarith, hβ₂.trans_le (le_max_left _ _), ?_⟩
  intro β hβ R _ hRa μ m
  have hβ₂' : β₂ ≤ β := (le_max_left _ _).trans hβ
  have hβ₁ := (le_max_right _ _).trans hβ
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ₁
  have hβ₃ := (le_max_right _ _).trans hβ₁
  have hβp : 0 < β := by linarith
  let r := rBeta n β
  have hr : 0 < r := Real.exp_pos _
  have hεr : 1 ≤ ε * r := weak_scale_large hn hβ1 hε ((le_max_left _ _).trans hβ₃)
  have har : 1 ≤ a / 3 * r := weak_scale_large hn hβ1 (by positivity) ((le_max_right _ _).trans hβ₃)
  have hR : 3 ≤ R := by exact_mod_cast (show (3 : ℝ) ≤ R by linarith)
  have hm : 1 ≤ m := Nat.le_floor (by exact_mod_cast hεr)
  have hmr : (m : ℝ) ≤ ε * r := Nat.floor_le (by positivity)
  have hmr' : ε * r ≤ 2 * m := by
    have h₁ : ε * r < m + 1 := Nat.lt_floor_add_one _
    have h₂ : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hmR : 2 * m ≤ R := by
    have h₁ : ε * r ≤ a * r / 4 := by
      rw [← div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_right hεa hr.le
    have h₂ : a * r ≤ R := hRa
    exact_mod_cast (show (2 : ℝ) * m ≤ R by linarith [mul_pos ha hr])
  refine ⟨hR, hm, hmR, fun o i => ?_⟩
  have hcard : (square o m).card = m ^ 2 := CostTuples.square_card o (by omega)
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  have hlaw : IsModelLaw n a β R μ := .torus R hR hRa
  have hmean := averageSpin_mean (R := R) (by omega : 0 < n) β o m i
  let b := β ^ (-harmonicExponent n 1)
  have hb : 0 < b := Real.rpow_pos_of_pos hβp _
  let V (t : ℝ) := ∑ i, autoCorrelation μ (averageSpinMap o m i) t
  have hV (t : ℝ) : V t = n * autoCorrelation μ (averageSpinMap o m i) t := by
    calc
      V t = ∑ _j : Fin n, autoCorrelation μ (averageSpinMap o m i) t :=
        Finset.sum_congr rfl fun j _ => average_component hn hβp hR o m j i t
      _ = _ := by simp
  have hN : 0 < ((square o m).card : ℝ) := by
    rw [hcard]
    exact_mod_cast pow_pos (by omega : 0 < m) 2
  -- the lower bound at the final time
  let T := 4 * ε ^ 2 * tBeta n β
  have hT : √(β * T) = 2 * ε * r := by
    rw [show β * T = (2 * ε * r) ^ 2 by dsimp [T, tBeta, r]; field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  obtain ⟨B, hB, hHBB⟩ := remaining_at_weak_fraction hn hβ1 hH (by positivity) hεH
    (show 1 ≤ 2 * ε * r by linarith) le_rfl
  have hT₀ : 0 ≤ T := by dsimp [T, tBeta]; positivity
  have hlow : b / 2 ≤ V T := by
    have h (x : Site R R) (hx : x ∈ square o m) (y : Site R R) (hy : y ∈ square o m) :
        b / 2 ≤ corrHarmonic μ 1 T x y := by
      have hd : (siteDist x y : ℝ) ≤ 2 * m := by exact_mod_cast siteDist_square hx hy
      have he : max 1 (max (siteDist x y : ℝ) √(β * T)) = 2 * ε * r := by
        have h₁ : max (siteDist x y : ℝ) (2 * ε * r) = 2 * ε * r := max_eq_right (by linarith)
        rw [hT, h₁, max_eq_right (by linarith)]
      exact relative_lower hp.le hβp (hH.trans hHBB) (hHC.trans hHBB)
        (hrel β R μ hlaw x y T hT₀ B (he.symm ▸ hB) (hHB.trans hHBB))
    have hs : ((square o m).card : ℝ) ^ 2 * (b / 2) ≤
        ∑ x ∈ square o m, ∑ y ∈ square o m, corrHarmonic μ 1 T x y := by
      calc
        _ = ∑ _x ∈ square o m, ∑ _y ∈ square o m, b / 2 := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          ring
        _ ≤ _ := Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => h x hx y hy
    calc
      b / 2 = ((square o m).card : ℝ)⁻¹ ^ 2 * (((square o m).card : ℝ) ^ 2 * (b / 2)) := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = V T := (average_sum β o m T).symm
  -- the upper bound at time zero
  have hup : V 0 ≤ 4 * C / ε ^ 2 * b := by
    have hχ : ∑ y : Site R R, corrHarmonic μ 1 0 0 y ≤ C * (r ^ 2 * b) := by
      have h := (hsum β hβ₂' R μ hlaw).2.2
      rw [tsum_fintype] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have h := pairs_upper hn ha hβp hR hRa hχ (square o m)
    calc
      V 0 = ((square o m).card : ℝ)⁻¹ ^ 2 *
          ∑ x ∈ square o m, ∑ y ∈ square o m, corrHarmonic μ 1 0 x y := average_sum β o m 0
      _ ≤ ((square o m).card : ℝ)⁻¹ ^ 2 * ((square o m).card * (C * (r ^ 2 * b))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = C * (r ^ 2 * b) / (m : ℝ) ^ 2 := by
        rw [hcard] at hN ⊢
        push_cast at hN ⊢
        field_simp
      _ ≤ _ := by
        have hmp : 0 < (m : ℝ) := by exact_mod_cast hm
        rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div,
          le_div_iff₀ (by positivity)]
        have h₁ : (ε * r) ^ 2 ≤ (2 * m) ^ 2 := pow_le_pow_left₀ (by positivity) hmr' 2
        calc
          C * (r ^ 2 * b) * ε ^ 2 = C * b * (ε * r) ^ 2 := by ring
          _ ≤ C * b * (2 * m) ^ 2 := mul_le_mul_of_nonneg_left h₁ (mul_pos hC hb).le
          _ = _ := by ring
  have hnp : (0 : ℝ) < n := by linarith
  have hanti := autoCorrelation_antitone hn hβp hR (averageSpinMap o m i)
  have hvar := varL2_eq hn hβp hR (averageSpinMap o m i) hmean
  have hposT : 0 < autoCorrelation μ (averageSpinMap o m i) T := by
    have h : 0 < (n : ℝ) * autoCorrelation μ (averageSpinMap o m i) T := by rw [← hV]; linarith
    exact pos_of_mul_pos_right h hnp.le
  refine ⟨hcard, hmean, ?_, fun t _ ht => ?_⟩
  · rw [hvar]
    exact hposT.trans_le (hanti hT₀)
  · rw [hvar]
    refine le_trans ?_ (hanti ht)
    have h : ε ^ 2 / (8 * C) * V 0 ≤ V T := by
      refine (mul_le_mul_of_nonneg_left hup (by positivity)).trans (le_trans (le_of_eq ?_) hlow)
      field_simp
      norm_num
    rw [hV, hV, mul_left_comm] at h
    exact le_of_mul_le_mul_left h hnp

end SigmaModel
