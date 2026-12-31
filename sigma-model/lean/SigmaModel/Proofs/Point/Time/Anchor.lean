module

public import SigmaModel.Proofs.Point.Time.Heat
public import SigmaModel.Proofs.Point.Time.Scales
public import SigmaModel.Proofs.Point.Time.Integrals

/-! PointTimeAnchor (L7856–L7865). A sufficiently large fixed anchor stiffness
allows an integrable inverse-square-root majorant on the initial interval. -/

public section

open MeasureTheory Real Set
namespace SigmaModel

open PointTime

private theorem relative_bounds {A β B p v : ℝ} (hβ : 0 < β) (hB : 0 < B)
    (hA : 2 * |A| ≤ B)
    (h : |v - (B / β) ^ p| ≤ A / B * (B / β) ^ p) :
    B ^ p / 2 * β ^ (-p) ≤ v ∧ v ≤ 2 * B ^ p * β ^ (-p) := by
  have ha : A / B ≤ 1 / 2 := (div_le_iff₀ hB).2 (by linarith [le_abs_self A])
  have hw : (B / β) ^ p = B ^ p * β ^ (-p) := by
    rw [div_rpow hB.le hβ.le, rpow_neg hβ.le, div_eq_mul_inv]
  have hh := abs_le.mp (h.trans (mul_le_mul_of_nonneg_right ha (by positivity)))
  rw [hw] at hh
  constructor <;> nlinarith only [hh.1, hh.2, rpow_nonneg hB.le p, rpow_nonneg hβ.le (-p)]

private theorem normalized_length {β r u : ℝ} (hβ : 0 < β) (hr : 0 ≤ r) :
    pointLength β (r ^ 2 / β * u) = max 1 (r * sqrt u) := by
  unfold pointLength
  rw [show β * (r ^ 2 / β * u) = r ^ 2 * u by field_simp,
    sqrt_mul (sq_nonneg r), sqrt_sq hr]

private theorem diagonal_relative {n R l : ℕ} {β A B₀ B t : ℝ}
    {μ : Measure (Config (Site R R) n)} [IsFiniteMeasure μ]
    (hrel : PointRelativeLaw μ l β A B₀) (hβ : 0 < β) (ht : 0 ≤ t)
    (hrem : IsRemaining n β (pointLength β t) B) (hB : 0 < B)
    (hB₀ : B₀ ≤ B) (hA : 2 * |A| ≤ B) :
    let p := harmonicExponent n l
    let v := corrHarmonic μ l t 0 0
    B ^ p / 2 * β ^ (-p) ≤ v ∧ v ≤ 2 * B ^ p * β ^ (-p) := by
  apply relative_bounds hβ hB hA
  apply hrel 0 0 t ht B _ hB₀
  simpa [siteDist, pointLength, max_eq_right (sqrt_nonneg _)] using hrem

private theorem anchor_positive_length {n : ℕ} (hn : 3 ≤ n) {H : ℝ} (hH : 1 ≤ H) :
    0 < logLength n H := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hHp : 0 < H := by linarith
  unfold logLength
  apply div_pos _ (by linarith)
  nlinarith [log_le_sub_one_of_pos hHp, mul_le_mul_of_nonneg_right pi_gt_three.le hHp.le]

private theorem anchor_at_one {β r : ℝ} (hβ : 0 < β) (hr : 1 ≤ r) :
    pointLength β (r ^ 2 / β) = r := by
  simpa [max_eq_right hr] using normalized_length hβ (by linarith : 0 ≤ r)
    (u := 1)

private theorem early_bound {n R l : ℕ} {β A B₀ H r : ℝ}
    {μ : Measure (Config (Site R R) n)} [IsFiniteMeasure μ]
    (hn : 3 ≤ n) (hβ : 0 < β) (hrel : PointRelativeLaw μ l β A B₀)
    (hH : 1 ≤ H) (hB₀ : B₀ ≤ H) (hA : 2 * |A| ≤ H)
    (hpH : ((n : ℝ) - 2) * harmonicExponent n l ≤ H)
    (hrem : IsRemaining n β r H) :
    ∀ u ∈ Ioo (0 : ℝ) 1,
      corrHarmonic μ l (r ^ 2 / β * u) 0 0 ≤
        (2 * H ^ harmonicExponent n l * β ^ (-harmonicExponent n l)) * u ^ (-(1 / 2) : ℝ) := by
  intro u hu
  let p := harmonicExponent n l
  let t := r ^ 2 / β * u
  let r' := pointLength β t
  have hr : 0 < r := by linarith [hrem.1]
  have ht : 0 ≤ t := by dsimp [t]; exact mul_nonneg (div_nonneg (sq_nonneg r) hβ.le) hu.1.le
  have he : r' = max 1 (r * sqrt u) := normalized_length hβ hr.le
  have hsr : r * sqrt u ≤ r' := he ▸ le_max_right _ _
  have hr' : 1 ≤ r' := he ▸ le_max_left _ _
  have hle : r' ≤ r := by
    rw [he, max_le_iff]
    exact ⟨hrem.1, mul_le_of_le_one_right hr.le (by simpa using sqrt_le_sqrt hu.2.le)⟩
  obtain ⟨B, hB, hHB⟩ := remaining_above hn hrem hr' hle
  have hBp : 0 < B := by linarith
  have hv := (diagonal_relative hrel hβ ht hB hBp (hB₀.trans hHB) (hA.trans hHB)).2
  have hpow := remaining_power hn hH hpH hrem hB hHB
  have hratio : r / r' ≤ u ^ (-(1 / 2) : ℝ) := by
    rw [rpow_neg hu.1.le, ← sqrt_eq_rpow]
    rw [div_le_iff₀ (by linarith : 0 < r'), mul_comm (√u)⁻¹ r', ← div_eq_mul_inv]
    exact (le_div_iff₀ (sqrt_pos.2 hu.1)).2 hsr
  change corrHarmonic μ l t 0 0 ≤ _
  calc
    _ ≤ 2 * B ^ p * β ^ (-p) := hv
    _ ≤ 2 * (H ^ p * (r / r')) * β ^ (-p) := by gcongr
    _ ≤ 2 * (H ^ p * u ^ (-(1 / 2) : ℝ)) * β ^ (-p) := by gcongr
    _ = _ := by dsimp [p]; ring

theorem PointTimeAnchor.proof : PointTimeAnchor.Stmt := by
  intro n hn a _ l _ A B₀ _ hrelative
  let p := harmonicExponent n l
  let H := max 1 (max B₀ (max (2 * |A|) (((n : ℝ) - 2) * p)))
  have hH : 1 ≤ H := le_max_left _ _
  have hB₀ : B₀ ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hA : 2 * |A| ≤ H := (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hpH : ((n : ℝ) - 2) * p ≤ H := (le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  let ε := exp (-logLength n H)
  have hε : 0 < ε := exp_pos _
  have hε₁ : ε < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (anchor_positive_length hn hH))
  have hε₂ : ε ^ 2 ≤ 1 := by nlinarith
  have hHp : 0 < H := by linarith
  have hP : 0 < H ^ p := rpow_pos_of_pos hHp _
  let c := ε ^ 2 * (H ^ p / 2)
  let C := 4 * H ^ p
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨ε, c, C, H, hε, hε₁, hc, hHp, ?_⟩
  intro β hβ R μ _ hμ
  have hβp : 0 < β := hHp.trans_le hβ
  let r := ε * rBeta n β
  let T := ε ^ 2 * tBeta n β
  let b := β ^ (-p)
  let v := fun t => corrHarmonic μ l t (0 : Site R R) 0
  have hb : 0 < b := rpow_pos_of_pos hβp _
  have hrem : IsRemaining n β r H := anchor_remaining hn hH hβ
  have hT : T = r ^ 2 / β := by dsimp [T, r, tBeta]; ring
  have hTp : 0 < T := by rw [hT]; positivity [hrem.1]
  have hunit : 0 < tBeta n β := by unfold tBeta rBeta; positivity
  have hrT : pointLength β T = r := hT.symm ▸ anchor_at_one hβp hrem.1
  have hrT' : IsRemaining n β (pointLength β T) H := hrT.symm ▸ hrem
  have hrel := hrelative β R μ hμ
  obtain ⟨hvlo, hvhi⟩ := diagonal_relative hrel hβp hTp.le hrT' hHp hB₀ hA
  obtain ⟨hcont, _, hm⟩ := diagonal_regular μ (model_closed hn hβp hμ) l 0
  change c * b ≤ v T ∧ v T ≤ C * b ∧ IntervalIntegrable v volume 0 T ∧
      c * (tBeta n β * b) ≤ (∫ t in (0 : ℝ)..T, v t) ∧
      (∫ t in (0 : ℝ)..T, v t) ≤ C * (tBeta n β * b)
  have hcb : c ≤ H ^ p / 2 := by
    dsimp [c]
    exact mul_le_of_le_one_left (by positivity) hε₂
  refine ⟨(mul_le_mul_of_nonneg_right hcb hb.le).trans hvlo, ?_,
    hcont.intervalIntegrable 0 T, ?_, ?_⟩
  · exact hvhi.trans (by dsimp [C]; nlinarith [mul_nonneg hP.le hb.le])
  · calc
      _ = T * (H ^ p / 2 * b) := by dsimp [c, T]; ring
      _ ≤ T * v T := mul_le_mul_of_nonneg_left hvlo hTp.le
      _ ≤ _ := integral_lower hcont hm hTp.le
  · have hbound := early_bound hn hβp hrel hH hB₀ hA hpH hrem
    have hInt := integral_le_inv_sqrt hcont hTp (D := 2 * H ^ p * b) (by
      intro u hu
      rw [hT]
      exact hbound u hu)
    refine hInt.trans ?_
    calc
      2 * T * (2 * H ^ p * b) = ε ^ 2 * (C * (tBeta n β * b)) := by
        dsimp [T, C]; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hε₂

end SigmaModel
