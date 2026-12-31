module

public import SigmaModel.Proofs.Screen.PairScore.VarianceBound
public import SigmaModel.Proofs.Screen.PairScore.Telescope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The integrated one-tile tensor estimate for ScreenPairScore, L5939–L5969. -/

public section

open MeasureTheory

namespace SigmaModel.ScreenPairScore

open FormCalc Bg CostExteriorTwo CostPathLength

variable {n t w : ℕ}

namespace TileData

variable (P : TileData t w)

@[expose] noncomputable def scoreSquare (β : ℝ) (A : Fin n × Fin n)
    (η : Config (Site t w) n) : ℝ :=
  ∫ q, screenBoxScore β P.X (planeGen A.1 A.2) P.f (glue P.I q η)^2 ∂condLaw β P.I η

@[expose] noncomputable def scaleProduct (β : ℝ) (A A' : Fin n × Fin n) (L j m : ℕ)
    (η : Config (Site t w) n) : ℝ :=
  minCost (fun _ => (L : ℝ)^(j-m) / √β)
      (boxCls β P.Y (rotation P.D (planeGen A'.1 A'.2)) η) *
    minCost (fun _ => (L : ℝ)^(j-m) / √β)
      (funCls (condLaw β P.I η) (fun q =>
        screenBoxScore β P.X (planeGen A.1 A.2) P.f (glue P.I q η)))

@[expose] noncomputable def budget (β : ℝ) (A A' : Fin n × Fin n) (L j : ℕ)
    (η : Config (Site t w) n) : ℝ :=
  16*(1+(L : ℝ))^2*∑ m ∈ Finset.range (j+1), ((L : ℝ)^m)⁻¹ *
    P.scaleProduct β A A' L j m η +
  2*((L : ℝ)^j)⁻¹*(25*(n : ℝ)*P.D.card)*P.scoreSquare β A η

theorem scaleProduct_nonneg (β : ℝ) (A A' : Fin n × Fin n) (L j m : ℕ)
    (η : Config (Site t w) n) : 0 ≤ P.scaleProduct β A A' L j m η := by
  unfold scaleProduct minCost
  positivity

theorem budget_nonneg (β : ℝ) (A A' : Fin n × Fin n) (L j : ℕ)
    (η : Config (Site t w) n) : 0 ≤ P.budget β A A' L j η := by
  unfold budget
  apply add_nonneg
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ =>
      mul_nonneg (by positivity) (P.scaleProduct_nonneg β A A' L j m η))
  · exact mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)

theorem rotation_norm_bound (hn : 0 < n) (β : ℝ) (A' : Fin n × Fin n)
    (hA' : A' ∈ planes n) (hcard : P.D.card = P.ℓ^2) (η : Config (Site t w) n) :
    ‖boxCls β P.Y (rotation P.D (planeGen A'.1 A'.2)) η‖^2 ≤ 25*n*P.D.card := by
  rw [rotation_eq]
  have h := supportedRotation_norm_sq_le hn β P.Y P.D (planeGen A'.1 A'.2)
    (plane_skew _ _) (le_of_eq (plane_norm _ _ (Finset.mem_filter.mp hA').2)) η
  have hsub : P.Y ⊆ P.X.filter (fun x => siteMaxDist P.y x ≤ 2*P.ℓ) :=
    fun x hx => Finset.mem_filter.mpr ⟨P.Y_subset_X hx, P.enlarge_props.2.2.1 x hx⟩
  have hc := (Finset.card_le_card hsub).trans (clipped_ball_card P.X P.y (2*P.ℓ))
  have hc' : P.Y.card ≤ 25*P.D.card := by
    rw [hcard]
    exact hc.trans ((Nat.pow_le_pow_left (show 2*(2*P.ℓ)+1 ≤ 5*P.ℓ by
      have := P.side_pos; omega) 2).trans_eq (by ring))
  refine h.trans ?_
  have hc'' : (P.Y.card : ℝ) ≤ 25*P.D.card := by exact_mod_cast hc'
  nlinarith only [mul_le_mul_of_nonneg_right hc'' (Nat.cast_nonneg n)]

theorem score_norm_eq (hn : 0 < n) (β : ℝ) (A : Fin n × Fin n)
    (η : Config (Site t w) n) :
    ‖funCls (condLaw β P.I η) (fun q =>
      screenBoxScore β P.X (planeGen A.1 A.2) P.f (glue P.I q η))‖ ^ 2 =
      P.scoreSquare β A η := by
  have : IsProbabilityMeasure (condLaw β P.I η) := isProbabilityMeasure_condLaw hn β _ _
  let g (q : Config P.I n) := screenBoxScore β P.X (planeGen A.1 A.2) P.f (glue P.I q η)
  have hg : MemLp g 2 (condLaw β P.I η) :=
    ((box_score_continuous β P.X _ P.f).comp (continuous_glue _ _)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hc := FormLinks.fun_isClass hg
  rw [← real_inner_self_eq_norm_sq, FormLinks.fun_pairing hc hc]
  simp [scoreSquare, g, pow_two]

theorem tensor_le_budget (hn : 0 < n) {β : ℝ} (_hβ : 0 < β)
    (A A' : Fin n × Fin n) (hA' : A' ∈ planes n)
    {L j : ℕ} (hL : 2 ≤ L) (hℓ : P.ℓ = L^j) (hcard : P.D.card = P.ℓ^2)
    (η : Config (Site t w) n) :
    tensorBudgetScore (boxCls β P.Y (rotation P.D (planeGen A'.1 A'.2)) η)
      (funCls (condLaw β P.I η) (fun q =>
        screenBoxScore β P.X (planeGen A.1 A.2) P.f (glue P.I q η)))
      ((P.ℓ : ℝ)/√β) (L : ℝ) j ^ 2 ≤ P.budget β A A' L j η := by
  let φ := boxCls β P.Y (rotation P.D (planeGen A'.1 A'.2)) η
  let G := funCls (condLaw β P.I η) (fun q =>
    screenBoxScore β P.X (planeGen A.1 A.2) P.f (glue P.I q η))
  let v := (P.ℓ : ℝ)/√β
  have hL' : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hspeed (m : ℕ) (hm : m ≤ j) :
      v / (L : ℝ)^m = (L : ℝ)^(j-m) / √β := by
    dsimp [v]
    rw [hℓ, Nat.cast_pow, div_div, mul_comm (√β), ← div_div,
      div_eq_mul_inv ((L : ℝ)^j) ((L : ℝ)^m), ← pow_sub₀ (L : ℝ) hL'.ne' hm]
  have he (m : ℕ) (hm : m ∈ Finset.range (j+1)) :
      minCost (fun _ => v / (L : ℝ)^m) φ * minCost (fun _ => v / (L : ℝ)^m) G =
        P.scaleProduct β A A' L j m η := by
    rw [hspeed m (by simpa using hm)]
    rfl
  change tensorBudgetScore φ G v (L : ℝ) j ^ 2 ≤ _
  unfold tensorBudgetScore
  rw [Finset.sum_congr rfl (fun m hm => by rw [he m hm])]
  refine (tensor_square_bound hL _ (fun m _ => P.scaleProduct_nonneg β A A' L j m η)
    (‖φ‖ * ‖G‖)).trans ?_
  unfold budget
  apply add_le_add le_rfl
  rw [mul_pow, P.score_norm_eq hn]
  have hφ := P.rotation_norm_bound hn β A' hA' hcard η
  have hG : 0 ≤ P.scoreSquare β A η := integral_nonneg fun _ => sq_nonneg _
  nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hφ hG)
    (show 0 ≤ 2*((L : ℝ)^j)⁻¹ by positivity)]

/-- The integral of the conditional score square is its original Gibbs expectation. -/
theorem scoreSquare_average (hn : 0 < n) (β : ℝ) (A : Fin n × Fin n)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hμ : μ.bind (condUpdate β P.X) = μ) :
    Integrable (P.scoreSquare β A) μ ∧
    (∫ η, P.scoreSquare β A η ∂μ) =
      ∫ q, screenBoxScore β P.X (planeGen A.1 A.2) P.f q ^ 2 ∂μ := by
  have hc := (box_score_continuous β P.X (planeGen A.1 A.2) P.f).pow 2
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hi : Integrable (fun q => screenBoxScore β P.X (planeGen A.1 A.2) P.f q^2) μ :=
    Integrable.of_bound hc.aestronglyMeasurable B (.of_forall fun q => hB q (Set.mem_univ _))
  exact (CondLawFubini.proof n t w hn β μ P.I
    (gibbs_subset hn β Finset.sdiff_subset μ hμ) ℝ _ hi).2

/-- Sum the scale-product bounds and absorb the microscopic remainder at scale one. -/
theorem budget_average (hn : 0 < n) {β K : ℝ} (hβ : 0 < β) (hK : 0 < K)
    {L J j : ℕ} (hL : 2 ≤ L) (_hj : j ≤ J)
    (hβb : β ≤ K * screenLog (L^J : ℕ) 1)
    (A A' : Fin n × Fin n)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hμ : μ.bind (condUpdate β P.X) = μ)
    (M C₀ C₁ Clog : ℝ) (hM : 1 ≤ M) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hlog : 0 < Clog) (hd : 0 ≤ P.d)
    (hscale : ∀ m ≤ j, Integrable (P.scaleProduct β A A' L j m) μ ∧
      (∫ η, P.scaleProduct β A A' L j m η ∂μ) ≤
        C₀ * M * P.d * P.D.card / β * screenLog (L^J : ℕ) ((L : ℝ)^(j-m))^2)
    (hvar : ∫ q, screenBoxScore β P.X (planeGen A.1 A.2) P.f q^2 ∂μ ≤ β*C₁*P.d)
    (hsum : ∑ m ∈ Finset.range (j+1), ((L : ℝ)^m)⁻¹ *
        screenLog (L^J : ℕ) ((L : ℝ)^(j-m))^2 ≤ Clog *
          screenLog (L^J : ℕ) ((L : ℝ)^j)^2) :
    Integrable (P.budget β A A' L j) μ ∧
      (∫ η, P.budget β A A' L j η ∂μ) ≤
        (16*(1+(L : ℝ))^2*C₀ + 50*n*C₁*K^2) * Clog *
          M * screenLog (L^J : ℕ) ((L : ℝ)^j)^2 / β * (P.D.card * P.d) := by
  let w (m : ℕ) := ((L : ℝ)^m)⁻¹
  let b (m : ℕ) := screenLog (L^J : ℕ) ((L : ℝ)^(j-m))
  let bj := screenLog (L^J : ℕ) ((L : ℝ)^j)
  let R := Finset.range (j+1)
  let co := M * P.d * P.D.card / β
  have hco : 0 ≤ co := by dsimp [co]; positivity
  have hw (m : ℕ) : 0 ≤ w m := by dsimp [w]; positivity
  have hi (m : ℕ) (hm : m ∈ R) : Integrable (P.scaleProduct β A A' L j m) μ :=
    (hscale m (by simpa [R] using hm)).1
  have hsum' := P.scoreSquare_average hn β A μ hμ
  have hi₁ : Integrable (fun η => 16*(1+(L : ℝ))^2*∑ m ∈ R,
      w m * P.scaleProduct β A A' L j m η) μ :=
    (integrable_finsetSum _ (fun m hm => (hi m hm).const_mul _)).const_mul _
  have hi₂ : Integrable (fun η => 2*w j*(25*(n : ℝ)*P.D.card)*P.scoreSquare β A η) μ :=
    hsum'.1.const_mul _
  have hscalebd : (∑ m ∈ R, w m * ∫ η, P.scaleProduct β A A' L j m η ∂μ) ≤
      C₀ * co * (Clog * bj^2) := by
    calc
      _ ≤ ∑ m ∈ R, w m * (C₀*co*b m^2) := by
        apply Finset.sum_le_sum
        intro m hm
        apply mul_le_mul_of_nonneg_left _ (hw m)
        exact (hscale m (by simpa [R] using hm)).2.trans_eq (by dsimp [co,b]; ring)
      _ = C₀*co*∑ m ∈ R, w m*b m^2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
  have hlast : w j * b j^2 ≤ Clog*bj^2 := by
    refine (Finset.single_le_sum (f := fun m => w m*b m^2)
      (fun m _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans hsum
  have hbj : b j = screenLog (L^J : ℕ) 1 := by simp [b]
  have hb : 0 ≤ b j := by rw [hbj]; unfold screenLog; positivity
  have hβ' : β ≤ K*b j := by rwa [hbj]
  have hβsq : β ≤ K^2 * b j^2 / β := by
    rw [le_div_iff₀ hβ]
    nlinarith [pow_le_pow_left₀ hβ.le hβ' 2]
  have htail : w j * β ≤ K^2 * (Clog*bj^2) / β := by
    calc
      _ ≤ w j * (K^2*b j^2/β) := mul_le_mul_of_nonneg_left hβsq (hw j)
      _ = K^2*(w j*b j^2)/β := by ring
      _ ≤ _ := by gcongr
  have htail' : 2*w j*(25*(n : ℝ)*P.D.card)*(∫ η, P.scoreSquare β A η ∂μ) ≤
      50*n*C₁*K^2*Clog*bj^2*co := by
    rw [hsum'.2]
    calc
      _ ≤ 2*w j*(25*(n : ℝ)*P.D.card)*(β*C₁*P.d) :=
        mul_le_mul_of_nonneg_left hvar (by positivity)
      _ = (50*n*C₁*P.D.card*P.d)*(w j*β) := by ring
      _ ≤ (50*n*C₁*P.D.card*P.d)*(K^2*(Clog*bj^2)/β) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
      _ ≤ _ := by
        have he : (50*n*C₁*P.D.card*P.d)*(K^2*(Clog*bj^2)/β) =
            (50*n*C₁*K^2*Clog*bj^2)*(P.d*P.D.card/β) := by ring
        rw [he]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        dsimp [co]
        apply div_le_div_of_nonneg_right _ hβ.le
        nlinarith only [mul_nonneg (sub_nonneg.mpr hM) (mul_nonneg hd (Nat.cast_nonneg P.D.card))]
  refine ⟨hi₁.add hi₂, ?_⟩
  change (∫ η, (16*(1+(L : ℝ))^2*∑ m ∈ R,
      w m * P.scaleProduct β A A' L j m η) +
      2*w j*(25*(n : ℝ)*P.D.card)*P.scoreSquare β A η ∂μ) ≤ _
  rw [integral_add hi₁ hi₂, integral_const_mul, integral_finsetSum _
      (fun m hm => (hi m hm).const_mul _)]
  simp_rw [integral_const_mul]
  have h1 := mul_le_mul_of_nonneg_left hscalebd (show 0 ≤ 16*(1+(L : ℝ))^2 by positivity)
  exact (add_le_add h1 htail').trans_eq (by dsimp [co,bj]; ring)

end TileData

end SigmaModel.ScreenPairScore
