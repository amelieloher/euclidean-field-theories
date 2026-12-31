module

public import SigmaModel.Proofs.Mass.TestScore.Annuli
public import SigmaModel.Proofs.Mass.TestScore.Score

/-! MassTestScoreEnergy, L6308–L6317. -/

public section

open MeasureTheory
open scoped InnerProductSpace
namespace SigmaModel

open Bg FormCalc MassTestScore ScreenPairScore ScreenGridScore ScreenHoleLabelEnergy

private theorem finish_energy {C K b D l : ℝ} {k : ℕ}
    (hC : 0 < C) (hK : 0 < K) (hb : 0 < b) (hD : 0 < D) (hl : 0 < l)
    (hk : 1 ≤ k) (hlog : (k : ℝ)*l/2 ≤ D) (L : ℕ) :
    (k+1 : ℝ) * (64*C*K*b*(L : ℝ)^2/D^2) ≤
      (512*C*K*(L : ℝ)^2/l^2) * (b/k) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkd : (0 : ℝ) < k := by linarith
  have hsq := pow_le_pow_left₀ (show 0 ≤ (k : ℝ)*l/2 by positivity) hlog 2
  calc
    _ ≤ (2*(k : ℝ)) * (64*C*K*b*(L : ℝ)^2/D^2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ (2*(k : ℝ)) * (64*C*K*b*(L : ℝ)^2/((k : ℝ)*l/2)^2) := by
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq) (by positivity)
    _ = _ := by field_simp; ring

/-- L6316: the score inverse has energy at most a constant times B_j/k. -/
theorem MassTestScoreEnergy.proof : MassTestScoreEnergy.Stmt := by
  classical
  intro n L hn hL K hK
  obtain ⟨C, hC, hball⟩ := ball_control n hn
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hl : 0 < Real.log L := Real.log_pos hL'
  refine ⟨512*C*K*(L : ℝ)^2/(Real.log L)^2, by positivity, ?_⟩
  intro β B j k R _ hβ hb hk h64 hR ht o a ha ell M X A E
  let μ := torusLaw β R R n
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  have he : 1 ≤ ell := Nat.pow_pos (by omega : 0 < L)
  have he' : (0 : ℝ) < ell := by exact_mod_cast he
  have hM : 64*ell ≤ M := Nat.mul_le_mul_right ell h64
  have hM' : (64 : ℝ)*ell ≤ M := by exact_mod_cast hM
  have hR' : 3 ≤ R := by omega
  let f := massRotationProfile o ell M
  let D := Real.log ((M : ℝ)/(8*ell))
  have hD : 0 < D := Real.log_pos ((lt_div_iff₀ (by positivity)).2 (by linarith))
  let V (η : Config (Site R R) n) :=
    screenRotation (condLaw β X η) β (fun _ : X => (ell : ℝ)) Finset.univ A
  let e (η : Config (Site R R) n) (x : X) :=
    (ell : ℝ)^2 * labelCost (fun _ => (ell : ℝ)/√β) (V η) x
  let G := screenBoxScore β X A f
  have hG : Continuous G := score_continuous β X A f
  have hE (η : Config (Site R R) n) :
      E η = screenScalarInverse β X η (fun _ => 1) G (fun _ => (ell : ℝ)) :=
    score_inverse_eq β ell X A f η
  have hmeas : Measurable E := (funext hE).symm ▸
    ScreenGridScore.scalar_inverse_measurable (by omega) β X hG _
  obtain ⟨U, hU, hu⟩ := ScreenHole.scalar_inverse_bound (by omega) β X
    (W := fun _ => 1) continuous_const hG (fun _ => zero_le_one) (fun _ => (ell : ℝ))
  have hint : Integrable E μ := Integrable.of_bound hmeas.aestronglyMeasurable U
    (.of_forall fun η => by rw [hE, Real.norm_of_nonneg (hu η).1]; exact (hu η).2)
  refine ⟨hint, ?_⟩
  obtain ⟨Q, hQ⟩ := box_tiles hL hR o
  have hlabel (x : X) : Integrable (fun η => e η x) μ := by
    have hh := (fibre_integrable FibreLabelsMeasurable.proof (by omega : 0 < n)
      (β := β) X (fun _ => 1) measurable_const (fun _ => le_rfl) zero_le_one
      (fun _ => (ell : ℝ)) Finset.univ Finset.univ A (plane_skew a) μ).2.2 x
    have heq (η : Config (Site R R) n) :
        labelCost (fun _ : X => (ell : ℝ)/√β)
          (screenRotation (screenWeightedLaw β X η (fun _ => 1)) β
            (fun _ => (ell : ℝ)) Finset.univ A) x =
        labelCost (fun _ => (ell : ℝ)/√β) (V η) x :=
      congrArg (fun ν : Measure (Config X n) => labelCost (fun _ => (ell : ℝ)/√β)
        (screenRotation ν β (fun _ => (ell : ℝ)) Finset.univ A) x) (weighted_one β X η)
    simpa only [heq, e] using hh.const_mul ((ell : ℝ)^2)
  let c (i : ℕ) := 4*(4/((L^i*ell : ℕ)*D))^2
  let P (i : ℕ) (η : Config (Site R R) n) :=
    ∑ x : X, if x.val ∈ screenBall X o (L^(i+1)*ell : ℕ) then e η x else 0
  have hP (i : ℕ) : Integrable (P i) μ := by
    apply integrable_finsetSum
    intro x _
    by_cases hx : x.val ∈ screenBall X o (L^(i+1)*ell : ℕ)
    · simpa only [ite_eq_left hx] using hlabel x
    · simp only [ite_eq_right hx]
      exact integrable_const 0
  have hpoint (η : Config (Site R R) n) :
      E η ≤ ∑ i ∈ Finset.range (k+1), c i * P i η := by
    rw [hE]
    refine (scalar_le_label hn hβ he' X f (boundary_zero he hM hR o) a η).trans ?_
    exact profile_energy_sum hL he h64 hR o (e η)
      (fun x => mul_nonneg (sq_nonneg _) (label_nonneg _ _ x))
  have hsum := integral_mono hint
    (integrable_finsetSum _ fun i _ => (hP i).const_mul (c i)) hpoint
  rw [integral_finsetSum _ (fun i _ => (hP i).const_mul (c i))] at hsum
  refine hsum.trans ?_
  have hsingle (i : ℕ) :
      (∫ η, c i * P i η ∂μ) ≤ 64*C*K*B j*(L : ℝ)^2/D^2 := by
    have hr : ell ≤ L^(i+1)*ell := by
      exact Nat.le_mul_of_pos_left ell (Nat.pow_pos (by omega))
    have h := hball L j R β K B hL hβ hb hK hR' ht X Q hQ a ha o (L^(i+1)*ell : ℕ)
      (show (ell : ℝ) ≤ (L^(i+1)*ell : ℕ) by exact_mod_cast hr)
    change (ell : ℝ)^2 * (∫ η, ∑ x : X,
      if x.val ∈ screenBall X o (L^(i+1)*ell : ℕ) then
        labelCost (fun _ => (ell : ℝ)/√β) (V η) x else 0 ∂μ) ≤ _ at h
    have hp : (∫ η, P i η ∂μ) ≤ C*K*B j*((L^(i+1)*ell : ℕ) : ℝ)^2 := by
      have heq : P i = fun η => (ell : ℝ)^2 * ∑ x : X,
          if x.val ∈ screenBall X o (L^(i+1)*ell : ℕ) then
            labelCost (fun _ => (ell : ℝ)/√β) (V η) x else 0 := by
        funext η
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        dsimp [P, e]
        split <;> simp
      rw [heq, integral_const_mul]
      exact h
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hp (by dsimp [c]; positivity)).trans_eq ?_
    dsimp [c]
    push_cast
    rw [pow_succ]
    field_simp
    ring
  calc
    _ ≤ ∑ _ ∈ Finset.range (k+1), 64*C*K*B j*(L : ℝ)^2/D^2 :=
      Finset.sum_le_sum fun i _ => hsingle i
    _ = (k+1 : ℝ) * (64*C*K*B j*(L : ℝ)^2/D^2) := by simp
    _ ≤ _ := finish_energy hC hK hb hD hl hk (log_scale_lower hL he h64) L

end SigmaModel
