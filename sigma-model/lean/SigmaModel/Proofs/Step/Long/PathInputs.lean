module

public import SigmaModel.Proofs.Step.Long.Prediction
public import SigmaModel.Proofs.Step.Long.Rotation

/-! First-order prediction costs in old rotation units for MovedLong (L1873–L1878).
Higher derivative and prediction-error factors are absorbed by the large-step scale. -/

public section

namespace SigmaModel.MovedLongAux

open scoped Matrix

/-- Parent and predictor positive derivatives in the old anchored weight. The parameter
D controls the radius of the output read set and the scale conditions absorb its powers. -/
theorem parent_prediction_paths (n : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
      (X : StepOn 𝕜 n G G') (x y : G) (Q : Finset G)
      (V : Config G' n) (m : ℕ) (A : Fin m → G' → Skew n) (D H ρ : ℝ),
      X.g.IsLawful → X.T.IsCoarse X.g X.T' → 0 < X.u → X.u ≤ X.u' → X.u' ≤ 2 * X.u →
      1 ≤ D → 1 ≤ H → 0 ≤ ρ → m ≤ 8 →
      1 + (X.T'.graphDist (X.T.blockOf X.g X.T' y) (X.T.blockOf X.g X.T' x) : ℝ) ≤ D * H →
      X.u' * D ^ 8 ≤ 1 → ρ * D ^ 56 ≤ X.u →
      (∀ k : ℕ, Summable fun Y => |X.ker.pred y Y| *
        (1 + (X.T'.graphDist Y (X.T.blockOf X.g X.T' y) : ℝ)) ^ k) →
      (∀ k ≤ 64, (∑' Y, |X.ker.pred y Y| *
        (1 + (X.T'.graphDist Y (X.T.blockOf X.g X.T' y) : ℝ)) ^ k) ≤ B) →
      PolynomialJetAt X.T' (X.T.blockOf X.g X.T' y) 8 X.u'
        (fun U => (X.predicted (⟨X.regionOf x Q, ∅, U, fun z => X.parent U z⟩) y : Amb n) -
          ∑' Y, X.ker.pred y Y • (U Y : Amb n)) V ρ →
      (∀ i Y v, ‖Matrix.toEuclideanLin (A i Y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        X.u' * (1 + (X.T'.graphDist Y (X.T.blockOf X.g X.T' x) : ℝ)) ^ 8 * ‖v‖) →
      let e := fun t => X.parent (rotateSpins A t V) y
      let p := fun t => X.predicted (⟨X.regionOf x Q, ∅, rotateSpins A t V,
        fun z => X.parent (rotateSpins A t V) z⟩) y
      let w := min 1 (X.u * (1 + (X.T.graphDist y x : ℝ)) ^ 8)
      (∀ j ≤ 8, 0 < j → ‖iteratedFDeriv ℝ j (fun t => (e t : Amb n)) 0‖ ≤ C * H ^ 64 * w) ∧
      (ContDiffAt ℝ 8 (fun t => (p t : Amb n)) 0 ∧
        ∀ j ≤ 8, 0 < j → ‖iteratedFDeriv ℝ j (fun t => (p t : Amb n)) 0‖ ≤ C * H ^ 64 * w) := by
  obtain ⟨C₀, hC₀, hspin⟩ := FarPrediction.rotated_spin_bound n 8
  obtain ⟨C₁, hC₁, hpred⟩ := predictor_derivatives n
  let C := (8 * C₀) ^ 8 + C₁ * B + 8 ^ 8 + 1
  have hC₀' := zero_le_one.trans hC₀
  have hC₁' := zero_le_one.trans hC₁
  have hC : 1 ≤ C := by
    dsimp [C]
    linarith [pow_nonneg (show 0 ≤ 8 * C₀ by positivity) 8,
      mul_nonneg hC₁' hB]
  refine ⟨(2 * 5 ^ 8) * C, one_le_mul_of_one_le_of_one_le (by norm_num) hC, ?_⟩
  intro 𝕜 G G' _ _ _ X x y Q V m A D H ρ hg hc hu huu' hu'u hD hH hρ hm hd hsmall herr
    hsum hrow hfar hA e p w
  let Y := X.T.blockOf X.g X.T' y
  let O := X.T.blockOf X.g X.T' x
  let d := 1 + (X.T'.graphDist Y O : ℝ)
  let T := X.u' * d ^ 8
  have hT₀ : 0 ≤ T := mul_nonneg (hu.trans_le huu').le (by dsimp [d]; positivity)
  have hd₀ : 0 ≤ d := by dsimp [d]; positivity
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  have hT : T ≤ H ^ 8 := by
    calc
      _ ≤ X.u' * (D * H) ^ 8 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd₀ hd _) (hu.trans_le huu').le
      _ = (X.u' * D ^ 8) * H ^ 8 := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hsmall
  have hwT : T ≤ (2 * 5 ^ 8) * H ^ 8 * w := by
    have hdist := block_dist_le hg hc y x
    have hside : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
    have hdiv := div_le_self (Nat.cast_nonneg (α := ℝ) (X.T.graphDist y x)) hside
    have hdd : d ≤ 5 * (1 + (X.T.graphDist y x : ℝ)) := by
      dsimp [d, Y, O]
      linarith
    have hT' : T ≤ (2 * 5 ^ 8) * (X.u * (1 + (X.T.graphDist y x : ℝ)) ^ 8) := by
      calc
        _ ≤ (2 * X.u) * (5 * (1 + (X.T.graphDist y x : ℝ))) ^ 8 := by
          exact mul_le_mul hu'u (pow_le_pow_left₀ hd₀ hdd _) (by positivity) (by positivity)
        _ = _ := by rw [mul_pow]; ring
    dsimp [w]
    rw [mul_min_of_nonneg _ _ (by positivity)]
    apply le_min
    · calc
        _ ≤ H ^ 8 := hT
        _ ≤ (2 * 5 ^ 8) * H ^ 8 * 1 := by
          rw [mul_one]
          exact le_mul_of_one_le_left (by positivity) (by norm_num)
    · refine hT'.trans ?_
      have hHp : 1 ≤ H ^ 8 := one_le_pow₀ hH
      nlinarith only [mul_le_mul_of_nonneg_right hHp
        (show 0 ≤ (2 * 5 ^ 8) * (X.u * (1 + (X.T.graphDist y x : ℝ)) ^ 8) by positivity)]
  have hpT (j : ℕ) (hj : j ≤ 8) (hj₀ : 0 < j) :
      T ^ j ≤ T * H ^ 56 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj₀)
    rw [hk, pow_succ']
    refine mul_le_mul_of_nonneg_left ?_ hT₀
    exact (pow_le_pow_left₀ hT₀ hT k).trans
      (by rw [← pow_mul]; exact pow_le_pow_right₀ hH (by omega))
  have hρT (j : ℕ) (hj : j ≤ 8) (hj₀ : 0 < j) :
      (m * d ^ 8) ^ j * ρ ≤ 8 ^ 8 * (T * H ^ 56) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj₀)
    have hm' : (m : ℝ) ≤ 8 := by exact_mod_cast hm
    have hm8 : (m : ℝ) ^ j ≤ 8 ^ 8 :=
      (pow_le_pow_left₀ (by positivity) hm' _).trans (pow_le_pow_right₀ (by norm_num) hj)
    have hd8 : (d ^ 8) ^ k ≤ D ^ 56 * H ^ 56 := by
      calc
        _ ≤ ((D * H) ^ 8) ^ k :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hd₀ hd _) _
        _ = D ^ (8 * k) * H ^ (8 * k) := by rw [← pow_mul, mul_pow]
        _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hD (by omega))
          (pow_le_pow_right₀ hH (by omega)) (by positivity) (by positivity)
    rw [mul_pow, show (d ^ 8) ^ j = d ^ 8 * (d ^ 8) ^ k by rw [hk, pow_succ']]
    calc
      _ ≤ 8 ^ 8 * (d ^ 8 * (D ^ 56 * H ^ 56)) * ρ := by gcongr
      _ = 8 ^ 8 * (ρ * D ^ 56) * d ^ 8 * H ^ 56 := by ring
      _ ≤ 8 ^ 8 * X.u' * d ^ 8 * H ^ 56 := by
        gcongr
        exact herr.trans huu'
      _ = _ := by dsimp [T]; ring
  have he0 (j : ℕ) (hj : j ≤ 8) (hj₀ : 0 < j) :
      ‖iteratedFDeriv ℝ j (fun t => (e t : Amb n)) 0‖ ≤ (8 * C₀) ^ 8 * (T * H ^ 56) := by
    have hs := (hspin A V Y).2 T hT₀ (fun i v => hA i Y v) 0 j hj
    refine hs.trans ?_
    rw [mul_pow]
    have hm' : (m : ℝ) ≤ 8 := by exact_mod_cast hm
    have hh : C₀ * (m : ℝ) ≤ 8 * C₀ := by
      nlinarith [mul_le_mul_of_nonneg_left hm' (zero_le_one.trans hC₀)]
    exact mul_le_mul ((pow_le_pow_left₀ (by positivity) hh _).trans
      (pow_le_pow_right₀ (by linarith) hj)) (hpT j hj hj₀) (by positivity) (by positivity)
  have hl := hpred X.T' (X.ker.pred y) O Y X.u' B m A V
    (hu.trans_le huu').le hm hB hsum hrow hA
  have herr' := polynomial_operator X.T' Y O (hu.trans_le huu').le hfar A hA
  let P := fun t => ∑' Y, X.ker.pred y Y • (rotateSpins A t V Y : Amb n)
  let E := fun t => (p t : Amb n) - P t
  have heq : (fun t => (p t : Amb n)) = E + P := by funext t; simp [E, P]
  have hps : ContDiffAt ℝ 8 (fun t => (p t : Amb n)) 0 := by
    rw [heq]
    exact herr'.1.add hl.1.contDiffAt
  have hp0 (j : ℕ) (hj : j ≤ 8) (hj₀ : 0 < j) :
      ‖iteratedFDeriv ℝ j (fun t => (p t : Amb n)) 0‖ ≤
        (C₁ * B + 8 ^ 8) * (T * H ^ 56) := by
    rw [heq, iteratedFDeriv_add_apply (herr'.1.of_le (by exact_mod_cast hj))
      (hl.1.contDiffAt.of_le (by exact_mod_cast hj))]
    refine (norm_add_le _ _).trans ?_
    have h₁ := (hl.2 j hj).trans (mul_le_mul_of_nonneg_left (hpT j hj hj₀) (by positivity))
    have h₂ := (herr'.2 j hj).trans (hρT j hj hj₀)
    exact (add_le_add h₂ h₁).trans_eq (by ring)
  have hload : T * H ^ 56 ≤ (2 * 5 ^ 8) * H ^ 64 * w := by
    refine (mul_le_mul_of_nonneg_right hwT (by positivity)).trans_eq ?_
    ring
  refine ⟨fun j hj hj₀ => (he0 j hj hj₀).trans ?_, ⟨hps, fun j hj hj₀ =>
    (hp0 j hj hj₀).trans ?_⟩⟩
  all_goals
    calc
      _ ≤ C * ((2 * 5 ^ 8) * H ^ 64 * w) := by
        apply mul_le_mul _ hload (by positivity)
        · dsimp [C]
          positivity
        · dsimp [C]
          linarith [pow_nonneg (show 0 ≤ 8 * C₀ by positivity) 8,
            mul_nonneg hC₁' hB]
      _ = _ := by ring

end SigmaModel.MovedLongAux

