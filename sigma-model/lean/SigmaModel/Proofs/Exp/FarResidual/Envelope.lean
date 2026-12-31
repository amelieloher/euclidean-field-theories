module

public import SigmaModel.Proofs.Exp.FarResidual.Pointwise

/-!
# Uniform residual envelope (FarResidual, L1347 and L1395)
-/

public section

namespace SigmaModel.FarResidual

/-- One common constant absorbs the finite products of row budgets. -/
def residualConstant (J : ℝ) : ℝ :=
  let Q := 1 + 128 * J * (2 + 3 * J) + 64 * (1 + J) + 96
  let C₁ := J * 131072 * 2 * J * (J + 1) * Q ^ 2
  let C₂ := J ^ 2 * Q + J * Q
  let C₃ := 131072 * (1 + J) * Q ^ 2
  1 + J * ((1 + 65536 * (2 : ℝ) ^ 2) * (C₁ + C₂) + C₃) + Q

theorem residualEnvelope_le (X : StepData) {H P K ε η J t : ℝ}
    (hJ : 1 ≤ J) (hH : 0 ≤ H) (hHJ : H ≤ J) (hP : 0 ≤ P) (hPJ : P ≤ J)
    (hK : 0 ≤ K) (hKJ : K ≤ J) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hε' : ε ≤ J * t) (hη' : η ≤ J * t)
    (hu : 0 ≤ X.u) (hu' : X.u ≤ 1) (hw : 0 ≤ X.u') (hw' : X.u' ≤ 2 * X.u)
    (hZ : 1 + (X.M : ℝ) ≤ X.big) (hZ' : 1 ≤ X.big) :
    residualEnvelope X H P K ε η ≤ residualConstant J * X.big ^ 2 * (X.u ^ 2 + t) := by
  let Z := X.big
  let u := X.u
  let Q := 1 + 128 * J * (2 + 3 * J) + 64 * (1 + J) + 96
  let C₁ := J * 131072 * 2 * J * (J + 1) * Q ^ 2
  let C₂ := J ^ 2 * Q + J * Q
  let C₃ := 131072 * (1 + J) * Q ^ 2
  let b := (1 + P) * (32 * (1 + (X.M : ℝ)) * X.u')
  let d := 48 * (1 + (X.M : ℝ)) * X.u'
  let l := sourceEnvelope X H P ε
  have hJ' : 0 ≤ J := by linarith
  have hq : 0 ≤ Q := by dsimp [Q]; positivity
  have hz : 0 ≤ Z := by dsimp [Z]; linarith
  have hb₀ : 32 * (1 + (X.M : ℝ)) * X.u' ≤ 64 * Z * u := by
    dsimp [Z,u]
    calc
      _ ≤ 32 * X.big * (2 * X.u) := by gcongr
      _ = _ := by ring
  have hbd : 0 ≤ b := by dsimp [b]; positivity
  have hd₀ : 0 ≤ d := by dsimp [d]; positivity
  have hl₀ : 0 ≤ l := by dsimp [l,sourceEnvelope]; positivity
  have hb : b ≤ Q * Z * u := by
    calc
      b ≤ (1 + J) * (64 * Z * u) := by dsimp [b]; gcongr
      _ = (64 * (1 + J)) * Z * u := by ring
      _ ≤ _ := by
        have hq' : 64 * (1 + J) ≤ Q := by dsimp [Q]; nlinarith
        gcongr
  have hd : d ≤ Q * Z * u := by
    calc
      d ≤ 48 * Z * (2 * u) := by dsimp [d,Z,u]; gcongr
      _ = 96 * Z * u := by ring
      _ ≤ _ := by
        have hq' : 96 ≤ Q := by
          dsimp [Q]
          exact le_add_of_nonneg_left (by positivity)
        gcongr
  have hlε : l ≤ ε * (128 * (2 + 3 * J)) * Z * u := by
    dsimp [l, sourceEnvelope]
    calc
      _ ≤ ε * (2 * (2 + 3 * J)) * (64 * Z * u) := by
        have hcoef : 2 + 2 * H + P ≤ 2 + 3 * J := by linarith
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hcoef (by norm_num)) hε) hb₀
          (by positivity) (by positivity)
      _ = _ := by ring
  have heJ : ε ≤ J := hε'.trans (by nlinarith)
  have hq' : 128 * J * (2 + 3 * J) ≤ Q := by dsimp [Q]; nlinarith
  have hlu : l ≤ Q * Z * u := by
    refine hlε.trans ?_
    calc
      _ ≤ J * (128 * (2 + 3 * J)) * Z * u := by gcongr
      _ = (128 * J * (2 + 3 * J)) * Z * u := by ring
      _ ≤ _ := by gcongr
  have hlt : l ≤ Q * Z * t := by
    refine hlε.trans ?_
    calc
      _ ≤ (J * t) * (128 * (2 + 3 * J)) * Z * 1 := by gcongr
      _ = (128 * J * (2 + 3 * J)) * Z * t := by ring
      _ ≤ _ := by gcongr
  have hproj : K * (131072 * 2 * (H * (H * b + l)) * d) ≤ C₁ * Z ^ 2 * u ^ 2 := by
    calc
      _ ≤ J * (131072 * 2 * (J * (J * (Q * Z * u) + Q * Z * u)) * (Q * Z * u)) := by gcongr
      _ = _ := by dsimp [C₁]; ring
  have htail : K * (H * l) + η * b ≤ C₂ * Z * t := by
    calc
      _ ≤ J * (J * (Q * Z * t)) + (J * t) * (Q * Z * 1) := by
        have hb' := hb.trans (mul_le_mul_of_nonneg_left hu' (mul_nonneg hq hz))
        exact add_le_add (mul_le_mul hKJ (mul_le_mul hHJ hlt hl₀ hJ')
          (by positivity) hJ') (mul_le_mul hη' hb' hbd (by positivity))
      _ = _ := by dsimp [C₂]; ring
  have hrad : 512 * ((1 + P) * (256 * d ^ 2)) ≤ C₃ * Z ^ 2 * u ^ 2 := by
    calc
      _ ≤ 512 * ((1 + J) * (256 * (Q * Z * u) ^ 2)) := by gcongr
      _ = _ := by dsimp [C₃]; ring
  have hz2 : Z ≤ Z ^ 2 := by dsimp [Z]; nlinarith
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  have hZt : Z * t ≤ Z ^ 2 * (u ^ 2 + t) := by gcongr; linarith
  have hZu : Z ^ 2 * u ^ 2 ≤ Z ^ 2 * (u ^ 2 + t) := by gcongr; linarith
  change H * ((1 + 65536 * (2 : ℝ) ^ 2) *
      (K * (131072 * 2 * (H * (H * b + l)) * d) + (K * (H * l) + η * b)) +
        512 * ((1 + P) * (256 * d ^ 2))) + l ≤ _
  calc
    _ ≤ J * ((1 + 65536 * (2 : ℝ) ^ 2) *
        (C₁ * (Z ^ 2 * (u ^ 2 + t)) + C₂ * (Z ^ 2 * (u ^ 2 + t))) +
        C₃ * (Z ^ 2 * (u ^ 2 + t))) + Q * (Z ^ 2 * (u ^ 2 + t)) := by
      have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
      have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
      have hC₃ : 0 ≤ C₃ := by dsimp [C₃]; positivity
      have hproj' : K * (131072 * 2 * (H * (H * b + l)) * d) ≤
          C₁ * (Z ^ 2 * (u ^ 2 + t)) :=
        hproj.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hZu hC₁)
      have htail' : K * (H * l) + η * b ≤ C₂ * (Z ^ 2 * (u ^ 2 + t)) :=
        htail.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hZt hC₂)
      have hrad' : 512 * ((1 + P) * (256 * d ^ 2)) ≤ C₃ * (Z ^ 2 * (u ^ 2 + t)) :=
        hrad.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hZu hC₃)
      have hl' : l ≤ Q * (Z ^ 2 * (u ^ 2 + t)) :=
        hlt.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hZt hq)
      refine add_le_add (mul_le_mul hHJ ?_ (by positivity) hJ') hl'
      exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hproj' htail') (by positivity)) hrad'
    _ ≤ _ := by
      change _ ≤ (1 + J * ((1 + 65536 * (2 : ℝ) ^ 2) * (C₁ + C₂) + C₃) + Q) *
        Z ^ 2 * (u ^ 2 + t)
      calc
        _ = (J * ((1 + 65536 * (2 : ℝ) ^ 2) * (C₁ + C₂) + C₃) + Q) *
            Z ^ 2 * (u ^ 2 + t) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg Z)) (add_nonneg hu2 ht)

end SigmaModel.FarResidual
