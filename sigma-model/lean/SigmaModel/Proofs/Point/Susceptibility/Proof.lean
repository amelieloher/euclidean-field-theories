module

public import SigmaModel.Statements.Point.Tail
public import SigmaModel.Proofs.Point.Positive.Proof
public import SigmaModel.Proofs.Point.Susceptibility.Radial
public import SigmaModel.Proofs.Point.Susceptibility.Square
public import SigmaModel.Proofs.Point.Susceptibility.Scales

/-! # PointSusceptibility, t.point/ii (L7850–L7854).

Use the positive correlation, the relative law inside a fixed fraction of the
weak scale and the exponential tail outside. A square inside the ball gives
the lower bound; a weighted geometric profile gives the upper bound.
-/

public section

open Real MeasureTheory

namespace SigmaModel

namespace PointSusceptibilityTools

private theorem exponent_pos {n l : ℕ} (hn : 3 ≤ n) (hl : 1 ≤ l) :
    0 < harmonicExponent n l := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  unfold harmonicExponent
  exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)

private theorem relative_zero {R n l : ℕ} {β A B₀ B : ℝ}
    (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ]
    (hμ : PointRelativeLaw μ l β A B₀) (hp : 0 < harmonicExponent n l)
    (hβ : 0 < β) (hB : 1 ≤ B) (hB₀ : B₀ ≤ B) (hA : A ≤ B / 2)
    (y : Site R R) (hrem : IsRemaining n β (max 1 (siteDist 0 y : ℝ)) B) :
    β ^ (-harmonicExponent n l) / 2 ≤ corrHarmonic μ l 0 0 y ∧
      corrHarmonic μ l 0 0 y ≤ 2 * B ^ harmonicExponent n l * β ^ (-harmonicExponent n l) := by
  have h := hμ 0 y 0 le_rfl B (by simpa using hrem) hB₀
  have hBp : 0 < B := by linarith
  let p := harmonicExponent n l
  let b := β ^ (-p)
  have hb : 0 < b := by positivity
  have he : (B / β) ^ p = B ^ p * b := by
    dsimp [b]
    rw [div_rpow hBp.le hβ.le, rpow_neg hβ.le, div_eq_mul_inv]
  change |corrHarmonic μ l 0 0 y - (B / β) ^ p| ≤ A / B * (B / β) ^ p at h
  rw [he] at h
  have hcoef : A / B ≤ 1 / 2 := (div_le_iff₀ hBp).mpr (by linarith)
  have habs := abs_le.mp (h.trans (mul_le_mul_of_nonneg_right hcoef
    (show 0 ≤ B ^ p * b by positivity)))
  have hpow : 1 ≤ B ^ p := one_le_rpow hB hp.le
  have hlow : b ≤ B ^ p * b := by simpa using mul_le_mul_of_nonneg_right hpow hb.le
  have hpos : 0 ≤ B ^ p * b := by positivity
  change b / 2 ≤ _ ∧ _ ≤ 2 * B ^ p * b
  constructor <;> linarith [habs.1, habs.2]

private theorem near_estimate {R n l : ℕ} {β A B₀ H ε K : ℝ}
    (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ]
    (hn : 3 ≤ n) (hp : 0 < harmonicExponent n l)
    (hβ : 1 ≤ β) (hH : 1 ≤ H) (hB₀ : B₀ ≤ H) (hA : 2 * A ≤ H)
    (hε : 0 < ε) (hεH : ε ≤ exp (-logLength n H)) (hεr : 1 ≤ ε * rBeta n β)
    (hK : 0 < K)
    (hpow : ∀ {β u B : ℝ}, IsRemaining n β u B → 1 ≤ B →
      B ^ harmonicExponent n l ≤ K * (rBeta n β / u))
    (hrel : PointRelativeLaw μ l β A B₀)
    (y : Site R R) (hy : (siteDist 0 y : ℝ) ≤ ε * rBeta n β) :
    β ^ (-harmonicExponent n l) / 2 ≤ corrHarmonic μ l 0 0 y ∧
      ((siteDist 0 y : ℝ) + 1) * corrHarmonic μ l 0 0 y ≤
        4 * K * β ^ (-harmonicExponent n l) * rBeta n β := by
  obtain ⟨B, hrem, hHB⟩ := remaining_at_weak_fraction hn hβ hH hε hεH
    (le_max_left 1 (siteDist 0 y : ℝ)) (max_le hεr hy)
  have hB : 1 ≤ B := hH.trans hHB
  obtain ⟨hlow, hupp⟩ := relative_zero μ hrel hp (by linarith) hB
    (hB₀.trans hHB) (by linarith) y hrem
  exact ⟨hlow, weighted_near_bound hK (by positivity) (exp_pos _) hupp (hpow hrem hB)⟩

end PointSusceptibilityTools

open PointSusceptibilityTools

theorem PointSusceptibility.proof_of (hTail : PointTail.Stmt) : PointSusceptibility.Stmt := by
  intro n hn a ha l hl A B₀ hB₀ hRelative
  have hp := exponent_pos hn hl
  let H := max 1 (max B₀ (2 * A))
  have hH : 1 ≤ H := le_max_left _ _
  have hHB : B₀ ≤ H := (le_max_left B₀ (2 * A)).trans (le_max_right _ _)
  have hHA : 2 * A ≤ H := (le_max_right B₀ (2 * A)).trans (le_max_right _ _)
  let ε := min (min 1 (a / 8)) (exp (-logLength n H))
  have hε : 0 < ε := lt_min (lt_min one_pos (by positivity)) (exp_pos _)
  have hεa : ε ≤ min 1 (a / 8) := min_le_left _ _
  have hεH : ε ≤ exp (-logLength n H) := min_le_right _ _
  have hε₁ : ε ≤ 1 := hεa.trans (min_le_left _ _)
  obtain ⟨k₀, C, βt, hk₀, hC, hβt, ht⟩ := hTail n hn a ε ha hε hεa l hl
  obtain ⟨K, hK, hpow⟩ := remaining_power_bound hn hp
  let k := k₀ / 2
  have hk : 0 < k := by dsimp [k]; positivity
  let β₀ := max βt (max 1 (((n : ℝ) - 2) / ε))
  have hβ₀ : 0 < β₀ := hβt.trans_le (le_max_left _ _)
  refine ⟨ε ^ 2 / 8, 4 * (4 * K * exp k + C * (1 + 1 / k)) * (1 + 1 / k),
    β₀, by positivity, hβ₀, ?_⟩
  intro β hβR R μ hprob hμ
  have hβ : 1 ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβR)
  have hβpos : 0 < β := by linarith
  let r := rBeta n β
  let b := β ^ (-harmonicExponent n l)
  let f := fun y : Site R R => corrHarmonic μ l 0 0 y
  have hb : 0 < b := by dsimp [b]; positivity
  have hεr : 1 ≤ ε * r := weak_scale_large hn hβ hε
    ((le_max_right _ _).trans ((le_max_right _ _).trans hβR))
  have hrp : 0 < r := exp_pos _
  have hr : 1 ≤ r := hεr.trans (by
    simpa using mul_le_mul_of_nonneg_right hε₁ hrp.le)
  have hrel := hRelative β R μ hμ
  have hpos : ∀ y, 0 ≤ f y := PointPositive.proof n hn a β ha hβpos l hl R μ hμ 0
  have hnear (y : Site R R) (hy : (siteDist 0 y : ℝ) ≤ ε * r) :=
    near_estimate μ hn hp hβ hH hHB hHA hε hεH hεr hK hpow hrel y hy
  have htail (y : Site R R) (hy : ε * r ≤ siteDist 0 y) :
      f y ≤ C * b * exp (-(2 * k * siteDist 0 y / r)) := by
    have hh := ht β ((le_max_left _ _).trans hβR) R μ hμ 0 y hy
    simpa only [show 2 * k = k₀ by dsimp [k]; ring] using hh
  obtain ⟨hs, hsum⟩ := combine_radial_bounds hr hε₁ hb hk hK hC f hpos
    (fun y hy => (hnear y hy).2) htail
  refine ⟨hs, ?_, hsum⟩
  have hR : R = 0 ∨ ε * r ≤ R := by
    cases hμ with
    | torus R h3 hR =>
      right
      have hea : ε ≤ a := by linarith [hεa.trans (min_le_right 1 (a / 8))]
      exact (mul_le_mul_of_nonneg_right hea hrp.le).trans hR
    | plane μ hμ => exact Or.inl rfl
  have hlow := ball_mass_lower (show 0 < ε * r by positivity) hR
    (show 0 ≤ b / 2 by positivity) hs hpos (fun y hy => (hnear y hy).1)
  convert hlow using 1
  ring

end SigmaModel
