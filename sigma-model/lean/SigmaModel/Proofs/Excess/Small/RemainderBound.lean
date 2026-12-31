module

public import SigmaModel.Statements.Excess.Count

/-! `CountRemainderBound.Stmt`, L7231–L7236.
-/

public section

namespace SigmaModel

theorem CountRemainderBound.proof : CountRemainderBound.Stmt := by
  intro s₀ C A δ hs hC hA _ hδ1
  let q : ℝ := (1 / 2 : ℝ) ^ (1 - δ)
  have hq : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hq0 : 0 < q := by positivity
  let B₁ : ℝ := max (8 * C * s₀ ^ 2 / (2 * s₀) ^ (1 - δ)) (2 * A * q / (1 - q))
  have hB₁ : 0 < B₁ := lt_max_of_lt_left (by positivity)
  refine ⟨A + B₁, by positivity, ?_⟩
  intro U h g G hG hS hu X₀ Y₀ hX₀ hXY₀
  obtain ⟨harea, -, -, -, hpt⟩ := hS
  have symm (X Y : ℝ) (hX : s₀ < X) (hY : s₀ < Y) :
      countResidual s₀ G X Y = countResidual s₀ G Y X := by
    unfold countResidual; rw [(hG.1 X hX Y hY).2.1]; ring
  have anti (Y X X' : ℝ) (hY : s₀ < Y) (hX : s₀ < X) (h : X ≤ X') :
      countRemainder s₀ G X' Y ≤ countRemainder s₀ G X Y :=
    (hpt Y hY).2.2.2.1 hX (hX.trans_le h) h
  have hVres (X Y : ℝ) (hX : s₀ < X) (hY : s₀ < Y) :
      countRemainder s₀ G X Y ≤ countResidual s₀ G X Y := by
    unfold countRemainder
    have := mul_nonneg (hs.trans hX).le (hpt Y hY).1
    linarith
  have split (X Y : ℝ) : countResidual s₀ G X Y =
      X * countSlope s₀ G Y + countRemainder s₀ G X Y := by unfold countRemainder; ring
  have pw (X : ℝ) (hX : 0 < X) : X * X ^ (-δ) = X ^ (1 - δ) := by
    rw [sub_eq_add_neg, Real.rpow_add hX, Real.rpow_one]
  have hhalf (X : ℝ) (hX : 0 < X) : (X / 2) ^ (1 - δ) = q * X ^ (1 - δ) := by
    rw [div_eq_mul_one_div, mul_comm, Real.mul_rpow (by norm_num) hX.le]
  -- Transfer the bound at width X / 2 to width X.
  have step (X : ℝ) (hX : 4 * s₀ ≤ X)
      (hh : countRemainder s₀ G X (X / 2) ≤ B₁ * (X / 2) ^ (1 - δ)) :
      countRemainder s₀ G (X / 2) X ≤ B₁ * X ^ (1 - δ) := by
    have hXpos : 0 < X := by linarith
    have h1 := hVres (X / 2) X (by linarith) (by linarith)
    rw [symm _ _ (by linarith) (by linarith), split] at h1
    have h2 := mul_le_mul_of_nonneg_left (hu (X / 2) (by linarith)) hXpos.le
    have h3 : X * (A * (X / 2) ^ (-δ)) = 2 * A * q * X ^ (1 - δ) := by
      have := pw (X / 2) (by linarith)
      rw [hhalf X hXpos] at this
      calc _ = 2 * A * (X / 2 * (X / 2) ^ (-δ)) := by ring
        _ = _ := by rw [this]; ring
    have h4 : 2 * A * q ≤ B₁ * (1 - q) := (div_le_iff₀ (by linarith)).1 (le_max_right _ _)
    have h5 := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hXpos.le (1 - δ))
    rw [hhalf X hXpos] at hh
    nlinarith
  have main : ∀ j : ℕ, ∀ X : ℝ, 2 * s₀ ≤ X → X < 2 ^ j * (4 * s₀) →
      countRemainder s₀ G (2 * X) X ≤ B₁ * X ^ (1 - δ) := by
    intro j
    induction j with
    | zero =>
      intro X hX hX'
      have h1 := (anti X (2 * s₀) (2 * X) (by linarith) (by linarith) (by linarith)).trans
        (hVres (2 * s₀) X (by linarith) (by linarith))
      have h2 : countResidual s₀ G (2 * s₀) X ≤ 8 * C * s₀ ^ 2 := by
        unfold countResidual
        have h3 := (hG.1 (2 * s₀) (by linarith) X (by linarith)).2.2.2
        have h4 : 0 ≤ countArea s₀ G * (2 * s₀) * X :=
          mul_nonneg (mul_nonneg harea (by linarith)) (by linarith)
        have h5 := mul_le_mul_of_nonneg_left (show X ≤ 4 * s₀ by linarith)
          (show 0 ≤ C * (2 * s₀) by positivity)
        nlinarith
      have h6 : 8 * C * s₀ ^ 2 ≤ B₁ * (2 * s₀) ^ (1 - δ) :=
        (div_le_iff₀ (by positivity)).1 (le_max_left _ _)
      exact h1.trans (h2.trans (h6.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hX (by linarith)) hB₁.le)))
    | succ j ih =>
      intro X hX hX'
      by_cases hc : 4 * s₀ ≤ X
      · have hi := ih (X / 2) (by linarith) (by rw [pow_succ] at hX'; linarith)
        rw [show 2 * (X / 2) = X by ring] at hi
        exact (anti X (X / 2) (2 * X) (by linarith) (by linarith) (by linarith)).trans
          (step X hc hi)
      · refine ih X hX ((lt_of_not_ge hc).trans_le ?_)
        exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
  have hXpos : 0 < X₀ := by linarith
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (X₀ / (4 * s₀)) (show (1 : ℝ) < 2 by norm_num)
  have hj' : X₀ < 2 ^ j * (4 * s₀) := (div_lt_iff₀ (by linarith)).1 hj
  have hi := main j (X₀ / 2) (by linarith) (by linarith)
  rw [show 2 * (X₀ / 2) = X₀ by ring] at hi
  have hlast := step X₀ hX₀ hi
  have h1 := hVres X₀ Y₀ (by linarith) (by linarith)
  rw [symm _ _ (by linarith) (by linarith), split] at h1
  have h2 := mul_le_mul_of_nonneg_left (hu X₀ (by linarith)) (show 0 ≤ Y₀ by linarith)
  have h3 := anti X₀ (X₀ / 2) Y₀ (by linarith) (by linarith) (by linarith)
  have h4 : B₁ * X₀ ^ (1 - δ) ≤ B₁ * (Y₀ * X₀ ^ (-δ)) := by
    rw [← pw X₀ hXpos]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hXY₀
      (Real.rpow_nonneg hXpos.le _)) hB₁.le
  nlinarith

end SigmaModel
