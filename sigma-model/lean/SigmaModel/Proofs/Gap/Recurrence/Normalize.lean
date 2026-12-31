module

public import SigmaModel.Statements.Gap.Summation

/-!
# `GapNormalizeHigher`: the normalized higher-component recurrence, P2:L6256–6260.
The costs are divided by the gradient products `G i`. The comparison of consecutive
products in `GapScaleControl` and the bounded clock increments give `G i ≤ C G (i+1)`,
so that the removal loss is a relative loss `C exp (-c b i)`.
-/

public section

namespace SigmaModel

/-- Consecutive gradient products are comparable from above, uniformly in the level. -/
private theorem GapNormalizeHigher.product_le {n L J : ℕ} {B D H β : ℝ} {b G : ℕ → ℝ}
    (hscale : GapScaleControl n L J B H β b G) (hL : 1 ≤ L) (hB : 0 < B) (hD : 0 ≤ D)
    (hH : 1 ≤ H) {i : ℕ} (hi : i < J) (hinc : |b (i+1)-b i| ≤ D) :
    G i ≤ B*(1+D)*G (i+1) := by
  obtain ⟨-, -, -, -, hlevel, hratio⟩ := hscale
  obtain ⟨hbi, hGi, -⟩ := hlevel i hi.le
  obtain ⟨hbs, hGs, -⟩ := hlevel (i+1) hi
  have hbi₀ : 0 < b i := by linarith
  have hbs₁ : 1 ≤ b (i+1) := by linarith
  have hlow := (hratio i (i+1) (Nat.le_succ i) hi).1
  rw [show 2*(i+1-i) = 2 by omega, div_le_div_iff₀ hB hGi] at hlow
  have hLsq : (1:ℝ) ≤ (L:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hL)
  have hquot : b (i+1)/b i ≤ (L:ℝ)^2*(b (i+1)/b i) :=
    le_mul_of_one_le_left (div_nonneg (by linarith) hbi₀.le) hLsq
  have hmain : b (i+1)*G i ≤ G (i+1)*B*b i := by
    have h := (mul_le_mul_of_nonneg_right hquot hGi.le).trans hlow
    rwa [div_mul_eq_mul_div, div_le_iff₀ hbi₀] at h
  have hclock : b i ≤ (1+D)*b (i+1) := by
    have h₁ := (abs_le.mp hinc).1
    have h₂ := mul_le_mul_of_nonneg_left hbs₁ hD
    linarith
  have hfinal : b (i+1)*G i ≤ b (i+1)*(B*(1+D)*G (i+1)) := by
    refine hmain.trans ?_
    calc
      G (i+1)*B*b i ≤ G (i+1)*B*((1+D)*b (i+1)) :=
        mul_le_mul_of_nonneg_left hclock (mul_nonneg hGs.le hB.le)
      _ = b (i+1)*(B*(1+D)*G (i+1)) := by ring
  exact le_of_mul_le_mul_left hfinal (by linarith)

/-- P2:L6256–6260. The normalized costs `P i / G i` satisfy a recurrence with
exponentially small relative losses. -/
theorem GapNormalizeHigher.proof : GapNormalizeHigher.Stmt := by
  intro n L _ hL B D c hB hD _
  have hB₀ : 0 < B := by linarith
  have hBB' : B ≤ B*B*(B*(1+D)) := by
    have h₁ : 1 ≤ B*(1+D) := one_le_mul_of_one_le_of_one_le hB (by linarith)
    exact (le_mul_of_one_le_right hB₀.le hB).trans
      (le_mul_of_one_le_right (mul_nonneg hB₀.le hB₀.le) h₁)
  refine ⟨B*B*(B*(1+D)), hB.trans hBB', ?_⟩
  intro H hH β _ J b G hscale hinc E hE P R hP hP₀ hrec hrem
  dsimp only
  have hG : ∀ i ≤ J, 0 < G i := fun i hi => (hscale.2.2.2.2.1 i hi).2.1
  have hb : ∀ i ≤ J, 1 ≤ b i := fun i hi => hH.trans (hscale.2.2.2.2.1 i hi).1
  have hp : ∀ i ≤ J, 0 ≤ P i/G i := fun i hi => div_nonneg (hP i hi) (hG i hi).le
  refine ⟨?_, hp, ?_⟩
  · rw [hscale.2.2.1, div_one]
    exact hP₀.trans (mul_le_mul_of_nonneg_right hBB' hE)
  intro i hi
  have hGi := hG i hi.le
  have hGs := hG (i+1) hi
  have hPi := hP i hi.le
  have hcomp := GapNormalizeHigher.product_le hscale (by omega) hB₀ hD hH hi (hinc i hi)
  have he : 0 ≤ B*Real.exp (-c*b i) := mul_nonneg hB₀.le (Real.exp_pos _).le
  have hR : R i ≤ B*P i :=
    (hrem i hi).trans (div_le_self (mul_nonneg hB₀.le hPi) (hb i hi.le))
  have hPG : P i ≤ P i/G i*(B*(1+D)*G (i+1)) := by
    calc
      P i = P i/G i*G i := (div_mul_cancel₀ _ hGi.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hcomp (hp i hi.le)
  have hloss : B*Real.exp (-c*b i)*R i ≤
      (B*B*(B*(1+D))*Real.exp (-c*b i))*(P i/G i)*G (i+1) := by
    calc
      B*Real.exp (-c*b i)*R i ≤ B*Real.exp (-c*b i)*(B*(P i/G i*(B*(1+D)*G (i+1)))) :=
        mul_le_mul_of_nonneg_left (hR.trans (mul_le_mul_of_nonneg_left hPG hB₀.le)) he
      _ = _ := by ring
  rw [div_le_iff₀ hGs]
  calc
    P (i+1) ≤ G (i+1)/G i*P i + B*Real.exp (-c*b i)*R i := hrec i hi
    _ ≤ G (i+1)/G i*P i +
        (B*B*(B*(1+D))*Real.exp (-c*b i))*(P i/G i)*G (i+1) := add_le_add le_rfl hloss
    _ = (1+B*B*(B*(1+D))*Real.exp (-c*b i))*(P i/G i)*G (i+1) := by ring

end SigmaModel
