module

public import SigmaModel.Proofs.Drift.TorusMatch.ExpBudget
import Mathlib.Data.ZMod.Basic

/-!
# An admissible uniform cutoff radius on a square torus, L2238–L2240
-/

public section

namespace SigmaModel.DriftTorusMatch

/-- The finite covariance's entry-error criterion holds at all sufficiently
large square periods for a cutoff radius equal to one sixteenth of the
coarse side. -/
theorem eventual_covariance_gap (L : ℕ) [NeZero L] {c B M : ℝ}
    (hc : 0 < c) (hB : 0 < B) (hM : 0 < M) :
    ∃ s₀ : ℕ, ∀ (s : ℕ) [NeZero s], s₀ ≤ s →
      Real.exp (-(c/2)*((s : ℝ)/16))*B*Fintype.card (Site (L*s) (L*s)) ≤
        (M*(1+Fintype.card (Site (L*s) (L*s)) : ℝ))⁻¹ := by
  obtain ⟨K,hK,habs⟩ := absorb_power_exp 4 (show 0 < c/32 by positivity)
  let D := B*M*(L : ℝ)^2*(1+(L : ℝ)^2)*K
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let s₀ := ⌈D/(c/64)⌉₊
  refine ⟨s₀,?_⟩
  intro s _ hs
  have hcard : (Fintype.card (Site (L*s) (L*s)) : ℝ) = (L : ℝ)^2*(s : ℝ)^2 := by
    simp only [Site,Fintype.card_prod,ZMod.card,Nat.cast_mul]
    ring
  rw [hcard, inv_eq_one_div, le_div_iff₀ (by positivity)]
  have hs₀ : D/(c/64) ≤ s := (Nat.le_ceil _).trans (by exact_mod_cast hs)
  have hsc : D ≤ (c/64)*(s : ℝ) := by
    exact (div_le_iff₀ (by positivity : 0 < c/64)).mp hs₀ |>.trans_eq (mul_comm _ _)
  have he : D*Real.exp (-(c/64)*(s : ℝ)) ≤ 1 := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul]
    exact hsc.trans (by linarith [Real.add_one_le_exp ((c/64)*(s : ℝ))])
  have hs_non : 0 ≤ (s : ℝ) := Nat.cast_nonneg _
  have hsle : (s : ℝ)^2 ≤ (1+s : ℝ)^2 := by nlinarith [hs_non]
  have hprod : (L : ℝ)^2*(s : ℝ)^2*(1+(L : ℝ)^2*(s : ℝ)^2) ≤
      (L : ℝ)^2*(1+(L : ℝ)^2)*(1+s : ℝ)^4 := by
    calc
      _ ≤ ((L : ℝ)^2*(1+s : ℝ)^2) * ((1+(L : ℝ)^2)*(1+s : ℝ)^2) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hsle (sq_nonneg _))
          _ (by positivity) (by positivity)
        calc
          _ ≤ 1+(L : ℝ)^2*(1+s : ℝ)^2 :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hsle (sq_nonneg _))
          _ ≤ _ := by
            rw [add_mul, one_mul]
            exact add_le_add (by nlinarith [hs_non]) le_rfl
      _ = _ := by ring
  calc
    _ = B*M*((L : ℝ)^2*(s : ℝ)^2*(1+(L : ℝ)^2*(s : ℝ)^2)) *
        Real.exp (-(c/32)*(s : ℝ)) := by
      rw [show -(c/2)*((s : ℝ)/16) = -(c/32)*(s : ℝ) by ring]
      ring
    _ ≤ B*M*((L : ℝ)^2*(1+(L : ℝ)^2)*(1+s : ℝ)^4) *
        Real.exp (-(c/32)*(s : ℝ)) := by gcongr
    _ = B*M*(L : ℝ)^2*(1+(L : ℝ)^2)*((1+s : ℝ)^4*Real.exp (-(c/32)*(s : ℝ))) := by ring
    _ ≤ D*Real.exp (-(c/64)*(s : ℝ)) := by
      have h := mul_le_mul_of_nonneg_left (habs (s : ℝ) (Nat.cast_nonneg s))
        (show 0 ≤ B*M*(L : ℝ)^2*(1+(L : ℝ)^2) by positivity)
      dsimp [D]
      rw [show c/32/2 = c/64 by ring] at h
      exact h.trans_eq (by ring)
    _ ≤ 1 := he

/-- All short-window conditions hold for the radius s/16 once the
coarse side exceeds 32 times the fixed block side. -/
theorem square_cut_geometry (L s : ℕ) (hL : 8 ≤ L) (hs : 3 ≤ s)
    (hlarge : 32*L ≤ s) :
    let R := (s : ℝ)/16
    0 ≤ R ∧ 2*L ≤ R ∧ 2*(R+2*(R+1)) < (L*s : ℕ) ∧
      2*((L+1)*R)+R < (L*s : ℕ) ∧ 2*R < s := by
  dsimp only
  have hL' : (8 : ℝ) ≤ L := by exact_mod_cast hL
  have hs' : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have hsn : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hlarge' : 32*(L : ℝ) ≤ s := by exact_mod_cast hlarge
  push_cast
  refine ⟨by positivity, by linarith, ?_, ?_, by linarith⟩
  · nlinarith [mul_le_mul_of_nonneg_right hL' hsn]
  · nlinarith [mul_le_mul_of_nonneg_right hL' hsn]

end SigmaModel.DriftTorusMatch
