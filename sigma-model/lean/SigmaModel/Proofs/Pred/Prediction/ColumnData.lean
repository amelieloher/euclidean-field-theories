module

public import SigmaModel.Proofs.Pred.Prediction.Average
public import SigmaModel.Proofs.Pred.Prediction.Geometry
import SigmaModel.Proofs.Compact.GridFacts.Lift

/-! The data of one prediction column, P2:L2398 and L2433. -/

public section

namespace SigmaModel.Pred.Prediction

open Compact

theorem column_data (g : Grid) (hg : g.Legal) {φ : ℝ → ℝ} (hφ : IsBump φ)
    (hL : 10 ≤ g.L) {a U : ℝ} (ha : 0 < a) (hU : 1 ≤ U)
    (hQ : ∀ Y x, g.Q φ Y x ≤ U / (g.L : ℝ)^2) (Y : Lattice) :
    ∃ z, g.liftIndex z = Y ∧ ∀ H, 0 ≤ H →
      WeightedData id (weight g.L a z H) (g.liftQ φ Y)
        (Real.exp (4*a)*U/g.L) (Real.exp (4*a)*U/(g.L : ℝ)^2) := by
  obtain ⟨_, hlift, _⟩ := CompactLiftGrid.proof φ hφ g hg hL
  have hs := (hlift Y).2
  have hz : ∃ z, g.liftQ φ Y z ≠ 0 := by
    by_contra! hn
    have he : g.liftQ φ Y = 0 := funext hn
    have hh := hs.tsum_eq
    rw [he] at hh
    change (∑' _ : Lattice, (0 : ℝ)) = 1 at hh
    simp at hh
  obtain ⟨z,hz⟩ := hz
  have hz' : g.liftIndex z = Y := by
    by_contra hn
    exact hz (liftQ_eq_zero g φ hn)
  refine ⟨z,hz',fun H hH => ?_⟩
  let χ := weight g.L a z H
  let q := g.liftQ φ Y
  let D := Real.exp (4*a)*U
  have hLp : (0 : ℝ) < g.L := by exact_mod_cast (show 0 < g.L by omega)
  have hq (x : Lattice) : 0 ≤ q x := liftQ_nonnegative g hφ _ _
  have hqb (x : Lattice) : q x ≤ U / (g.L : ℝ)^2 := by
    unfold q Grid.liftQ
    split
    · exact hQ _ _
    · positivity
  have hw (x : Lattice) (hx : q x ≠ 0) : χ x ≤ Real.exp (4*a) := by
    have hi : g.liftIndex x = Y := by
      by_contra hn
      exact hx (liftQ_eq_zero g φ hn)
    have hd := liftIndex_diameter g hg x z (hi.trans hz'.symm)
    unfold χ weight
    apply Real.exp_le_exp.mpr
    refine (min_le_right _ _).trans ?_
    rw [div_le_iff₀ hLp]
    nlinarith only [mul_le_mul_of_nonneg_left hd ha.le]
  have hb (x : Lattice) : χ x * q x ≤ D / (g.L : ℝ)^2 := by
    by_cases hx : q x = 0
    · simp [hx,D]; positivity
    · calc
        _ ≤ Real.exp (4*a) * (U / (g.L : ℝ)^2) :=
          mul_le_mul (hw x hx) (hqb x) (hq x) (Real.exp_nonneg _)
        _ = _ := by dsimp [D]; ring
  have hsq (x : Lattice) : (χ x * q x)^2 ≤ (D / g.L)^2 * q x := by
    by_cases hx : q x = 0
    · simp [hx]
    · have hχ : 0 ≤ χ x := Real.exp_nonneg _
      have hχ' := pow_le_pow_left₀ hχ (hw x hx) 2
      have hq' : q x ^ 2 ≤ U / (g.L : ℝ)^2 * q x := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hqb x) (hq x)
      rw [mul_pow]
      calc
        _ ≤ Real.exp (4*a)^2 * (U / (g.L : ℝ)^2 * q x) :=
          mul_le_mul hχ' hq' (sq_nonneg _) (sq_nonneg _)
        _ ≤ (D / g.L)^2 * q x := by
          dsimp [D]
          rw [div_pow, mul_pow]
          have hU' : U ≤ U^2 := by nlinarith
          calc
            _ ≤ Real.exp (4*a)^2 * (U^2 / (g.L : ℝ)^2 * q x) := by
              gcongr
              exact hq x
            _ = _ := by ring
  have hs' : Summable (fun x => (χ x * q x)^2) :=
    (hs.summable.mul_left ((D/g.L)^2)).of_nonneg_of_le (fun _ => sq_nonneg _) hsq
  refine ⟨hs', ?_, fun x => ?_⟩
  · calc
      _ ≤ ∑' x, (D/g.L)^2 * q x :=
        hs'.tsum_le_tsum hsq (hs.summable.mul_left _)
      _ = _ := by rw [tsum_mul_left,hs.tsum_eq,mul_one]
  · change |χ x * q x| ≤ D / (g.L : ℝ)^2
    rw [abs_of_nonneg (mul_nonneg (show 0 ≤ χ x from Real.exp_nonneg _) (hq x))]
    exact hb x

end SigmaModel.Pred.Prediction


