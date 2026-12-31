module

public import Phi44.Defs.S8b.Waves
import Phi44.Proofs.S7.Ref.RealSymbol

/-! The form factor at a fine momentum whose centered representative is small,
as used on paper line 3334. -/

namespace Phi44.Proofs

private theorem abs_factor_add_period (s : ℕ) (p : ℝ) :
    |aliasFactor s (p + 2 * Real.pi)| = |aliasFactor s p| := by
  unfold aliasFactor
  simp only [show (p + 2 * Real.pi) / 2 = p / 2 + Real.pi by ring,
    Real.sin_add_pi, neg_eq_zero,
    show (s : ℝ) * (p + 2 * Real.pi) / 2 = (s : ℝ) * p / 2 + s * Real.pi by ring]
  split_ifs
  · simp only [Real.cos_add_nat_mul_pi, Real.cos_add_pi, abs_div, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul]
  · simp only [Real.sin_add_nat_mul_pi, abs_div, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul]

/-- Every factor of the selected alias is bounded from below when the
centered fine momentum is small on the scale of the block. -/
public theorem coupling_aliasF_low_momentum {s N : ℕ} [NeZero s] [NeZero N]
    (j : TorusSite N) (k : Fin 4 → Fin s) (l : TorusSite (s * N))
    (hl : torusMomentum l = aliasMomentum s (torusMomentum j) k)
    (hsmall : (s : ℝ) * momNorm l ≤ 2) :
    (1 / 16 : ℝ) ≤ |aliasF s (torusMomentum j) k| := by
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos _)
  have hL : (0 : ℝ) < (s * N : ℕ) := Nat.cast_pos.mpr (NeZero.pos _)
  let p (i : Fin 4) := 2 * Real.pi * ((l i).valMinAbs : ℝ) / (s * N : ℕ)
  have hnorm (i : Fin 4) : |p i| ≤ momNorm l := by
    change |p i| ≤ Real.sqrt (∑ a, p a ^ 2)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun a => p a ^ 2)
      (fun a _ => sq_nonneg _) (Finset.mem_univ i))
  have hcenter (i : Fin 4) : |aliasFactor s (torusMomentum l i)| = |aliasFactor s (p i)| := by
    have hv := ZMod.val_eq_ite_valMinAbs (l i)
    split_ifs at hv with hi
    · have hraw : torusMomentum l i = p i := by
        unfold torusMomentum p
        simp only [Nat.cast_zero, add_zero] at hv
        exact congrArg (fun z : ℤ => 2 * Real.pi * (z : ℝ) / (s * N : ℕ)) hv
      rw [hraw]
    · have hraw : torusMomentum l i = p i + 2 * Real.pi := by
        have hcast : ((l i).val : ℝ) = ((l i).valMinAbs : ℝ) + (s * N : ℕ) := by
          exact_mod_cast hv
        unfold torusMomentum p
        rw [hcast]
        field_simp [hL.ne']
      rw [hraw, abs_factor_add_period]
  have hbound (i : Fin 4) : (1 / 2 : ℝ) ≤ |aliasFactor s (torusMomentum l i)| := by
    rw [hcenter, show p i = ((s : ℝ) * p i) / s by field_simp]
    apply aliasFactor_central_abs_ge
    rw [abs_mul, abs_of_pos hs]
    exact ((mul_le_mul_of_nonneg_left (hnorm i) hs.le).trans hsmall).trans
      (by linarith only [Real.one_le_pi_div_two])
  unfold aliasF
  rw [← hl, Finset.abs_prod]
  calc
    _ = ∏ _ : Fin 4, (1 / 2 : ℝ) := by norm_num
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => hbound i)

end Phi44.Proofs
