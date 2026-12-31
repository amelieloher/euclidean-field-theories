module

public import YMFlow.M1.Proofs.Lift.Comp
public import YMFlow.M1.Proofs.Lift.Decay
public import YMFlow.M1.Proofs.Lift.L1
import YMFlow.Lib.Critical.Critical11
public import YMFlow.Lib.Series.Series03

/-!
# Lift: column sums of `J_n` and `J_{m,j+1} = J_{m,j} J_{m+j}` on `ℓ¹` fields (helper of Lift)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Lift

open YMFlow

/-- The column sums of `J_n` are bounded, by the pointwise decay (Statement 4.14). -/
theorem colB_jseq (p : BlockParams) (c₀ C₀ : ℝ) (hc₀ : 0 < c₀)
    (hJ : ∀ m (g f : Link ℤ), |Jseq p m g f| ≤
      C₀ * Real.exp (-(c₀ * (pdist g.1 (coarseZ p.b f.1) : ℝ)))) (n : ℕ) :
    Lib.Series.ColB (Jseq p n) (C₀ * ∑' g : Link ℤ, Real.exp (-(c₀ * (pdist g.1 0 : ℝ)))) := by
  intro f
  have hs := Lib.Critical.summable_exp_link hc₀ (coarseZ p.b f.1)
  have hs' : Summable fun e : Link ℤ => C₀ * Real.exp (-(c₀ * (pdist e.1 (coarseZ p.b f.1) : ℝ))) :=
    hs.mul_left C₀
  refine ⟨Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun e => hJ n e f) hs', ?_⟩
  calc ∑' e, |Jseq p n e f| ≤ ∑' e : Link ℤ, C₀ * Real.exp (-(c₀ * (pdist e.1 (coarseZ p.b f.1) : ℝ))) :=
        Summable.tsum_le_tsum (fun e => hJ n e f)
          (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun e => hJ n e f) hs') hs'
    _ = _ := by rw [tsum_mul_left, Lib.Critical.tsum_exp_link_shift]

theorem Bd_le_pow (b : ℕ) (c C : ℝ) (hc : 0 ≤ c) (hC : 0 ≤ C) (j : ℕ) (e f : Link ℤ) :
    Bd b c C j e f ≤ C ^ j := by
  unfold Bd
  refine mul_le_of_le_one_right (pow_nonneg hC _) (Real.exp_le_one_iff.2 ?_)
  exact neg_nonpos.2 (div_nonneg (mul_nonneg hc (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _))

/-- `J_{m,j+1} B = J_{m,j} (J_{m+j} B)` for `ℓ¹` fields `B`. -/
theorem jmulti_comp_act (p : BlockParams) (hb : 1 ≤ p.b) (c₀ C₀ : ℝ) (hc₀ : 0 < c₀)
    (hC₀ : 0 ≤ C₀) (C : ℝ) (hC : C₀ * ∑' g : Link ℤ, Real.exp (-(c₀ / 2 * (pdist g.1 0 : ℝ))) ≤ C)
    (hJ : ∀ m (g f : Link ℤ), |Jseq p m g f| ≤
      C₀ * Real.exp (-(c₀ * (pdist g.1 (coarseZ p.b f.1) : ℝ))))
    (m j : ℕ) (B : Field ℤ ℝ) (hB : Summable fun f => |B f|) :
    (Jmulti p m (j + 1)).act B = (Jmulti p m j).act ((Jseq p (m + j)).act B) := by
  have hC0 : 0 ≤ C := le_trans (mul_nonneg hC₀ (tsum_nonneg fun _ => (Real.exp_pos _).le)) hC
  funext e
  refine comp_act (K := Jmulti p m j) (K' := Jseq p (m + j)) (M := C ^ (j + 1))
    (fun e f => (jmulti_decay p hb c₀ C₀ hc₀ hC₀ C hC hJ m j e f).2.1) (fun e f => ?_) B hB e
  exact ((jmulti_decay p hb c₀ C₀ hc₀ hC₀ C hC hJ m j e f).2.2).trans
    (Bd_le_pow _ _ _ (by positivity) hC0 _ _ _)

end YMFlow.M1.Lift

end
