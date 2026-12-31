module

public import SigmaModel.Proofs.Bg.Complex.Laplace.TaylorJets
public import SigmaModel.Proofs.Exp.ResidualTerms.PrimitiveBudget

/-! Taylor remainders with the strength denominator, LowWindowRetainedBound, L2038. -/

public section

namespace SigmaModel.WindowRetained

open Set

/-- The Taylor remainder still has the required jet order after dividing by a
positive power of the scale (two for a singleton and four for a joint moment). -/
theorem divided_taylor_remainder {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : ℝ → V → ℝ) (p r d : ℕ) (g : ℝ) (x : V) (B : ℝ)
    (hp : 0 < p) (hd : d ≤ p) (hg : 0 < g) (hB : 0 ≤ B)
    (hs : ∀ t ∈ Icc 0 g, ContDiffAt ℝ (p + r : ℕ) (Function.uncurry F) (t, x))
    (hb : ∀ t ∈ Icc 0 g, Bg.jetNorm r (fun y => iteratedDeriv p (fun u => F u y) t) x ≤ B)
    (hc : ∀ k < p, ContDiffAt ℝ r (fun y => iteratedDeriv k (fun t => F t y) 0) x) :
    Bg.jetNorm r (fun y => (g ^ d)⁻¹ * (F g y -
      ∑ k ∈ Finset.range p, (g ^ k / (k.factorial : ℝ)) * iteratedDeriv k (fun t => F t y) 0))
      x ≤ B * g ^ (p - d) / (p.factorial : ℝ) := by
  let R := fun y => F g y -
    ∑ k ∈ Finset.range p, (g ^ k / (k.factorial : ℝ)) * iteratedDeriv k (fun t => F t y) 0
  have hF : ContDiffAt ℝ r (F g) x := by
    have h := (hs g ⟨hg.le, le_rfl⟩).of_le
      (show (r : WithTop ℕ∞) ≤ (p + r : ℕ) by exact_mod_cast Nat.le_add_left r p)
    exact h.comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hR : ContDiffAt ℝ r R x := by
    apply hF.sub
    exact ContDiffAt.sum fun k hk => contDiffAt_const.mul (hc k (Finset.mem_range.mp hk))
  change Bg.jetNorm r (fun y => (g ^ d)⁻¹ * R y) x ≤ _
  rw [ResidualWalks.jetNorm_const_mul_eq r x _ R hR, abs_of_nonneg (by positivity)]
  have hTaylor : Bg.jetNorm r R x ≤ B * g ^ p / (p.factorial : ℝ) := by
    exact Bg.TaylorJets.proof F p r g x B hp hg.le hB hs hb
  refine (mul_le_mul_of_nonneg_left hTaylor (by positivity)).trans ?_
  have hpow : g ^ p = g ^ (p - d) * g ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  apply le_of_eq
  rw [hpow]
  calc
    _ = (g ^ d)⁻¹ * g ^ d * (B * g ^ (p - d) / (p.factorial : ℝ)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero d hg.ne'), one_mul]

end SigmaModel.WindowRetained
