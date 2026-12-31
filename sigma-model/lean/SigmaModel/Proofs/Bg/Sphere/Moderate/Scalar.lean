module

public import SigmaModel.Proofs.Bg.Sphere.Moderate.Composition
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# ModerateScalar

Polynomial jet bounds from bounds on the reciprocal or exponential values,
as in the local chart operations at L3892 and L4016. The selector argument at
L2754–L2758 uses its own bound relative to the mixture density.
-/

public section

namespace SigmaModel.Bg

private theorem normInverseJet (i : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ i (Inv.inv : ℝ → ℝ) x‖ = (i.factorial : ℝ) * |x⁻¹| ^ (i + 1) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, iter_deriv_inv,
    show (-1 - (i : ℤ)) = -((i + 1 : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_natCast, ← inv_pow]
  simp [norm_mul, norm_pow, Real.norm_eq_abs]

private theorem normInverseJetLe (i r : ℕ) (hir : i ≤ r) {x D : ℝ}
    (hD : 1 ≤ D) (hx : |x⁻¹| ≤ D) :
    ‖iteratedFDeriv ℝ i (Inv.inv : ℝ → ℝ) x‖ ≤ (r.factorial : ℝ) * D ^ (r + 1) := by
  rw [normInverseJet]
  have hfact : (i.factorial : ℝ) ≤ r.factorial := by
    exact_mod_cast Nat.factorial_le hir
  have hpow : |x⁻¹| ^ (i + 1) ≤ D ^ (r + 1) :=
    (pow_le_pow_left₀ (abs_nonneg _) hx _).trans
      (pow_le_pow_right₀ hD (Nat.succ_le_succ hir))
  exact mul_le_mul hfact hpow (pow_nonneg (abs_nonneg _) _) (by positivity)

private theorem normExpJet (i : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ i Real.exp x‖ = Real.exp x := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
  exact Real.norm_of_nonneg (Real.exp_nonneg x)

theorem ModerateScalar.proof : ModerateScalar.Stmt := by
  intro T O V _ _ b U hb hU F k hF
  constructor
  · intro hne hvalue
    let S : Set ℝ := ({0} : Set ℝ)ᶜ
    have hS : IsOpen S := isClosed_singleton.isOpen_compl
    have hmap : ∀ o t, Set.MapsTo (F o t) (U t) S := fun o t v hv => hne o t v hv
    refine ModerateProof.compOfBounds (G := fun _ _ => Inv.inv) hb hU (fun _ => hS) hF
      (fun _ _ => contDiffOn_inv ℝ) hmap fun r => ?_
    refine ⟨k * (r + 1), fun o => ?_⟩
    obtain ⟨C, hC⟩ := hvalue o
    let M := max 1 C
    have hM : 1 ≤ M := le_max_left _ _
    refine ⟨r.factorial * M ^ (r + 1),
      mul_pos (by exact_mod_cast Nat.factorial_pos r) (pow_pos (zero_lt_one.trans_le hM) _),
      fun t v hv i hi => ?_⟩
    rw [iteratedFDerivWithin_of_isOpen i hS (hmap o t hv)]
    have hD : 1 ≤ M * b t ^ k := one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ (hb t))
    have hx : |(F o t v)⁻¹| ≤ M * b t ^ k :=
      (hC t v hv).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (pow_nonneg (zero_le_one.trans (hb t)) _))
    exact (normInverseJetLe i r hi hD hx).trans_eq (by rw [mul_pow, pow_mul, mul_assoc])
  · intro hvalue
    refine ModerateProof.compOfBounds (G := fun _ _ => Real.exp) (U' := fun _ => Set.univ)
      hb hU (fun _ => isOpen_univ) hF (fun _ _ => Real.contDiff_exp.contDiffOn)
      (fun _ _ _ _ => Set.mem_univ _) fun _ => ?_
    refine ⟨k, fun o => ?_⟩
    obtain ⟨C, hC⟩ := hvalue o
    refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), fun t v hv i _ => ?_⟩
    rw [iteratedFDerivWithin_univ, normExpJet]
    exact (hC t v hv).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (pow_nonneg (zero_le_one.trans (hb t)) _))

end SigmaModel.Bg
