module

public import SigmaModel.Proofs.Spin.Contraction.Seminorms

/-!
# Closing the fixed-centre source estimate
L3428–L3431. Convert the full and longitudinal pointwise estimates,
including their directional derivatives, to the extended seminorms.
-/

public section

namespace SigmaModel.SpinSource

open scoped ENNReal

private theorem size_finite {S : Finset Lattice} {n : ℕ} (Y : S) (b J : ℝ)
    (V : Config S n) : spinSize Y b J V ≠ ⊤ := by
  unfold spinSize
  exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, iSup_ne_top fun _ => ENNReal.ofReal_ne_top⟩

/-- Separate bounds with the same weighted constant give the stated sum estimate. -/
theorem source_seminorm_bound {S : Finset Lattice} {n l : ℕ}
    (Y : S) (b J g C : ℝ) (hg : 0 < g) (hC : 0 ≤ C)
    (E : (S → Amb n) → Tensor n l)
    (hv : ∀ V : Config S n, spinGood b 3 V →
      ‖E (Bg.ambientConfig V)‖ ≤ C * g ^ 3 * (spinSize Y b J V).toReal ^ 6 ∧
      |spinParallel Y E (Bg.ambientConfig V)| ≤ C * g ^ 4 * (spinSize Y b J V).toReal ^ 6)
    (hd : ∀ V : Config S n, spinGood b 3 V → ∀ u, SpinVelocity Y b V u →
      ‖fderiv ℝ E (Bg.ambientConfig V) u‖ ≤ C * g ^ 3 * (spinSize Y b J V).toReal ^ 6 ∧
      ‖fderiv ℝ (spinParallel Y E) (Bg.ambientConfig V) u‖ ≤
        C * g ^ 4 * (spinSize Y b J V).toReal ^ 6) :
    ∀ V : Config S n, spinGood b 3 V →
      (ENNReal.ofReal ‖E (Bg.ambientConfig V)‖ +
        ENNReal.ofReal (|spinParallel Y E (Bg.ambientConfig V)| / g)) /
          spinSize Y b J V ^ 6 +
        spinSemi Y b J 6 E +
        spinSemi Y b J 6 (spinParallel Y E) / ENNReal.ofReal g ≤
        ENNReal.ofReal (4 * C * g ^ 3) := by
  have h₁ := SpinContraction.seminorm_le_of_real_bound Y b J 6 E (C * g ^ 3)
    (fun v hv u hu => (hd v hv u hu).1)
  have h₂ := SpinContraction.seminorm_le_of_real_bound Y b J 6 (spinParallel Y E) (C * g ^ 4)
    (fun v hv u hu => (hd v hv u hu).2)
  have hdiv : ENNReal.ofReal (C * g ^ 4) / ENNReal.ofReal g = ENNReal.ofReal (C * g ^ 3) := by
    rw [← ENNReal.ofReal_div_of_pos hg]
    congr 1
    field_simp
  have h₂' := (ENNReal.div_le_div_right h₂ (ENNReal.ofReal g)).trans_eq hdiv
  intro V hV
  let W := spinSize Y b J V
  have hW : W ≠ ⊤ := size_finite Y b J V
  have hW₀ : W ≠ 0 := ne_of_gt (zero_lt_one.trans_le (show 1 ≤ W from le_self_add))
  have hcalc : ENNReal.ofReal (C * g ^ 3 * W.toReal ^ 6) =
      ENNReal.ofReal (C * g ^ 3) * W ^ 6 := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hW]
  have hval := (ENNReal.ofReal_le_ofReal (hv V hV).1).trans_eq hcalc
  have hp : |spinParallel Y E (Bg.ambientConfig V)| / g ≤ C * g ^ 3 * W.toReal ^ 6 := by
    rw [div_le_iff₀ hg]
    convert (hv V hV).2 using 1
    ring
  have hpar := (ENNReal.ofReal_le_ofReal hp).trans_eq hcalc
  have hsum : (ENNReal.ofReal ‖E (Bg.ambientConfig V)‖ +
      ENNReal.ofReal (|spinParallel Y E (Bg.ambientConfig V)| / g)) / W ^ 6 ≤
        ENNReal.ofReal (C * g ^ 3) + ENNReal.ofReal (C * g ^ 3) := by
    refine (ENNReal.div_le_iff (pow_ne_zero _ hW₀) (ENNReal.pow_ne_top hW)).2 ?_
    rw [add_mul]
    exact add_le_add hval hpar
  refine (add_le_add (add_le_add hsum h₁) h₂').trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- A common pointwise estimate including the zero velocity supplies both
value bounds and both seminorm bounds. -/
theorem source_seminorm_of_pointwise {S : Finset Lattice} {n l : ℕ}
    (Y : S) (b J g C : ℝ) (hb : 0 ≤ spinNoise b) (hg : 0 < g) (hC : 0 ≤ C)
    (E : (S → Amb n) → Tensor n l)
    (H : ∀ V : Config S n, spinGood b 3 V → ∀ u, SpinVelocity Y b V u →
      ‖E (Bg.ambientConfig V)‖ ≤ C * g ^ 3 * (spinSize Y b J V).toReal ^ 6 ∧
      |spinParallel Y E (Bg.ambientConfig V)| ≤ C * g ^ 4 * (spinSize Y b J V).toReal ^ 6 ∧
      ‖fderiv ℝ E (Bg.ambientConfig V) u‖ ≤ C * g ^ 3 * (spinSize Y b J V).toReal ^ 6 ∧
      |fderiv ℝ (spinParallel Y E) (Bg.ambientConfig V) u| ≤
        C * g ^ 4 * (spinSize Y b J V).toReal ^ 6) :
    ∀ V : Config S n, spinGood b 3 V →
      (ENNReal.ofReal ‖E (Bg.ambientConfig V)‖ +
        ENNReal.ofReal (|spinParallel Y E (Bg.ambientConfig V)| / g)) /
          spinSize Y b J V ^ 6 + spinSemi Y b J 6 E +
        spinSemi Y b J 6 (spinParallel Y E) / ENNReal.ofReal g ≤
          ENNReal.ofReal (4 * C * g ^ 3) := by
  refine source_seminorm_bound Y b J g C hg hC E (fun V hV => ?_)
    (fun V hV u hu => (H V hV u hu).2.2)
  have hu : SpinVelocity Y b V (fun _ => 0) := fun y => by
    simp only [inner_zero_right, norm_zero, true_and]
    positivity
  exact ⟨(H V hV _ hu).1, (H V hV _ hu).2.1⟩

end SigmaModel.SpinSource
