module

public import SigmaModel.Proofs.Mob.RadialReduction.TensorProduct
public import SigmaModel.Proofs.Spin.ErrorFields.Readout
public import SigmaModel.Statements.Spin.Output
public import SigmaModel.Proofs.Spin.Contraction.Scales
public import SigmaModel.Proofs.Spin.Prediction.Scales

/-!
# Local tensor test algebra
L5192–L5194. The product on the merged window preserves equivariance, its
supremum bound, and the site bounds needed in the next divergence estimate.
-/

public section

namespace SigmaModel.MobRadialReduction

open scoped ENNReal

/-- The same finite tensor tests as in SpinOutputRegular, with a single uniform
bound for the ordinary tangent site derivative. -/
structure LocalTest (S : Type) [Fintype S] [DecidableEq S] (n l : ℕ) (A B : ℝ) where
  test : (S → Amb n) → Tensor n l
  smooth : SpinCOne test
  equivariant : SpinTensorEquivariant test
  bound : ∀ q : Config S n, ‖test (Bg.ambientConfig q)‖ ≤ A
  derivative : ∀ (q : Config S n) y, spinSiteDeriv test q y ≤ ENNReal.ofReal B

namespace LocalTest

/-- A test on a smaller window can be read on a larger window through an
injective label map, with the same bounds at individual sites. -/
def restrict {S T : Type} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    {n l : ℕ} {A B : ℝ} (hB : 0 ≤ B) (ι : S → T) (hi : Function.Injective ι)
    (F : LocalTest S n l A B) : LocalTest T n l A B where
  test q := F.test (fun x => q (ι x))
  smooth := SpinErrorFieldsBounds.restrict_cOne ι F.test F.smooth
  equivariant g q := F.equivariant g (fun y => q (ι y))
  bound q := F.bound (fun x => q (ι x))
  derivative q y := by
    refine (SpinErrorFieldsBounds.siteDeriv_restrict_le ι F.test F.smooth q y
      (fun _ => B) (fun _ => hB) (fun x => F.derivative (fun z => q (ι z)) x)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hcard : (Finset.univ.filter (fun x => ι x = y)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx z hz
      exact hi ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hz).2.symm)
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left hB (by exact_mod_cast hcard)

/-- Combining tests retains the product of the uniform values and the
Leibniz bound for each site derivative. -/
def join {S : Type} [Fintype S] [DecidableEq S] {n a b c : ℕ} {A B C D : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (e : Fin c ≃ Fin a ⊕ Fin b) (F : LocalTest S n a A B) (H : LocalTest S n b C D) :
    LocalTest S n c (A*C) (B*C+A*D) where
  test q := tensorJoin e (F.test q) (H.test q)
  smooth := tensorJoin_cOne e F.smooth H.smooth
  equivariant := tensorJoin_equivariant e F.equivariant H.equivariant
  bound q := by
    rw [tensorJoin_norm]
    exact mul_le_mul (F.bound q) (H.bound q) (norm_nonneg _) hA
  derivative q y := by
    have hf := ENNReal.toReal_mono ENNReal.ofReal_ne_top (F.derivative q y)
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (H.derivative q y)
    rw [ENNReal.toReal_ofReal hB] at hf
    rw [ENNReal.toReal_ofReal hD] at hh
    have h := (tensorJoin_siteDeriv e F.smooth H.smooth q y).trans
      (add_le_add (mul_le_mul hf (H.bound q) (norm_nonneg _) hB)
        (mul_le_mul (F.bound q) hh ENNReal.toReal_nonneg hA))
    rw [← ENNReal.ofReal_toReal (SpinGrouped.siteDeriv_finite _ _ _)]
    exact ENNReal.ofReal_le_ofReal h

@[simp] theorem restrict_test {S T : Type} [Fintype S] [Fintype T]
    [DecidableEq S] [DecidableEq T] {n l : ℕ} {A B : ℝ}
    (hB : 0 ≤ B) (ι : S → T) (hi : Function.Injective ι)
    (F : LocalTest S n l A B) (q : T → Amb n) :
    (F.restrict hB ι hi).test q = F.test (fun x => q (ι x)) := by rfl

@[simp] theorem join_test {S : Type} [Fintype S] [DecidableEq S]
    {n a b c : ℕ} {A B C D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (e : Fin c ≃ Fin a ⊕ Fin b) (F : LocalTest S n a A B) (H : LocalTest S n b C D)
    (q : S → Amb n) :
    (F.join hA hB hD e H).test q = tensorJoin e (F.test q) (H.test q) := by rfl

end LocalTest

open Classical MeasureTheory in
/-- The regular output theorem supplies a test with the same unit supremum bound
and derivative bounded by the strength, once the strength is sufficiently large.
This is independent of the input derivative bound. -/
theorem output_test (hOut : SpinOutputRegular.Stmt) :
    ∀ (n : ℕ), 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
      ∀ (Ag : ℕ → ℝ) (F : FormClass) (c C : ℝ), 0 < c → 0 < C →
      ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ (σpoly : ℕ → ℕ → ℝ) (C_L A₀ : ℝ) (d : ℕ), 0 < C_L → 0 < A₀ →
      ∀ (l : ℕ) (a K : ℝ), 1 ≤ l → 1 ≤ a → 0 < K →
      ∃ b₀ : ℝ, 1 < b₀ ∧
      ∀ (b b' : ℝ), b₀ ≤ b → b₀ ≤ b' → |b'-b| ≤ K →
      ∀ (D : SpinAuxiliary L (spinRadius a b) n) (O : StepOps Lattice Lattice),
      SpinStepChart φ Ag F c C b σpoly C_L A₀ d D O a →
      let g := ordinaryGrid φ L
      ∀ (o : Lattice),
      let S := spinWindow o (spinRadius a b)
      let S' := spinWindow (g.index o) (spinOutputRadius a b')
      ∀ (Y : S'), Y.1 = g.index o →
      ∀ (B : ℝ) (f : LocalTest S n l 1 B),
      ∃ out : LocalTest S' n l 1 b,
        ∀ q : Config S' n, out.test (Bg.ambientConfig q) =
          if spinGood b' 3 q then
            spinChordCutoff (Bg.descendingCutoff 1 2) b' (Bg.ambientConfig q) •
              D.predictOn g o Y f.test q else 0 := by
  classical
  intro n hn φ hφ Ag F c C hc hC
  obtain ⟨L₀,hL₀,hOut⟩ := hOut n hn φ hφ Ag F c C hc hC
  refine ⟨L₀,hL₀,?_⟩
  intro L _ hL σpoly C_L A₀ d hCL hA₀ l a K hl ha hK
  obtain ⟨C',b₀,h,hC',hb₀,hOut⟩ := hOut L hL σpoly C_L A₀ d hCL hA₀ l a K hl ha hK
  obtain ⟨t,ht,htail⟩ := SpinContraction.noise_mul_log_pow_small h
    (ε := C'⁻¹) (inv_pos.mpr hC')
  refine ⟨max b₀ t,hb₀.trans_le (le_max_left _ _),?_⟩
  intro b b' hb hb' hdiff D O hchart g o S S' Y hY B f
  have hbig : b₀ ≤ b := (le_max_left _ _).trans hb
  have hb1 : 1 < b := hb₀.trans_le hbig
  have hσ : 0 ≤ D.σ := by linarith [hchart.2.2.1, Real.log_nonneg hb1.le]
  have htail' := htail b D.σ ((le_max_right _ _).trans hb) hσ hchart.2.2.2.1
  have hg := SpinPredictionBounds.noise_pos (zero_lt_one.trans hb1)
  have hder : C' * 1 * (spinNoise b)⁻¹ * D.σ^h ≤ b := by
    calc
      _ = C' * (spinNoise b * D.σ^h) * ((spinNoise b)^2)⁻¹ := by
        field_simp
      _ ≤ C' * C'⁻¹ * ((spinNoise b)^2)⁻¹ := by gcongr
      _ = b := by
        rw [mul_inv_cancel₀ hC'.ne', one_mul,
          SpinPredictionBounds.noise_sq (zero_lt_one.trans hb1), inv_inv]
  obtain ⟨out,hs,he,hout⟩ := hOut b b' hbig ((le_max_left _ _).trans hb') hdiff D O hchart
    o Y hY f.test 1 zero_le_one f.equivariant
    (SpinPredictionBounds.continuous_config f.smooth).stronglyMeasurable f.bound
  refine ⟨⟨out,hs,he,fun q => (hout q).2.1,fun q y => ?_⟩,fun q => (hout q).1⟩
  exact (hout q).2.2 y |>.trans (ENNReal.ofReal_le_ofReal hder)

end SigmaModel.MobRadialReduction
