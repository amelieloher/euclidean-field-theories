module

public import SigmaModel.Proofs.Spin.Prediction.Recursion
public import SigmaModel.Proofs.Spin.Prediction.PredictorBound
public import SigmaModel.Proofs.Spin.Prediction.Tail
public import SigmaModel.Proofs.Model.Norm.HarmonicNorm

/-!
# Tests read on a period
L3505–L3514 and L3537. The good-set continuation formula determines
the test on the full sphere product by the recursion.
-/

public section

namespace SigmaModel.SpinPredictionBounds

open Bg MeasureTheory
open scoped ENNReal

theorem test_formula {n l k L j : ℕ} [NeZero L] {g : ℕ → StepGrid}
    {b B : ℕ → ℝ} {C : ℕ → Lattice → Lattice → ℝ} {A : ℝ} {K : ℕ}
    (D : SpinPredictionData n l g b k)
    (aux : ∀ m, SpinAuxiliary L (spinRadius 1 (b (k+m))) n)
    (ht : SpinPredictionTests C B j A K D)
    (hn : ∀ m < j-k, SpinNextTest C D aux m)
    (m : ℕ) (hm : m ≤ j-k) (x : Lattice) (hb : 1 < b (k+m)) :
    let Y := centre (g := g) (b := b) k m x
    ∃ R : (spinPredWindow g b k m x → Amb n) → Tensor n l,
      SpinTestNear (b (k+m)) R ∧
      spinSemi Y (b (k+m)) 1 6 R ≤ ENNReal.ofReal (A*spinNoise (b (k+m))^3) ∧
      spinSemi Y (b (k+m)) 1 10 (spinParallel Y R) ≤
        ENNReal.ofReal (A*spinNoise (b (k+m))^4) ∧
      ∀ q : Config (spinPredWindow g b k m x) n,
        D.test m x (ambientConfig q) =
          spinPredLinear l g C b k m x Y (ambientConfig q) +
            spinChordCutoff (descendingCutoff 1 2) (b (k+m)) (ambientConfig q) •
              R (ambientConfig q) := by
  intro Y
  obtain ⟨R,hR,_,hform,h₆,h₁₀⟩ := (ht m hm x).2.2.2.2.2.2.1 Y rfl
  refine ⟨R,hR,h₆,h₁₀,?_⟩
  intro q
  by_cases hg : spinGood (b (k+m)) 3 q
  · exact hform q hg
  · rw [cutoff_bad hb q hg,zero_smul,add_zero]
    cases m with
    | zero =>
      rw [(ht 0 (Nat.zero_le _) x).2.2.1 rfl q Y rfl]
      exact (base_linear x Y rfl q).symm
    | succ m =>
      have h := (hn m (by omega) x Y rfl).2 q
      dsimp only at h
      have hg' : ¬spinGood (b (k+m+1)) 3 q := hg
      simpa only [ite_eq_right hg',add_zero] using h

theorem eval_measurable {n l k m : ℕ} {g : ℕ → StepGrid} {b : ℕ → ℝ}
    {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G)
    (D : SpinPredictionData n l g b k) (x : Lattice) (hF : SpinCOne (D.test m x)) :
    StronglyMeasurable (D.eval T m x) := by
  exact (continuous_config hF).stronglyMeasurable.comp_measurable
    (Measurable.of_eval fun _ => measurable_pi_apply _)

theorem next_on_good {n l k L m : ℕ} [NeZero L] {g : ℕ → StepGrid}
    {b : ℕ → ℝ} {C : ℕ → Lattice → Lattice → ℝ}
    (D : SpinPredictionData n l g b k)
    (aux : ∀ m, SpinAuxiliary L (spinRadius 1 (b (k+m))) n)
    (hn : SpinNextTest C D aux m) (x : Lattice) (ha : 0 < D.factor m x)
    (hb : 1 < b (k+m+1))
    (V : Config (spinPredWindow g b k (m+1) x) n) (hv : spinGood (b (k+m+1)) 1 V) :
    D.factor m x • D.test (m+1) x (ambientConfig V) =
      (aux m).predictOn (g (k+m)) (ancestor g k x m)
        (centre k (m+1) x) (D.test m x) V := by
  have h := (hn x (centre k (m+1) x) rfl).2 V
  dsimp only at h
  have hg : spinGood (b (k+m+1)) 3 V := by
    intro e he
    exact (hv e he).trans (by
      have hp : 0 ≤ spinNoise (b (k+m+1)) := by unfold spinNoise; positivity
      nlinarith [mul_nonneg hp (sq_nonneg (Real.log (b (k+m+1))))])
  have hc : spinChordCutoff (descendingCutoff 1 2) (b (k+m+1)) (ambientConfig V) = 1 := by
    unfold spinChordCutoff
    apply Finset.prod_eq_one
    intro e he
    have hpos : 0 < spinNoise (b (k+m+1)) * Real.log (b (k+m+1))^2 :=
      mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))) (pow_pos (Real.log_pos hb) _)
    have hh : ‖(V e.2 : Amb n)-V e.1‖ / (spinNoise (b (k+m+1)) * Real.log (b (k+m+1))^2) ≤ 1 :=
      (div_le_iff₀ hpos).2 (by simpa using hv e he)
    change 1 - Real.smoothTransition ((‖(V e.2 : Amb n)-V e.1‖ /
      (spinNoise (b (k+m+1)) * Real.log (b (k+m+1))^2) - 1)/(2-1)) = 1
    rw [Real.smoothTransition.zero_of_nonpos (by norm_num; linarith),sub_zero]
  rw [ite_eq_left hg,hc,one_smul] at h
  have h' : D.test (m+1) x (ambientConfig V) = (D.factor m x)⁻¹ •
      (aux m).predictOn (g (k+m)) (ancestor g k x m) (centre k (m+1) x) (D.test m x) V := by
    rw [h]
    abel
  rw [h',smul_smul,mul_inv_cancel₀ ha.ne',one_smul]

theorem factor_bound {n l k L m : ℕ} [NeZero L] {g : ℕ → StepGrid}
    {b : ℕ → ℝ} {C : ℕ → Lattice → Lattice → ℝ}
    (hn : 3 ≤ n) (hl : 1 ≤ l)
    (D : SpinPredictionData n l g b k)
    (aux : ∀ m, SpinAuxiliary L (spinRadius 1 (b (k+m))) n)
    (hnext : SpinNextTest C D aux m) (x : Lattice) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ q, ‖D.test m x (ambientConfig q)‖ ≤ A) : |D.factor m x| ≤ A := by
  let e : Sph n := ⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin n) 1, by simp⟩
  have h := predictOn_bound (aux m) (g (k+m)) (ancestor g k x m)
    (centre (g := g) (b := b) k (m+1) x) (D.test m x) A hA hb (fun _ => e)
  have he := (hnext x (centre k (m+1) x) rfl).1 e
  dsimp only at he
  rw [he, norm_smul, Real.norm_eq_abs,
    (HarmonicNorm.proof n l (by omega) hl e).2, mul_one] at h
  exact h

end SigmaModel.SpinPredictionBounds

