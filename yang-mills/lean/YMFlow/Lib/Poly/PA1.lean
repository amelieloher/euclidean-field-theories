module

public import YMFlow.M1.Statements.Compare
public import Mathlib.Analysis.Distribution.TemperateGrowth

/-!
# YMFlow.Lib.Poly.PA1

Library subject `Poly`: shared declarations, moved here unchanged except for their
namespace. Source:

- `YMFlow.M1.Proofs.Fe.Temperate`
-/

@[expose] public section

namespace YMFlow.Lib.Poly

open YMFlow

theorem temperate_eval {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ρ : Type}
    (c : ρ → E → ℝ) (hc : ∀ v, Function.HasTemperateGrowth (c v)) (P : MvPolynomial ρ ℝ) :
    Function.HasTemperateGrowth (fun x => MvPolynomial.eval (fun v => c v x) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact Function.HasTemperateGrowth.const a
  | add P Q hP hQ =>
    have e : (fun x => MvPolynomial.eval (fun v => c v x) (P + Q)) =
        (fun x => MvPolynomial.eval (fun v => c v x) P) +
          (fun x => MvPolynomial.eval (fun v => c v x) Q) := by funext x; simp
    rw [e]; exact hP.add hQ
  | mul_X P j hP =>
    have e : (fun x => MvPolynomial.eval (fun v => c v x) (P * MvPolynomial.X j)) =
        (fun x => MvPolynomial.eval (fun v => c v x) P) * c j := by funext x; simp
    rw [e]; exact hP.mul (hc j)

theorem interp_of_temperate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : E → ℝ)
    (hg : Function.HasTemperateGrowth g) :
    ContDiff ℝ 2 g ∧ ∃ (C : ℝ) (q : ℕ), ∀ A : E,
      |g A| ≤ C * (1 + ‖A‖) ^ q ∧ ‖fderiv ℝ g A‖ ≤ C * (1 + ‖A‖) ^ q ∧
        ‖iteratedFDeriv ℝ 2 g A‖ ≤ C * (1 + ‖A‖) ^ q := by
  refine ⟨hg.1.of_le (WithTop.coe_le_coe.mpr le_top), ?_⟩
  obtain ⟨k0, C0, h0⟩ := hg.2 0
  obtain ⟨k1, C1, h1⟩ := hg.2 1
  obtain ⟨k2, C2, h2⟩ := hg.2 2
  refine ⟨max C0 (max C1 C2) ⊔ 0, k0 + k1 + k2, fun A => ?_⟩
  have hA : (1 : ℝ) ≤ 1 + ‖A‖ := by linarith [norm_nonneg A]
  have key : ∀ (C : ℝ) (k : ℕ) (x : ℝ), x ≤ C * (1 + ‖A‖) ^ k → C ≤ max C0 (max C1 C2) ⊔ 0 →
      k ≤ k0 + k1 + k2 → x ≤ (max C0 (max C1 C2) ⊔ 0) * (1 + ‖A‖) ^ (k0 + k1 + k2) := by
    intro C k x hx hC hk
    refine hx.trans ?_
    have hp : (1 + ‖A‖) ^ k ≤ (1 + ‖A‖) ^ (k0 + k1 + k2) := pow_le_pow_right₀ hA hk
    have hp0 : 0 ≤ (1 + ‖A‖) ^ k := by positivity
    rcases le_total C 0 with hC0 | hC0
    · calc C * (1 + ‖A‖) ^ k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC0 hp0
        _ ≤ _ := by positivity
    · exact mul_le_mul hC hp hp0 (le_trans hC0 hC)
  have e0 := h0 A
  have e1 := h1 A
  have e2 := h2 A
  rw [norm_iteratedFDeriv_zero] at e0
  refine ⟨key C0 k0 _ e0 (le_trans (le_max_left _ _) (le_max_left _ _)) (by omega), ?_, ?_⟩
  · have : ‖fderiv ℝ g A‖ = ‖iteratedFDeriv ℝ 1 g A‖ := by
      rw [← norm_iteratedFDeriv_fderiv (n := 0), norm_iteratedFDeriv_zero]
    rw [this]
    exact key C1 k1 _ e1 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))
      (by omega)
  · exact key C2 k2 _ e2 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))
      (by omega)

theorem interpHyp_localEval {N : ℕ} {ε : ℝ} {K : Construction N ε} (F : Flow K) (m : ℕ)
    (f : MvPolynomial (LocalVar K.b (F.side (m + 1)) (F.side m) N) ℝ) :
    InterpHyp F m (localEval f) := by
  intro B
  let c : LocalVar K.b (F.side (m + 1)) (F.side m) N →
      Field (Torus (F.side m)) (Lie N) → ℝ := fun v A =>
    match v with
    | .inl p => inner ℝ (lieBasis N p.2) (A p.1.1)
    | .inr p => inner ℝ (lieBasis N p.2) (B p.1)
  have hc : ∀ v, Function.HasTemperateGrowth (c v) := by
    intro v
    rcases v with p | p
    · have : c (Sum.inl p) = ⇑((innerSL ℝ (lieBasis N p.2)).comp
          (ContinuousLinearMap.proj p.1.1 : Field (Torus (F.side m)) (Lie N) →L[ℝ] Lie N)) := by
        funext A; rfl
      rw [this]
      exact ContinuousLinearMap.hasTemperateGrowth _
    · exact Function.HasTemperateGrowth.const _
  have hv : ∀ A : Field (Torus (F.side m)) (Lie N),
      LocalVar.val (zeroTree K.b A) B = fun v => c v A := fun A => by
    funext v
    rcases v with p | p
    · simp [LocalVar.val, c, zeroTree, p.1.2]
    · rfl
  have hg : (fun A : Field (Torus (F.side m)) (Lie N) => localEval f (zeroTree K.b A) B) =
      fun A => MvPolynomial.eval (fun v => c v A) f := by
    funext A
    unfold localEval
    rw [hv]
  rw [hg]
  have := interp_of_temperate _ (temperate_eval c hc f)
  refine ⟨this.1, ?_⟩
  obtain ⟨C, q, h⟩ := this.2
  refine ⟨C, q, fun A hA => ?_⟩
  have e2 : (LocalVar.val (b := K.b) A B : LocalVar K.b (F.side (m + 1)) (F.side m) N → ℝ) =
      LocalVar.val (zeroTree K.b A) B := by
    funext v
    rcases v with p | p
    · simp [LocalVar.val, zeroTree, p.1.2]
    · rfl
  have e : localEval f A B = MvPolynomial.eval (fun v => c v A) f := by
    unfold localEval
    rw [e2, hv]
  rw [e]
  exact h A

end YMFlow.Lib.Poly
