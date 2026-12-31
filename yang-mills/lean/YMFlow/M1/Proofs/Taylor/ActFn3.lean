module

public import YMFlow.M1.Proofs.Taylor.ActFn2
public import YMFlow.M1.Statements.OneStep
import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor12

/-!
# The derivative of the action term (for Statement 6.5)

For `act_s(A') = s⁻² W^Λ(exp(sA')) - ½ B(A', A')`: `|s⁻² Dŵ_s(A)[X δ_e] - B(A, X δ_e)| ≤ C r² s`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Taylor

variable {N : ℕ}

theorem sum_abs_le_of_enorm {ι : Type*} [Fintype ι] (a : ι → ℝ) {q : ℝ}
    (h : ∑ i, ‖a i‖ₑ ≤ ENNReal.ofReal q) : ∑ i, |a i| ≤ max q 0 := by
  have h1 : ∑ i, ‖a i‖ₑ = ENNReal.ofReal (∑ i, |a i|) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ofReal_norm, Real.norm_eq_abs]
  rw [h1] at h
  rcases (ENNReal.ofReal_le_ofReal_iff' ).1 h with h2 | h2
  · exact h2.trans (le_max_left _ _)
  · exact h2.trans (le_max_right _ _)

theorem act_bound (hPD : Data.PartD N) (hPR : PerRule.Stmt N) (hDN : DerivNorm.Stmt N) (c : ℝ) (Cj : ℕ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : LocalTerms N c Cj),
      (∀ (e e' : Link ℤ) (X Y : Lie N),
        coverForm W.a 2 one_le_two ![e, e'] ![X, Y] = W.hessian e e' X Y) →
      (∀ es, CoverFormSummable W.a 2 es) → ∀ (L : ℕ+) (s : ℝ), 0 < s → s ≤ 1 →
      ContDiff ℝ 3 (Lib.Taylor.what W.a L s) ∧
      ∀ (A : Field (Torus L) (Lie N)) (r : ℝ), (∀ e, ‖A e‖ ≤ r) → ∀ (e : Link (Torus L)) (X : Lie N),
        ‖X‖ ≤ 1 → |s⁻¹ ^ 2 * fderiv ℝ (Lib.Taylor.what W.a L s) A (atLink e X) -
          Bf (perKern L L W.kernel) A (atLink e X)| ≤ C * r ^ 2 * s := by
  obtain ⟨CP, hCP⟩ := hPD c Cj 0 le_rfl
  refine ⟨max CP 0 * (Module.finrank ℝ (Lie N) : ℝ) ^ 2, by positivity, ?_⟩
  intro W hhess hsum L s hs hs1
  obtain ⟨hL, -⟩ := hCP W s hs hs1
  obtain ⟨⟨-, hsm, -, -⟩, hj⟩ := hL L
  have hg6 : ContDiff ℝ 6 (Lib.Taylor.what W.a L s) := Lib.Taylor.contDiff_of_smoothSlices hsm
  have hg : ContDiff ℝ 3 (Lib.Taylor.what W.a L s) := hg6.of_le (by norm_num)
  refine ⟨hg, fun A r hA e X hX => ?_⟩
  have h3 : ∀ (y : Field (Torus L) (Lie N)) (e₁ : Link (Torus L)) (Xs : Fin 3 → Lie N),
      (∀ i, ‖Xs i‖ ≤ 1) → ∑ es : Fin 2 → Link (Torus L),
        |iteratedFDeriv ℝ 3 (Lib.Taylor.what W.a L s) y
          (fun i => atLink ((Fin.cons e₁ es : Fin 3 → Link (Torus L)) i) (Xs i))| ≤ max CP 0 * s ^ 3 := by
    intro y e₁ Xs hXs
    have h := hj 2 (by norm_num) y e₁ Xs hXs
    simp only [Real.rpow_zero, ENNReal.ofReal_one, one_mul] at h
    have h' := sum_abs_le_of_enorm (fun es : Fin 2 → Link (Torus L) =>
      dirDeriv (fun A' : Field (Torus L) (Lie N) => W.onTorus (expField (s • A'))) y (Fin.cons e₁ es) Xs) h
    have hd : ∀ es : Fin 2 → Link (Torus L),
        dirDeriv (fun A' : Field (Torus L) (Lie N) => W.onTorus (expField (s • A'))) y (Fin.cons e₁ es) Xs =
        iteratedFDeriv ℝ 3 (Lib.Taylor.what W.a L s) y
          (fun i => atLink ((Fin.cons e₁ es : Fin 3 → Link (Torus L)) i) (Xs i)) := by
      intro es
      have := Lib.Taylor.dirDeriv_comp_aff (Lib.Taylor.what W.a L s) (ContinuousLinearMap.id ℝ (Field (Torus L) (Lie N))) 0 y
        (Fin.cons e₁ es : Fin 3 → Link (Torus L)) Xs (hg.contDiffAt (n := 3))
      simp only [zero_add, ContinuousLinearMap.id_apply] at this
      exact this
    simp only [hd] at h'
    calc _ ≤ max (CP * s ^ 3) 0 := h'
      _ = max CP 0 * s ^ 3 := by
          rcases le_total CP 0 with h0 | h0
          · rw [max_eq_right h0, max_eq_right (mul_nonpos_of_nonpos_of_nonneg h0 (by positivity))]; simp
          · rw [max_eq_left h0, max_eq_left (by positivity)]
  have hg0 : fderiv ℝ (Lib.Taylor.what W.a L s) 0 = 0 := (hasFDerivAt_what hDN W L s).fderiv
  have hT := taylor_field (Lib.Taylor.what W.a L s) hg hg0 (max CP 0 * s ^ 3) h3 A hA e X hX
  rw [D2_first hPR W hhess hsum] at hT
  have hs2 : 0 < s ^ 2 := by positivity
  have e1 : s⁻¹ ^ 2 * fderiv ℝ (Lib.Taylor.what W.a L s) A (atLink e X) - Bf (perKern L L W.kernel) A (atLink e X) =
      s⁻¹ ^ 2 * (fderiv ℝ (Lib.Taylor.what W.a L s) A (atLink e X) -
        s ^ 2 * Bf (perKern L L W.kernel) A (atLink e X)) := by
    field_simp
  rw [e1, abs_mul, abs_of_pos (by positivity : 0 < s⁻¹ ^ 2)]
  calc s⁻¹ ^ 2 * |fderiv ℝ (Lib.Taylor.what W.a L s) A (atLink e X) - s ^ 2 * Bf (perKern L L W.kernel) A (atLink e X)|
      ≤ s⁻¹ ^ 2 * ((Module.finrank ℝ (Lie N) : ℝ) ^ 2 * r ^ 2 * (max CP 0 * s ^ 3)) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
    _ = max CP 0 * (Module.finrank ℝ (Lie N) : ℝ) ^ 2 * r ^ 2 * s := by
        field_simp

end YMFlow.M1.Taylor
