module

public import YMFlow.M1.Proofs.LocalFn.Tower
public import YMFlow.M1.Proofs.LocalFn.PolyK
import YMFlow.Lib.OneStep.OneStep01

/-!
# LocalFn, helper: Steps 2 and 3 of the note (the `i_*` steps and the top level)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.LocalFn

open YMFlow MeasureTheory
open scoped ENNReal NNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem wnorm_zero_ne_top {d : ℕ} (P : Poly N d) {ν : ℝ} (hν : 0 ≤ ν) {c : ℝ}
    (h : P.wnorm ν ≤ ENNReal.ofReal c) : P.wnorm 0 ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((Lib.OneStep.wnorm_mono_Backstep P hν).trans h)

/-- `‖P‖°_ν ≤ |P(0)| + ‖P - P(0)‖°_ν`. -/
theorem wnorm_le_const_add {d : ℕ} (P : Poly N d) (ν : ℝ) :
    P.wnorm ν ≤ ENNReal.ofReal |P.const| + P.wnormNC ν := by
  unfold Poly.wnorm Poly.wnormNC
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  gcongr
  rw [tsum_eq_single (fun i : Fin 0 => i.elim0)]
  · have h0 : tupleRadius (fun i : Fin 0 => (i.elim0 : Link ℤ)) = 0 := by simp [tupleRadius]
    rw [h0]
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    have hc : P.coef 0 (fun i : Fin 0 => i.elim0) =
        ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => Lie N) P.const := by
      ext m
      have : m = fun i : Fin 0 => i.elim0 := funext fun i => i.elim0
      subst this
      simp [Poly.const]
    have : ‖P.coef 0 (fun i : Fin 0 => i.elim0)‖₊ = ‖P.const‖₊ := by
      rw [hc, ContinuousMultilinearMap.nnnorm_constOfIsEmpty]
    rw [this, ← Real.norm_eq_abs, ofReal_norm]
    exact le_rfl
  · intro es hes
    exact absurd (funext fun i => i.elim0) hes

variable (F : Flow K)

theorem step_bound (β c₁ : ℝ) (X₀ : Lie N) (m' : ℕ) (hm1 : F.Def (m' + 1))
    {ν cn : ℝ} (hν : 0 ≤ ν) (hcn : 0 < cn) (Q Q' : Poly N 4)
    (hQw : Q.wnorm ν ≤ ENNReal.ofReal cn) (hQ'w : Q'.wnorm ν ≤ ENNReal.ofReal cn)
    (hJ : ∀ B : Field ℤ (Lie N), GrowsPoly B → Jexp K.params m' 1 Q B = Q'.eval B)
    (hm : Measurable (Bfield (F.βs m') c₁ X₀ (Backstep.radiusY F β) :
      Field (Torus (F.side m')) (SU N) → Field ℤ (Lie N)))
    (hm' : Measurable (Bfield (F.βs (m' + 1)) c₁ X₀ (Backstep.radiusY F β) :
      Field (Torus (F.side (m' + 1))) (SU N) → Field ℤ (Lie N)))
    {C₁ C₂ : ℝ} (hb : ∀ (U : Field (Torus (F.side m')) (SU N)) (e : Link ℤ),
      ‖Bfield (F.βs m') c₁ X₀ (Backstep.radiusY F β) U e‖ ≤ C₁)
    (hb' : ∀ (U : Field (Torus (F.side (m' + 1))) (SU N)) (e : Link ℤ),
      ‖Bfield (F.βs (m' + 1)) c₁ X₀ (Backstep.radiusY F β) U e‖ ≤ C₂)
    {E : ℝ} (hE0 : 0 ≤ E) (hE : Backstep.lhs F β c₁ X₀ m' hm1 (polySc cn⁻¹ Q) ≤ ENNReal.ofReal E) :
    |(∫ U, Q.eval (Bfield (F.βs m') c₁ X₀ (Backstep.radiusY F β) U) ∂(F.law m' hm1.prev)) -
        ∫ V, Q'.eval (Bfield (F.βs (m' + 1)) c₁ X₀ (Backstep.radiusY F β) V) ∂(F.law (m' + 1) hm1)| ≤
      cn * E := by
  have hci : 0 ≤ cn⁻¹ := (inv_pos.2 hcn).le
  have hP0 : (polySc cn⁻¹ Q).wnorm 0 ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal cn⁻¹ * Q.wnorm 0) ?_ (sc_wnorm_le _ hci Q 0)
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (wnorm_zero_ne_top Q hν hQw)
  have hQ0 : (polySc cn⁻¹ Q').wnorm 0 ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal cn⁻¹ * Q'.wnorm 0) ?_ (sc_wnorm_le _ hci Q' 0)
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (wnorm_zero_ne_top Q' hν hQ'w)
  have hJ' : ∀ B : Field ℤ (Lie N), GrowsPoly B →
      Jexp K.params m' 1 (polySc cn⁻¹ Q) B = (polySc cn⁻¹ Q').eval B := fun B hB => by
    rw [sc_Jexp, hJ B hB, sc_eval]
  have h := tower F β c₁ X₀ m' hm1 (polySc cn⁻¹ Q) (polySc cn⁻¹ Q') hP0 hQ0 hJ' hm hm' hb hb'
  simp only [sc_eval] at h
  rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.2 hcn)] at h
  have h2 := h.trans (ENNReal.toReal_le_of_le_ofReal hE0 hE)
  have h3 : |(∫ U, Q.eval (Bfield (F.βs m') c₁ X₀ (Backstep.radiusY F β) U) ∂(F.law m' hm1.prev)) -
        ∫ V, Q'.eval (Bfield (F.βs (m' + 1)) c₁ X₀ (Backstep.radiusY F β) V)
          ∂(F.law (m' + 1) hm1)| ≤ cn * E := by
    have := mul_le_mul_of_nonneg_left h2 hcn.le
    rwa [← mul_assoc, mul_inv_cancel₀ hcn.ne', one_mul] at this
  exact h3

end YMFlow.M1.LocalFn
