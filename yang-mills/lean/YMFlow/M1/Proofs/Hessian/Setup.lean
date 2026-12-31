module

public import YMFlow.M1.Defs.Nodes
public import YMFlow.M1.Defs.Lemmas

/-!
# Hessian, helper: `V(B) = gU_{m+1}`, the cube geometry and the size of `s`
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Hessian

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)}
  {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}

theorem s_pos (S : EventSetting F m hm1 c₁ χ₀ D) (hα : 0 < F.βs m) : 0 < S.s :=
  Real.rpow_pos_of_pos hα _

theorem sinv_sq (S : EventSetting F m hm1 c₁ χ₀ D) (hα : 0 < F.βs m) : S.s⁻¹ ^ 2 = F.βs m := by
  unfold EventSetting.s
  rw [← Real.rpow_neg hα.le, neg_neg, ← Real.rpow_natCast, ← Real.rpow_mul hα.le]
  norm_num

/-- Statement 6.15, the first claim: `V(B) = g U_{m+1}` on `𝒰`. -/
theorem Vof_Bfld (hc₁ : LogRadius N c₁) (S : EventSetting F m hm1 c₁ χ₀ D) (hα : 0 < F.βs m)
    {V : Field (Torus (F.side (m + 1))) (SU N)} (hV : V ∈ S.𝒰) :
    S.Vof (S.Bfld V) V = gaugeAct (S.g V) V := by
  funext e
  unfold EventSetting.Vof
  by_cases hcube : LinkOfCubeT S.o S.RY e
  · rw [if_pos hcube]
    have hlog : expSU (logSU (gaugeAct (S.g V) V e)) = gaugeAct (S.g V) V e :=
      (hc₁.2.2.1 _ (S.event V hV e hcube).1).2.1
    have hB : S.Bfld V e = S.s⁻¹ • logSU (gaugeAct (S.g V) V e) := by
      unfold EventSetting.Bfld
      rw [if_pos ⟨hV, hcube⟩]
    rw [hB, smul_smul, mul_inv_cancel₀ (s_pos S hα).ne', one_smul, hlog]
  · rw [if_neg hcube]

end YMFlow.M1.Hessian
