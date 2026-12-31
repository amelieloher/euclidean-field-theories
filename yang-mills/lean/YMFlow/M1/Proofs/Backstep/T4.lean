module

public import YMFlow.M1.Proofs.Backstep.OnU
public import YMFlow.Lib.Misc.PJ1
import YMFlow.Lib.Poly.Poly01

/-!
# Backstep, helper: from the Gaussian expectation on the torus to `𝒥_{m',1}P(B_{m'+1})` (Steps 5 and 6)

On `𝒰`, `B(V)` read on `ℤ⁴` is `ϱ B_{m'+1}(V)` with `ϱ = (α/β')^{1/2}`; the Gaussian bridge compares
`(N²-1)^4 E[f(J^ΛB + Z^Λ)]` with `𝒥_{m',1}P(ϱB_{m'+1}) = Q(ϱB_{m'+1})`, and
`|Q(ϱB) - Q(B)| ≤ (ϱ^4 - 1)‖Q - Q(0)‖°_0 (1 + |B|)^4`.
-/

open scoped ENNReal

@[expose] public section

noncomputable section

namespace YMFlow.M1.Backstep

open MeasureTheory YMFlow

variable {N : ℕ}

theorem Jexp_one_eq (p : BlockParams) (m : ℕ) {d : ℕ} (P : Poly N d) (B : Field ℤ (Lie N)) :
    Jexp p m 1 P B =
      gaussPolyExpGen P (((Kseq p m).jmap p).act B) (scalarCov ((Kseq p m).gamma p)) := by
  unfold Jexp
  rw [Jmulti_one, covMulti_one, gaussPolyExp_eq_gen]
  rfl

theorem norm_coef0_le {d : ℕ} (Q : Poly N d) :
    ‖Q.coef 0 (fun i => i.elim0)‖ ≤ |Q.const| := by
  refine ContinuousMultilinearMap.opNorm_le_bound (abs_nonneg _) fun v => ?_
  rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Real.norm_eq_abs]
  unfold Poly.const
  rw [Subsingleton.elim v (fun i => i.elim0)]

theorem toReal_wnorm_zero_le {d : ℕ} (Q : Poly N d) (h : Q.wnormNC 0 ≠ ⊤) :
    (Q.wnorm 0).toReal ≤ |Q.const| + (Q.wnormNC 0).toReal := by
  rw [wnorm_zero_eq, ENNReal.toReal_add ENNReal.coe_ne_top h, ENNReal.coe_toReal, coe_nnnorm]
  gcongr
  exact norm_coef0_le Q

variable {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ}

/-- **Steps 5 and 6** on `𝒰`, given the Gaussian bridge at `B(V)`. -/
theorem T4_bound (S : EventSetting F m hm1 c₁ χ₀ 10) (hT : TreeGauge.TStmt N) (hN : 2 ≤ N)
    (ho : S.o = 0) (hg : ∀ V, S.g V = torusTreeGauge 0 S.RY V)
    (h4 : 4 * S.RY < (F.side (m + 1) : ℕ)) {X₀ : Lie N} (hX₀ : ‖X₀‖ = 1) {β' x9 : ℝ}
    (hx9 : x9 < Real.sqrt β') (V : Field (Torus (F.side (m + 1))) (SU N)) (hV : V ∈ S.𝒰)
    (hB : ∀ g, ‖Bfield β' c₁ X₀ S.RY V g‖ ≤ x9) (P : Poly N 4) {K₄ : ℝ}
    (hbr : |(∫ x, (PX P (Lib.Misc.Xset K.b S.RY)).eval (periodic (F.side m)
          (JLT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) (S.Bfld V) + fieldOfCoord x))
          ∂(ProbabilityTheory.multivariateGaussian 0 (covMatT (N := N) (F.GammaL m hm1)))) -
        gaussPolyExpGen P (((Kseq K.params m).jmap K.params).act (Lib.Misc.boxField S.RY (S.Bfld V)))
          (scalarCov ((Kseq K.params m).gamma K.params))| ≤ K₄)
    (Q : Poly N 4) (hJQ : ∀ B, GrowsPoly B → Jexp K.params m 1 P B = Q.eval B)
    (hQ : Q.wnorm 0 ≠ ⊤) (hϱ : 1 ≤ (Real.sqrt β')⁻¹ * S.s⁻¹) :
    |((N : ℝ) ^ 2 - 1) ^ 4 * F.ZExp m hm1 (localEval (floc F m S.RY P)) (S.Bfld V) -
        Q.eval (Bfield β' c₁ X₀ S.RY V)| ≤
      K₄ + (((Real.sqrt β')⁻¹ * S.s⁻¹) ^ 4 - 1) * (Q.wnormNC 0).toReal * (1 + x9) ^ 4 := by
  set ϱ := (Real.sqrt β')⁻¹ * S.s⁻¹
  have hbox := Lib.Misc.boxField_Bfld S hT ho hg h4 hX₀ hx9 V hV hB
  have hx0 : 0 ≤ x9 := (norm_nonneg _).trans (hB ((0 : Pt ℤ), 0))
  have hgrow : GrowsPoly (ϱ • Bfield β' c₁ X₀ S.RY V) := Lib.Poly.growsPoly_of_bound (M := ϱ * x9)
    fun e => by
      rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left (hB e) (by linarith)
  have hJ := hJQ _ hgrow
  rw [Jexp_one_eq, ← hbox] at hJ
  rw [ZExp_floc S.RY P hN]
  rw [hJ, hbox] at hbr
  have h5 := Lib.Poly.abs_eval_smul_sub_le hQ hB hϱ
  exact (abs_sub_le _ (Q.eval (ϱ • Bfield β' c₁ X₀ S.RY V)) _).trans (add_le_add hbr h5)

end YMFlow.M1.Backstep
