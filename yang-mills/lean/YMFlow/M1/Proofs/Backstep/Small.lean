module

public import YMFlow.M1.Statements.Step
public import YMFlow.M1.Defs.Lemmas
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.SUChart.SUChart06

/-!
# Backstep, helper: the laws are probability measures, and the case `N ≤ 1`

For `N ≤ 1` the Lie algebra is `0`, so `P(B)` and `𝒥_{m',1}P(B)` are both `P(0)` and the left side of
Statement 8.7 vanishes.
-/

open scoped ENNReal

@[expose] public section

noncomputable section

namespace YMFlow.M1.Backstep

open MeasureTheory ProbabilityTheory YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem gaussPolyExp_small (hN : N < 2) {d : ℕ} (P : Poly N d) (μ : Field ℤ (Lie N)) (Γ : Kern) :
    gaussPolyExp P μ Γ = P.eval μ := by
  haveI := Lib.SUChart.subsingleton_lie hN
  unfold gaussPolyExp Poly.eval
  refine Finset.sum_congr rfl fun l _ => tsum_congr fun es => ?_
  unfold gaussTerm
  have h : ∀ x : EuclideanSpace ℝ (Fin l × LieIdx N),
      (P.coef l es) (fun i => μ (es i) + ∑ a, x (i, a) • lieBasis N a) =
        (P.coef l es) (fun i => μ (es i)) := fun x => congrArg _ (Subsingleton.elim _ _)
  simp only [h, integral_const, probReal_univ, one_smul]

/-- **The case `N ≤ 1`**: the left side of Statement 8.7 is `0`. -/
theorem lhs_small (hN : N < 2) (F : Flow K) (β c₁ : ℝ) (X₀ : Lie N) (m' : ℕ)
    (hm1 : F.Def (m' + 1)) (P : Poly N 4) : Backstep.lhs F β c₁ X₀ m' hm1 P = 0 := by
  haveI := Lib.SUChart.subsingleton_lie hN
  haveI := Lib.Misc.isProb_joint F m' hm1
  have h1 : (fun U : Field (Torus (F.side m')) (SU N) =>
      P.eval (Bfield (F.βs m') c₁ X₀ (Backstep.radiusY F β) U)) =
      fun _ => P.eval 0 := funext fun U => congrArg _ (Subsingleton.elim _ _)
  have h2 : F.condNext m' hm1 (fun _ => P.eval 0) = fun _ => P.eval 0 :=
    condExp_const measurable_snd.comap_le _
  unfold Backstep.lhs
  rw [h1, h2]
  refine (lintegral_congr fun p => ?_).trans lintegral_zero
  unfold Jexp
  rw [gaussPolyExp_small hN, Subsingleton.elim ((Jmulti K.params m' 1).act _) 0, sub_self,
    enorm_zero]

end YMFlow.M1.Backstep
