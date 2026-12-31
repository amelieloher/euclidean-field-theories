module

public import YMFlow.M2.Proofs.BackstepM.Lp
public import YMFlow.M2.Proofs.BackstepM.NormU

/-!
# BackstepM, helper: the passage to the joint law (Step 4, 12:184, 12:190-192)

The conditional expectation is the `P̃_V`-average (M1 CondLaw (a)), so the `L^p` norm of the lemma is that of `diffV`
under the law of `U_{m'+1}`; on `𝒰ᶜ` the variables are at most a power of `β_m` and the probability is at most
`exp(-c (log β_m)^4)`.
-/

public section

namespace YMFlow.M2.Proofs.BackstepM

open MeasureTheory Filter YMFlow M2 YMFlow.Lib.Misc YMFlow.Lib.OneStep YMFlow.Lib.Poly
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem measurable_diffV (hCL : CondLaw.PartA N ε K) (H : HaarChart N) {n : ℕ} (Fd : PertFlow K n) (F : Flow K)
    (m' : ℕ) (hm1 : F.Def (m' + 1)) {c₁ : ℝ} (hc : LogRadius N c₁) (X₀ : Lie N) (R : ℕ) {P : ZPoly N} {d D : ℕ}
    (hd : P.DegLE d) {M : ℝ}
    (hM : ∀ U : Field (Torus (F.side m')) (SU N), |P.eval (Bfield (F.βs m') c₁ X₀ R U)| ≤ M)
    (hD : (stepMap K H n Fd.W m' (F.βs m' ^ (-(1 / 2 : ℝ))) (Real.sqrt (F.βs m' / F.βs (m' + 1))) P).DegLE D) :
    Measurable (diffV H Fd F m' hm1 c₁ X₀ R P) := by
  unfold diffV
  exact (measurable_condLaw_int hCL (g := fun p => P.eval (Bfield (F.βs m') c₁ X₀ R p.1))
    ((measurable_eval_Bfield hc _ X₀ R hd).comp measurable_fst) fun p => hM p.1).sub
      (measurable_eval_Bfield hc _ X₀ R hD)

theorem diffV_le_bound (hCL : CondLaw.PartA N ε K) (H : HaarChart N) {n : ℕ} (Fd : PertFlow K n) (F : Flow K)
    (m' : ℕ) (hm1 : F.Def (m' + 1)) (c₁ : ℝ) (X₀ : Lie N) (R : ℕ) (P : ZPoly N) {M M' : ℝ}
    (hM : ∀ U : Field (Torus (F.side m')) (SU N), |P.eval (Bfield (F.βs m') c₁ X₀ R U)| ≤ M)
    (hM' : ∀ V : Field (Torus (F.side (m' + 1))) (SU N),
      |(stepMap K H n Fd.W m' (F.βs m' ^ (-(1 / 2 : ℝ))) (Real.sqrt (F.βs m' / F.βs (m' + 1))) P).eval
        (Bfield (F.βs (m' + 1)) c₁ X₀ R V)| ≤ M') (V : Field (Torus (F.side (m' + 1))) (SU N)) :
    |diffV H Fd F m' hm1 c₁ X₀ R P V| ≤ M + M' := by
  haveI := ((hCL F m' hm1).2.1 V).1
  unfold diffV
  refine (abs_sub _ _).trans (add_le_add ?_ (hM' V))
  have h := norm_integral_le_of_norm_le_const (μ := F.condLaw m' hm1 V)
    (f := fun q => P.eval (Bfield (F.βs m') c₁ X₀ R q.1)) (C := M) (Eventually.of_forall fun q => hM q.1)
  simpa using h

/-- The norm under the joint law is that of `diffV` under the law of `U_{m'+1}`. -/
theorem eLpNorm_joint (hCL : CondLaw.PartA N ε K) (H : HaarChart N) {n : ℕ} (Fd : PertFlow K n) (F : Flow K)
    (m' : ℕ) (hm1 : F.Def (m' + 1)) {c₁ : ℝ} (hc : LogRadius N c₁) (X₀ : Lie N) (R : ℕ) {P : ZPoly N} {d : ℕ}
    (hd : P.DegLE d) {M : ℝ}
    (hM : ∀ U : Field (Torus (F.side m')) (SU N), |P.eval (Bfield (F.βs m') c₁ X₀ R U)| ≤ M)
    (hme : Measurable (diffV H Fd F m' hm1 c₁ X₀ R P)) (q : ℝ≥0∞) :
    eLpNorm (fun pr => F.condNext m' hm1 (fun U => P.eval (Bfield (F.βs m') c₁ X₀ R U)) pr -
        (stepMap K H n Fd.W m' (F.βs m' ^ (-(1 / 2 : ℝ))) (Real.sqrt (F.βs m' / F.βs (m' + 1))) P).eval
          (Bfield (F.βs (m' + 1)) c₁ X₀ R pr.2)) q (F.jointLaw m' hm1) =
      eLpNorm (diffV H Fd F m' hm1 c₁ X₀ R P) q (F.law (m' + 1) hm1) := by
  have h1 := CondLaw.condNext_eq hCL F m' hm1 (fun U => P.eval (Bfield (F.βs m') c₁ X₀ R U))
    (measurable_eval_Bfield hc _ X₀ R hd) ⟨M, hM⟩
  rw [← F.jointLaw_snd m' hm1, eLpNorm_map_measure hme.aestronglyMeasurable measurable_snd.aemeasurable]
  refine eLpNorm_congr_ae ?_
  filter_upwards [h1] with pr hpr
  rw [hpr]
  rfl

/-- `𝒰ᶜ`: a small probability times a power. -/
theorem compl_term {X : Type} [MeasurableSpace X] {P : Measure X} {s : Set X} {p cB l M y : ℝ} (hp : 0 < p)
    (hs : P s ≤ ENNReal.ofReal (Real.exp (-(cB * l))))
    (h : M * Real.exp (-(cB / p * l)) ≤ y) : P s ^ (1 / p) * ENNReal.ofReal M ≤ ENNReal.ofReal y := by
  refine (mul_le_mul' (ENNReal.rpow_le_rpow hs (by positivity)) le_rfl).trans ?_
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) h)
  rw [mul_comm, show -(cB * l) * (1 / p) = -(cB / p * l) by ring]

end YMFlow.M2.Proofs.BackstepM
