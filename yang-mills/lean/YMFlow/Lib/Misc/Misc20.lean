module

public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Probability.ProductMeasure
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Covariance
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.OneStep
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.SUChart.SUChart02
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart06

/-!
# YMFlow.Lib.Misc.Misc20

Library subject `Misc`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Hessian.Meas`
- `YMFlow.M1.Proofs.SmallFine.Meas`
- `YMFlow.M1.Proofs.PolyZero.Meas`
- `YMFlow.M1.Proofs.Kcompare.CMeas`
- `YMFlow.M1.Proofs.SU.Decomp`
- `YMFlow.M1.Proofs.Lift.Hvec`
- `YMFlow.M1.Proofs.Covariance.Step`
- `YMFlow.M1.Proofs.Covariance.Psd`
- `YMFlow.M1.Proofs.Data.Slice`
- `YMFlow.M1.Proofs.F2_6.LieExp`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open MeasureTheory
variable {N : ℕ}

open scoped Classical in
theorem measurable_logIte' {c₁ : ℝ} (h : LogRadius N c₁) (X₀ : Lie N) :
    Measurable (fun V : SU N => if absSU V < c₁ then logSU V else X₀) := by
  have hs : MeasurableSet {V : SU N | absSU V < c₁} :=
    (isOpen_lt YMFlow.Lib.Misc.continuous_absSU continuous_const).measurableSet
  have := ContinuousOn.measurable_piecewise (f := (logSU : SU N → Lie N)) (g := fun _ => X₀)
    (s := {V : SU N | absSU V < c₁}) (YMFlow.Lib.SUChart.continuousOn_logSU h) continuousOn_const hs
  convert this using 1
  funext V
  simp [Set.piecewise]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory
variable {N : ℕ}
variable {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

theorem measurable_Afld_SmallFine (hL : LogRadius N c₁) (S : EventSetting F m hm1 c₁ χ₀ D)
    (e : Link (Torus (F.side m))) :
    Measurable (fun p : Field (Torus (F.side m)) (SU N) × Field (Torus (F.side (m + 1))) (SU N) =>
      S.Afld p.1 p.2 e) := by
  classical
  by_cases hb : LinkOfCellsT (F.side_succ hm1) S.o S.RY e
  · have h0 := (YMFlow.Lib.Misc.measurable_logIte' hL S.Xstar).comp (measurable_gaugeLink S e)
    have h1 : Measurable (fun p : Field (Torus (F.side m)) (SU N) ×
        Field (Torus (F.side (m + 1))) (SU N) => S.s⁻¹ •
          (if absSU (gaugeAct (S.gPrime p.1 p.2) p.1 e) < c₁ then
            logSU (gaugeAct (S.gPrime p.1 p.2) p.1 e) else S.Xstar)) := h0.const_smul S.s⁻¹
    convert h1 using 2 with p
    simp only [EventSetting.Afld, hb, if_true]
    split_ifs <;> rfl
  · simp only [EventSetting.Afld, hb, if_false]
    exact measurable_const

theorem measurableSet_bad (hL : LogRadius N c₁) (S : EventSetting F m hm1 c₁ χ₀ D) :
    MeasurableSet S.bad := by
  classical
  have : S.bad = {p | p.2 ∈ S.𝒰} ∩ ⋃ e : Link (Torus (F.side m)),
      ({p | LinkOfCellsT (F.side_succ hm1) S.o S.RY e} ∩
        {p | Real.log (F.βs m) ^ (2 * D + 7) < ‖S.Afld p.1 p.2 e‖}) := by
    ext p
    simp [EventSetting.bad]
  rw [this]
  refine (measurable_snd S.𝒰_meas).inter (MeasurableSet.iUnion fun e => ?_)
  refine (MeasurableSet.const _).inter ?_
  exact measurableSet_lt measurable_const (measurable_norm.comp (YMFlow.Lib.Misc.measurable_Afld_SmallFine hL S e))

theorem measurable_Ahat (hL : LogRadius N c₁) (S : EventSetting F m hm1 c₁ χ₀ D) :
    Measurable (Ahat S) := by
  classical
  refine measurable_pi_lambda _ fun e => ?_
  by_cases hb : LinkOfCellsT (F.side_succ hm1) S.o S.RY e
  · have h0 := ((measurable_logIte' hL S.Xstar).comp
      (measurable_pi_apply e : Measurable fun U : Field (Torus (F.side m)) (SU N) => U e)).const_smul
        S.s⁻¹
    convert h0 using 2 with U
    simp only [Ahat, hb, if_true, Pi.smul_apply, Function.comp_apply]
    split_ifs <;> rfl
  · simp only [Ahat, hb, if_false]
    exact measurable_const

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory YMFlow
variable {N : ℕ}
variable {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

theorem measurable_Afld (hL : LogRadius N c₁) (S : EventSetting F m hm1 c₁ χ₀ D)
    (V : Field (Torus (F.side (m + 1))) (SU N)) : Measurable (fun U => S.Afld U V) :=
  (measurable_Ahat hL S).comp (measurable_Uprime S V)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory
variable {N : ℕ}
variable {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

theorem measurable_chiHat (hL : LogRadius N c₁) (hχ : Continuous χ₀)
    (S : EventSetting F m hm1 c₁ χ₀ D) : Measurable (YMFlow.Lib.Misc.chiHat_Hessian S) := by
  unfold YMFlow.Lib.Misc.chiHat_Hessian
  exact Finset.measurable_prod _ fun e _ => hχ.measurable.comp
    ((measurable_norm.comp ((measurable_pi_apply e).comp (measurable_Ahat hL S))).div_const _)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}
variable {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}

theorem measurable_Afld_joint (hL : LogRadius N c₁) (S : EventSetting F m hm1 c₁ χ₀ D) :
    Measurable (fun p : Field (Torus (F.side m)) (SU N) × Field (Torus (F.side (m + 1))) (SU N) =>
      S.Afld p.1 p.2) :=
  (measurable_Ahat hL S).comp (f := fun p : Field (Torus (F.side m)) (SU N) ×
    Field (Torus (F.side (m + 1))) (SU N) => Uprime S p.2 p.1)
    (measurable_pi_lambda _ fun e => measurable_gaugeLink S e)

theorem measurable_chi_joint (hL : LogRadius N c₁) (hχ : Continuous χ₀)
    (S : EventSetting F m hm1 c₁ χ₀ D) :
    Measurable (fun p : Field (Torus (F.side m)) (SU N) × Field (Torus (F.side (m + 1))) (SU N) =>
      S.chi p.1 p.2) :=
  (measurable_chiHat hL hχ S).comp (f := fun p : Field (Torus (F.side m)) (SU N) ×
    Field (Torus (F.side (m + 1))) (SU N) => Uprime S p.2 p.1)
    (measurable_pi_lambda _ fun e => measurable_gaugeLink S e)

open Classical in
theorem measurable_Bfld (hL : LogRadius N c₁) (S : EventSetting F m hm1 c₁ χ₀ D) :
    Measurable S.Bfld := by
  refine measurable_pi_lambda _ fun e => ?_
  by_cases hc : LinkOfCubeT S.o S.RY e
  · have hw : Measurable (fun V : Field (Torus (F.side (m + 1))) (SU N) => gaugeAct (S.g V) V e) := by
      unfold gaugeAct
      exact (((measurable_pi_apply e.1).comp S.g_meas).mul (measurable_pi_apply e)).mul
        ((measurable_pi_apply e.tgt).comp S.g_meas).inv
    have hl := ((YMFlow.Lib.Misc.measurable_logIte' hL (0 : Lie N)).comp hw).const_smul S.s⁻¹
    have : (fun V : Field (Torus (F.side (m + 1))) (SU N) => S.Bfld V e) = fun V =>
        if V ∈ S.𝒰 then S.s⁻¹ • (fun W : SU N => if absSU W < c₁ then logSU W else (0 : Lie N))
          (gaugeAct (S.g V) V e) else 0 := by
      funext V
      by_cases hV : V ∈ S.𝒰
      · have h1 := (S.event V hV e hc).1
        simp [EventSetting.Bfld, hV, hc, h1]
      · simp [EventSetting.Bfld, hV]
    rw [this]
    exact Measurable.ite S.𝒰_meas hl measurable_const
  · have : (fun V : Field (Torus (F.side (m + 1))) (SU N) => S.Bfld V e) = fun _ => 0 := by
      funext V; simp [EventSetting.Bfld, hc]
    rw [this]; exact measurable_const

/-- **`V ↦ ⟨f⟩(V)` is Borel** for a Borel `f`. -/
theorem measurable_avg (hL : LogRadius N c₁) (hχ : Continuous χ₀) (S : EventSetting F m hm1 c₁ χ₀ D)
    (g : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
    (hg : Measurable (fun p : Field (Torus (F.side m)) (Lie N) ×
      Field (Torus (F.side (m + 1))) (Lie N) => g p.1 p.2)) :
    Measurable (fun V => S.avg g V) := by
  let g' : (Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1))) ×
      Field (Torus (F.side (m + 1))) (SU N) → ℝ := fun q =>
    S.chi q.1.1 q.2 * g (S.Afld q.1.1 q.2) (S.Bfld q.2)
  have hm : Measurable g' := by
    have h1 : Measurable (fun q : (Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1))) ×
        Field (Torus (F.side (m + 1))) (SU N) => (q.1.1, q.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    refine ((measurable_chi_joint hL hχ S).comp h1).mul ?_
    exact hg.comp (((measurable_Afld_joint hL S).comp h1).prodMk
      ((measurable_Bfld hL S).comp measurable_snd))
  have := measurable_integral_condLaw F m hm1 g' hm
  convert this using 2 with V
  simp [EventSetting.avg, g']

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Matrix
variable {N : ℕ}

/-- Fact 2.6(a) for `V ∈ SU(N)`, with the angles reduced to `(-π, π]`. -/
theorem exists_cd (hD : YMFlow.Facts.Calc.DiagStmt N) (V : SU N) :
    ∃ W ∈ unitary (Matrix (Fin N) (Fin N) ℂ), ∃ θ : Fin N → ℝ,
      (∀ j, -Real.pi < θ j ∧ θ j ≤ Real.pi) ∧
        YMFlow.Lib.SUChart.mat V = YMFlow.Lib.SUChart.cd W (fun j => Complex.exp (θ j * Complex.I)) := by
  obtain ⟨W, hW, θ, h⟩ := hD (YMFlow.Lib.SUChart.mat V) (YMFlow.Lib.SUChart.mem_unitary V)
  refine ⟨W, hW, fun j => Complex.arg (Complex.exp (θ j * Complex.I)),
    fun j => ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩, ?_⟩
  simp only [exp_arg_mul_I]
  rw [YMFlow.Lib.SUChart.cd_def]
  exact h

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Matrix

theorem norm_hvec_mul_le (k : Dir → ℝ) (i j : Dir) : ‖hvec k i‖ * ‖hvec k j‖ ≤ hsq k := by
  have h1 := YMFlow.Lib.SUChart.normSq_hvec_le k i
  have h2 := YMFlow.Lib.SUChart.normSq_hvec_le k j
  rw [Complex.normSq_eq_norm_sq] at h1 h2
  nlinarith [norm_nonneg (hvec k i), norm_nonneg (hvec k j), sq_nonneg (‖hvec k i‖ - ‖hvec k j‖)]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow

theorem pair_zero (K : Kern) : K.pair (0 : Field ℤ ℝ) 0 = 0 := by
  simp [Kern.pair, YMFlow.Lib.SUChart.act_zero, l2inner]

theorem gammaSup_nonneg (p : BlockParams) (K : Kern) (g : Field ℤ ℝ) : 0 ≤ gammaSup p K g := by
  unfold gammaSup
  by_cases hb : BddAbove (Set.range fun A : {A : Field ℤ ℝ // FreeL2 p.b A} =>
      2 * l2inner g A.1 - (K.pair A.1 A.1 + l2sq (p.Tb A.1)))
  · refine le_ciSup_of_le hb ⟨0, memℓ2_zero, fun _ _ => rfl⟩ ?_
    simp [l2inner, pair_zero, tb_zero, l2sq_zero]
  · rw [Real.iSup_of_not_bddAbove hb]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {N : ℕ}

/-- The coordinate identity: `exp(log(exp(s(a+b)) exp(-sa))) = exp(s(a+b)) exp(-sa)` gives
`exp(log ·) exp(sa) = exp(s(a+b))`. -/
theorem coord_eq {s : ℝ} {a b : Lie N}
    (h : expSU (logExp s a b) = expSU (s • (a + b)) * expSU (-(s • a))) :
    expSU (logExp s a b) * expSU (s • a) = expSU (s • (a + b)) := by
  rw [h, mul_assoc, YMFlow.Lib.SUChart.expSU_neg_mul, mul_one]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open NormedSpace
open scoped Matrix.Norms.Frobenius
open scoped Matrix
open YMFlow
variable {N : ℕ}

theorem norm_scaleMat_apply {s : ℝ} (hs : 0 ≤ s) (B : Lie N) :
    ‖scaleMat N s B‖ = Real.sqrt N * s * ‖B‖ := by
  rw [scaleMat_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, YMFlow.Lib.SUChart.frob_lie]
  ring

theorem norm_iteratedFDeriv_expScale_le {s : ℝ} (hs : 0 ≤ s) (A : Lie N) {j : ℕ} (hj : 1 ≤ j)
    (Xs : Fin j → Lie N) :
    ‖iteratedFDeriv ℝ j (fun B : Lie N => exp (s • B.mat)) A Xs‖ ≤
      (Real.sqrt N * s) ^ j * ∏ i, ‖Xs i‖ := by
  have h1 := (scaleMat N s).iteratedFDeriv_comp_right (contDiff_exp (N := N) j) A
    (le_refl (j : WithTop ℕ∞))
  have h3 : iteratedFDeriv ℝ j (fun B : Lie N => exp (s • B.mat)) A Xs =
      (iteratedFDeriv ℝ j (fun Z : Matrix (Fin N) (Fin N) ℂ => exp Z) (scaleMat N s A))
        (fun i => scaleMat N s (Xs i)) := congrArg (fun F => F Xs) h1
  rw [h3]
  have hX : star (scaleMat N s A) = -scaleMat N s A := by
    rw [scaleMat_apply, star_smul, YMFlow.Lib.SUChart.lie_star, smul_neg, star_trivial]
  have h2 := (norm_iteratedFDeriv_exp_le hX hj)
  refine ((iteratedFDeriv ℝ j (fun Z : Matrix (Fin N) (Fin N) ℂ => exp Z)
    (scaleMat N s A)).le_opNorm _).trans ?_
  calc _ ≤ 1 * ∏ i, ‖scaleMat N s (Xs i)‖ := by gcongr
    _ = (Real.sqrt N * s) ^ j * ∏ i, ‖Xs i‖ := by
      simp only [norm_scaleMat_apply hs, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, one_mul, mul_pow]

end YMFlow.Lib.Misc
