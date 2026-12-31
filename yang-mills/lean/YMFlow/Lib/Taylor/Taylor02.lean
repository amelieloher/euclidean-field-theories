module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Group.Tannery
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Kernels
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.SUChart.SUChart09
public import YMFlow.Lib.Taylor.Taylor01

/-!
# YMFlow.Lib.Taylor.Taylor02

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Byparts.Grad`
- `YMFlow.M1.Proofs.GradInv`
- `YMFlow.M1.Proofs.Interpolation.Param`
- `YMFlow.M1.Proofs.Jensen.Grad`
- `YMFlow.M1.Proofs.KForm.Term`
- `YMFlow.M1.Proofs.Mixed.Calc`
- `YMFlow.M1.Proofs.PerRule.Local`
- `YMFlow.M1.Proofs.Pointwise.Calc`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ}

/-- `exp(log V) = V` for `V = exp(s(A + t)) exp(-sA)` near `t = 0`. -/
theorem eventually_exp_logExp (hN : 0 < N) {c₁ : ℝ} (hc : LogRadius N c₁) (s : ℝ) (A : Lie N) :
    ∀ᶠ t in nhds (0 : Lie N), expSU (YMFlow.Lib.Misc.logExp s A t) = expSU (s • (A + t)) * expSU (-(s • A)) := by
  have hV : ContinuousAt (fun t : Lie N => expSU (s • (A + t)) * expSU (-(s • A))) 0 :=
    ((YMFlow.Lib.SUChart.continuous_expSU.continuousAt.comp
      ((continuousAt_const.add continuousAt_id).const_smul s))).mul continuousAt_const
  have h0 : absSU (expSU (s • (A + 0)) * expSU (-(s • A))) < c₁ := by
    rw [add_zero, YMFlow.Lib.SUChart.expSU_mul_neg, YMFlow.Lib.SUChart.absSU_one' hN]
    exact hc.1
  have hev := (YMFlow.Lib.Misc.continuous_absSU.continuousAt.comp hV).eventually_lt continuousAt_const
    (by simpa using h0)
  filter_upwards [hev] with t ht
  exact (hc.2.2.1 _ ht).2.1

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ}
variable {R : Type} [CommRing R] [DecidableEq R]

omit [CommRing R] in
/-- Near `t = 0`: `U[e := exp(s(a₀+t))] = exp(YMFlow.Lib.Misc.logExp s a₀ t at e) U[e := exp(sa₀)]`. -/
theorem eventually_update_eq (hN : 0 < N) {c₁ : ℝ} (hc : LogRadius N c₁) (U : Field R (SU N))
    (e : Link R) (s : ℝ) (a₀ : Lie N) :
    ∀ᶠ t in nhds (0 : Lie N), Function.update U e (expSU (s • (a₀ + t))) =
      expMul (atLink e (YMFlow.Lib.Misc.logExp s a₀ t)) (Function.update U e (expSU (s • a₀))) := by
  filter_upwards [eventually_exp_logExp hN hc s a₀] with t ht
  funext e''
  unfold expMul atLink
  by_cases h : e'' = e
  · subst h
    simp only [Function.update_self, Pi.single_eq_same]
    rw [ht, mul_assoc, YMFlow.Lib.SUChart.expSU_neg_mul, mul_one]
  · simp only [Function.update_of_ne h, Pi.single_eq_of_ne h, YMFlow.Lib.SUChart.expSU_zero', one_mul]

omit [CommRing R] in
/-- **The chain rule** (multiplicative to additive): if the multiplicative slice at
`U₀ = U[e := exp(sa₀)]` is differentiable at `0` and `YMFlow.Lib.Misc.logExp s a₀` is differentiable at `0`, the
additive slice is differentiable at `a₀`, with the derivative `D(mslice)(0) ∘ D(YMFlow.Lib.Misc.logExp s a₀)(0)`. -/
theorem hasFDerivAt_aslice (hN : 0 < N) {c₁ : ℝ} (hc : LogRadius N c₁) {G : Field R (SU N) → ℝ}
    (U : Field R (SU N)) (e : Link R) (s : ℝ) (a₀ : Lie N)
    (hm : DifferentiableAt ℝ (mslice G (Function.update U e (expSU (s • a₀))) e) 0)
    (hl : DifferentiableAt ℝ (YMFlow.Lib.Misc.logExp s a₀) 0) :
    HasFDerivAt (aslice G U e s)
      ((fderiv ℝ (mslice G (Function.update U e (expSU (s • a₀))) e) 0).comp
        (fderiv ℝ (YMFlow.Lib.Misc.logExp s a₀) 0)) a₀ := by
  set U₀ := Function.update U e (expSU (s • a₀))
  have hm' : HasFDerivAt (mslice G U₀ e) (fderiv ℝ (mslice G U₀ e) 0) (YMFlow.Lib.Misc.logExp s a₀ 0) := by
    rw [logExp_zero hc]
    exact hm.hasFDerivAt
  have hcomp := hm'.comp (0 : Lie N) hl.hasFDerivAt
  -- `t ↦ aslice (a₀ + t)` agrees with `mslice ∘ YMFlow.Lib.Misc.logExp` near `0`
  have hloc : (fun t => aslice G U e s (a₀ + t)) =ᶠ[nhds 0] (mslice G U₀ e ∘ YMFlow.Lib.Misc.logExp s a₀) := by
    filter_upwards [eventually_update_eq hN hc U e s a₀] with t ht
    simp only [aslice, Function.comp, mslice]
    rw [ht]
  have h1 := hcomp.congr_of_eventuallyEq hloc
  -- shift to `a₀`
  have hsub : HasFDerivAt (fun a : Lie N => a - a₀) (ContinuousLinearMap.id ℝ (Lie N)) a₀ :=
    (hasFDerivAt_id a₀).sub_const a₀
  have h1' : HasFDerivAt (fun t => aslice G U e s (a₀ + t))
      ((fderiv ℝ (mslice G U₀ e) 0).comp (fderiv ℝ (YMFlow.Lib.Misc.logExp s a₀) 0)) (a₀ - a₀) := by
    rwa [sub_self]
  have h2 := HasFDerivAt.comp (g := fun t => aslice G U e s (a₀ + t)) (f := fun a => a - a₀) a₀
    h1' hsub
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun a => ?_)
  simp [Function.comp]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ}
open scoped Matrix.Norms.Frobenius
variable {R : Type} [CommRing R] [DecidableEq R]

omit [CommRing R] in
/-- **The converse chain rule** (additive to multiplicative): if `‖s a₀‖ < c₁` and the additive slice is
differentiable at `a₀`, the multiplicative slice at `U[e := exp(sa₀)]` is differentiable at `0`. -/
theorem differentiableAt_mslice (hE : Facts.Calc.ExpBoundsStmt N) {c₁ : ℝ} (hc : LogRadius N c₁)
    (habs : ∀ A : Lie N, absSU (expSU A) ≤ ‖A‖) {G : Field R (SU N) → ℝ} (U : Field R (SU N))
    (e : Link R) {s : ℝ} (hs : 0 < s) (a₀ : Lie N) (ha₀ : ‖s • a₀‖ < c₁)
    (hg : DifferentiableAt ℝ (aslice G U e s) a₀) :
    DifferentiableAt ℝ (mslice G (Function.update U e (expSU (s • a₀))) e) 0 := by
  obtain ⟨logMat, -, -, hlog⟩ := hc.2.2.2.2
  set V := expSU (s • a₀) with hV
  have hV1 : absSU V < c₁ := (habs _).trans_lt ha₀
  -- the curve `W Y = exp(Y) V` stays in `{|W| < c₁}` near `0`
  have hW : ContinuousAt (fun Y : Lie N => expSU Y * V) 0 :=
    (YMFlow.Lib.SUChart.continuous_expSU.continuousAt).mul continuousAt_const
  have hev : ∀ᶠ Y in nhds (0 : Lie N), absSU (expSU Y * V) < c₁ := by
    have h0 : absSU (expSU (0 : Lie N) * V) < c₁ := by rwa [YMFlow.Lib.SUChart.expSU_zero', one_mul]
    exact (YMFlow.Lib.Misc.continuous_absSU.continuousAt.comp hW).eventually_lt continuousAt_const h0
  -- the coordinate `ℓ Y = s⁻¹ log(exp(Y) V) - a₀`
  set ℓ : Lie N → Lie N := fun Y => s⁻¹ • skewCLM (logMat ((expSU Y * V : SU N) :
    Matrix (Fin N) (Fin N) ℂ)) - a₀ with hℓ
  have hmat : ∀ Y : Lie N, ((expSU Y * V : SU N) : Matrix (Fin N) (Fin N) ℂ) =
      ((expSU ((1 : ℝ) • Y) : SU N) : Matrix (Fin N) (Fin N) ℂ) * (V : Matrix (Fin N) (Fin N) ℂ) := by
    intro Y; rw [one_smul]; rfl
  have hexpd : DifferentiableAt ℝ (fun Y : Lie N =>
      ((expSU Y * V : SU N) : Matrix (Fin N) (Fin N) ℂ)) 0 := by
    simp_rw [hmat]
    have := ((hE.2 1 le_rfl).1 1 one_pos 0).1.differentiableAt one_ne_zero
    exact this.mul_const _
  have hlogd : DifferentiableAt ℝ logMat (((expSU 0 * V : SU N)) : Matrix (Fin N) (Fin N) ℂ) := by
    rw [YMFlow.Lib.SUChart.expSU_zero', one_mul]
    exact ((hlog V hV1).2.2).differentiableAt (by simp)
  have hℓd : DifferentiableAt ℝ ℓ 0 :=
    ((skewCLM.differentiableAt.comp 0 (hlogd.comp 0 hexpd)).const_smul s⁻¹).sub_const a₀
  -- on `{|W| < c₁}`, `s • (a₀ + ℓ Y) = log(exp(Y) V)`
  have hlogW : ∀ W : SU N, absSU W < c₁ →
      skewCLM (logMat (W : Matrix (Fin N) (Fin N) ℂ)) = logSU W := by
    intro W hW'
    rw [(hlog W hW').2.1, skewCLM_mat]
  have hsℓ : ∀ Y, absSU (expSU Y * V) < c₁ → s • (a₀ + ℓ Y) = logSU (expSU Y * V) := by
    intro Y hY
    simp only [hℓ, add_sub_cancel, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    exact hlogW _ hY
  have hℓ0 : ℓ 0 = 0 := by
    have h1 : s • (a₀ + ℓ 0) = s • a₀ := by
      rw [hsℓ 0 (by rwa [YMFlow.Lib.SUChart.expSU_zero', one_mul]), YMFlow.Lib.SUChart.expSU_zero', one_mul, hV]
      exact hc.2.2.2.1 _ ha₀
    have h2 := congrArg (fun X => s⁻¹ • X) h1
    simp only [smul_smul, inv_mul_cancel₀ hs.ne', one_smul] at h2
    simpa using h2
  -- the multiplicative slice is the additive slice composed with `a₀ + ℓ`
  have hloc : mslice G (Function.update U e V) e =ᶠ[nhds 0] fun Y => aslice G U e s (a₀ + ℓ Y) := by
    filter_upwards [hev] with Y hY
    simp only [mslice, aslice, expMul_update]
    rw [hsℓ Y hY, (hc.2.2.1 _ hY).2.1]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hloc
  have hg' : DifferentiableAt ℝ (aslice G U e s) (a₀ + ℓ 0) := by rwa [hℓ0, add_zero]
  exact DifferentiableAt.comp (g := aslice G U e s) (f := fun Y => a₀ + ℓ Y) 0 hg'
    (hℓd.const_add a₀)

omit [CommRing R] in
/-- The `C¹` chain rule: `C¹` multiplicative slice and `C¹` `YMFlow.Lib.Misc.logExp` give a `C¹` additive slice. -/
theorem contDiffAt_aslice (hN : 0 < N) {c₁ : ℝ} (hc : LogRadius N c₁) {G : Field R (SU N) → ℝ}
    (U : Field R (SU N)) (e : Link R) (s : ℝ) (a₀ : Lie N)
    (hm : ContDiffAt ℝ 1 (mslice G (Function.update U e (expSU (s • a₀))) e) 0)
    (hl : ContDiffAt ℝ 1 (YMFlow.Lib.Misc.logExp s a₀) 0) : ContDiffAt ℝ 1 (aslice G U e s) a₀ := by
  set U₀ := Function.update U e (expSU (s • a₀))
  have hm' : ContDiffAt ℝ 1 (mslice G U₀ e) (YMFlow.Lib.Misc.logExp s a₀ 0) := by
    rw [logExp_zero hc]; exact hm
  have hcomp := hm'.comp (0 : Lie N) hl
  have hloc : (fun t => aslice G U e s (a₀ + t)) =ᶠ[nhds 0] (mslice G U₀ e ∘ YMFlow.Lib.Misc.logExp s a₀) := by
    filter_upwards [eventually_update_eq hN hc U e s a₀] with t ht
    simp only [aslice, Function.comp, mslice]
    rw [ht]
  have h1 := hcomp.congr_of_eventuallyEq hloc
  have h1' : ContDiffAt ℝ 1 (fun t => aslice G U e s (a₀ + t)) (a₀ - a₀) := by
    rwa [sub_self]
  have h2 := ContDiffAt.comp (g := fun t => aslice G U e s (a₀ + t)) (f := fun a => a - a₀) a₀ h1'
    (contDiffAt_id.sub contDiffAt_const)
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun a => ?_)
  simp [Function.comp]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped ENNReal NNReal
open _root_.YMFlow
variable {N : ℕ}

theorem dom_summable {d : ℕ} (P : Poly N d) (ν : ℝ) (hν : 0 < ν) (hP : P.wnorm ν ≠ ⊤) (l m : ℕ) :
    Summable fun es : Fin l → Link ℤ => ‖P.coef l es‖ * (1 + (tupleRadius es : ℝ)) ^ m := by
  by_cases hl : l ≤ d
  · have hle : (∑' es : Fin l → Link ℤ,
        ENNReal.ofReal (Real.exp (ν * tupleRadius es)) * (‖P.coef l es‖₊ : ℝ≥0∞)) ≤ P.wnorm ν := by
      unfold Poly.wnorm
      exact Finset.single_le_sum (f := fun l => ∑' es : Fin l → Link ℤ,
        ENNReal.ofReal (Real.exp (ν * tupleRadius es)) * (‖P.coef l es‖₊ : ℝ≥0∞))
        (fun _ _ => zero_le) (Finset.mem_range.2 (by omega))
    have hne := ne_top_of_le_ne_top hP hle
    have h1 : (∑' es : Fin l → Link ℤ, (((Real.exp (ν * tupleRadius es)).toNNReal * ‖P.coef l es‖₊ :
        ℝ≥0) : ℝ≥0∞)) ≠ ⊤ := by
      convert hne using 3 with es
      rw [ENNReal.coe_mul]
      rfl
    have h2 := (NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 h1))
    have h3 : Summable fun es : Fin l → Link ℤ => Real.exp (ν * tupleRadius es) * ‖P.coef l es‖ := by
      refine h2.congr fun es => ?_
      simp only [NNReal.coe_mul, Real.coe_toNNReal _ (Real.exp_pos _).le, coe_nnnorm]
    refine Summable.of_nonneg_of_le (fun es => by positivity) (fun es => ?_)
      (h3.mul_left (m.factorial * Real.exp ν / ν ^ m))
    have := YMFlow.Lib.Misc.pow_le_exp ν hν m (tupleRadius es : ℝ) (by positivity)
    calc ‖P.coef l es‖ * (1 + (tupleRadius es : ℝ)) ^ m
        ≤ ‖P.coef l es‖ * ((m.factorial * Real.exp ν / ν ^ m) * Real.exp (ν * tupleRadius es)) := by
          gcongr
      _ = _ := by ring
  · have h0 : ∀ es, P.coef l es = 0 := fun es => by rw [P.coef_eq_zero l (by omega)]; rfl
    refine (summable_zero : Summable fun _ : Fin l → Link ℤ => (0 : ℝ)).congr fun es => ?_
    have h1 : ‖P.coef l es‖ = 0 := by rw [h0 es]; exact ContinuousMultilinearMap.opNorm_zero
    rw [h1, zero_mul]

theorem term_le_GradInv {l : ℕ} (F : Form N l) (es : Fin l → Link ℤ) (v : Fin l → Lie N) (K : ℝ) (q : ℕ)
    (hv : ∀ i, ‖v i‖ ≤ K * (1 + (tupleRadius es : ℝ)) ^ q) :
    |F es v| ≤ ‖F es‖ * (K ^ l * (1 + (tupleRadius es : ℝ)) ^ (q * l)) := by
  have h1 : |F es v| ≤ ‖F es‖ * ∏ i, ‖v i‖ := (Real.norm_eq_abs _).symm.le.trans ((F es).le_opNorm v)
  refine h1.trans ?_
  gcongr
  calc ∏ i, ‖v i‖ ≤ ∏ _i : Fin l, K * (1 + (tupleRadius es : ℝ)) ^ q :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hv i)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul]

theorem le_radius {l : ℕ} (es : Fin l → Link ℤ) (i : Fin l) :
    (pdist (es i).1 0 : ℝ) ≤ tupleRadius es := by
  exact_mod_cast Finset.le_sup (f := fun i => pdist (es i).1 0) (Finset.mem_univ i)

theorem bound_summable {d : ℕ} (P : Poly N d) (ν : ℝ) (hν : 0 < ν) (hP : P.wnorm ν ≠ ⊤) (l : ℕ)
    (K : ℝ) (q : ℕ) :
    Summable fun es : Fin l → Link ℤ =>
      ‖P.coef l es‖ * (K ^ l * (1 + (tupleRadius es : ℝ)) ^ (q * l)) :=
  ((dom_summable P ν hν hP l (q * l)).mul_left (K ^ l)).congr fun es => by ring

theorem field_term_le {l : ℕ} (F : Form N l) (es : Fin l → Link ℤ) (G : Field ℤ (Lie N)) (K : ℝ)
    (q : ℕ) (hK : 0 ≤ K) (hG : ∀ e, ‖G e‖ ≤ K * (1 + (pdist e.1 0 : ℝ)) ^ q) :
    |F es (fun i => G (es i))| ≤ ‖F es‖ * (K ^ l * (1 + (tupleRadius es : ℝ)) ^ (q * l)) := by
  refine YMFlow.Lib.Taylor.term_le_GradInv F es _ K q fun i => (hG _).trans ?_
  have h1 : (1 + (pdist (es i).1 0 : ℝ)) ≤ 1 + (tupleRadius es : ℝ) := by linarith [le_radius es i]
  have h2 : 0 ≤ 1 + (pdist (es i).1 0 : ℝ) := by positivity
  gcongr

theorem absConv_of_bound {d : ℕ} (P : Poly N d) (ν : ℝ) (hν : 0 < ν) (hP : P.wnorm ν ≠ ⊤)
    (A : Field ℤ (Lie N)) (K : ℝ) (q : ℕ) (hK : 0 ≤ K)
    (hA : ∀ e, ‖A e‖ ≤ K * (1 + (pdist e.1 0 : ℝ)) ^ q) : P.AbsConv A := fun l =>
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun es => field_term_le (P.coef l) es A K q hK hA) (bound_summable P ν hν hP l K q)

theorem growsPoly_nonneg {A : Field ℤ (Lie N)} (h : GrowsPoly A) :
    ∃ (K : ℝ) (q : ℕ), 0 ≤ K ∧ ∀ e, ‖A e‖ ≤ K * (1 + (pdist e.1 0 : ℝ)) ^ q := by
  obtain ⟨C, q, hC⟩ := h
  exact ⟨max C 0, q, le_max_right _ _, fun e => (hC e).trans (by gcongr; exact le_max_left _ _)⟩

theorem grad_bound (ψ : Pt ℤ → Lie N) (C : ℝ) (hC : 0 ≤ C) (q : ℕ)
    (h : ∀ x, ‖ψ x‖ ≤ C * (1 + (pdist x 0 : ℝ)) ^ q) (e : Link ℤ) :
    ‖grad ψ e‖ ≤ (2 * 2 ^ q * C) * (1 + (pdist e.1 0 : ℝ)) ^ q := by
  set t : ℝ := (pdist e.1 0 : ℝ) with ht
  have h0 : 0 ≤ t := by positivity
  have h1 : ‖ψ e.tgt‖ ≤ C * 2 ^ q * (1 + t) ^ q := by
    refine (h _).trans ?_
    have : (1 + (pdist e.tgt 0 : ℝ)) ≤ 2 * (1 + t) := by
      have hn : ((pdist e.tgt 0 : ℕ) : ℝ) ≤ ((pdist e.1 0 + 1 : ℕ) : ℝ) := by
        exact_mod_cast YMFlow.Lib.LatticeSym.pdist_tgt e
      push_cast at hn
      linarith
    calc C * (1 + (pdist e.tgt 0 : ℝ)) ^ q ≤ C * (2 * (1 + t)) ^ q := by gcongr
      _ = _ := by rw [mul_pow]; ring
  have h2 : ‖ψ e.1‖ ≤ C * 2 ^ q * (1 + t) ^ q := by
    refine (h _).trans ?_
    have : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
    have : 0 ≤ C * (1 + t) ^ q := by positivity
    nlinarith
  calc ‖grad ψ e‖ = ‖ψ e.tgt - ψ e.1‖ := rfl
    _ ≤ ‖ψ e.tgt‖ + ‖ψ e.1‖ := norm_sub_le _ _
    _ ≤ _ := by nlinarith

theorem tsum_eq_box {l : ℕ} (F : Form N l) (S : Finset (Link ℤ)) (C : Fin l → (Link ℤ →₀ Lie N))
    (h : ∀ i, (C i).support ⊆ S) :
    ∑' es : Fin l → Link ℤ, F es (fun i => C i (es i)) =
      ∑ es ∈ Fintype.piFinset (fun _ : Fin l => S), F es (fun i => C i (es i)) := by
  refine tsum_eq_sum fun es hes => ?_
  obtain ⟨i, hi⟩ : ∃ i, es i ∉ S := by
    by_contra hc
    push Not at hc
    exact hes (Fintype.mem_piFinset.2 hc)
  exact (F es).map_coord_zero i (Finsupp.notMem_support_iff.1 fun hm => hi (h i hm))

theorem evalFin_eq_box {l : ℕ} (F : Form N l) (S : Finset (Link ℤ)) (C : Fin l → (Link ℤ →₀ Lie N))
    (h : ∀ i, (C i).support ⊆ S) :
    F.evalFin C = ∑ es ∈ Fintype.piFinset (fun _ : Fin l => S), F es (fun i => C i (es i)) := by
  unfold Form.evalFin
  refine Finset.sum_subset (fun es hes => ?_) fun es _ hes => ?_
  · rw [Fintype.mem_piFinset] at hes ⊢
    exact fun i => h i (hes i)
  · obtain ⟨i, hi⟩ : ∃ i, es i ∉ (C i).support := by
      by_contra hc
      push Not at hc
      exact hes (Fintype.mem_piFinset.2 hc)
    exact (F es).map_coord_zero i (Finsupp.notMem_support_iff.1 hi)

theorem box_update_add {l : ℕ} (F : Form N l) (S : Finset (Link ℤ)) (C : Fin l → (Link ℤ →₀ Lie N))
    (i : Fin l) (a b : Link ℤ →₀ Lie N) :
    ∑ es ∈ Fintype.piFinset (fun _ : Fin l => S),
        F es (fun j => Function.update C i (a + b) j (es j)) =
      ∑ es ∈ Fintype.piFinset (fun _ : Fin l => S), F es (fun j => Function.update C i a j (es j)) +
      ∑ es ∈ Fintype.piFinset (fun _ : Fin l => S), F es (fun j => Function.update C i b j (es j)) := by
  classical
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun es _ => ?_
  have key : ∀ f : Link ℤ →₀ Lie N, (fun j => Function.update C i f j (es j)) =
      Function.update (fun j => C j (es j)) i (f (es i)) := by
    intro f
    funext j
    by_cases h : j = i
    · subst h
      simp
    · simp [Function.update_of_ne h]
  rw [key, key, key, Finsupp.add_apply, (F es).map_update_add]

theorem finite_inv {l : ℕ} (F : Form N l) (hF : F.VanishesOnGrad) (a : Link ℤ →₀ Lie N)
    (φ : Pt ℤ →₀ Lie N) :
    ∑' es : Fin l → Link ℤ, F es (fun i => a (es i) + grad (⇑φ) (es i)) =
      ∑' es : Fin l → Link ℤ, F es (fun i => a (es i)) := by
  classical
  set g := gradFin φ with hg
  set S := a.support ∪ g.support with hS
  have hag : a.support ⊆ S := Finset.subset_union_left
  have hgg : g.support ⊆ S := Finset.subset_union_right
  have hsum : (a + g).support ⊆ S := Finsupp.support_add.trans (Finset.union_subset hag hgg)
  let H : Finset (Fin l) → Fin l → (Link ℤ →₀ Lie N) := fun T j => if j ∈ T then a + g else a
  have hH : ∀ T j, (H T j).support ⊆ S := by
    intro T j
    by_cases h : j ∈ T
    · simpa [H, h] using hsum
    · simpa [H, h] using hag
  have key : ∀ T, ∑ es ∈ Fintype.piFinset (fun _ : Fin l => S), F es (fun j => H T j (es j)) =
      ∑ es ∈ Fintype.piFinset (fun _ : Fin l => S), F es (fun j => H ∅ j (es j)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => rfl
    | insert x T hx ih =>
      have e1 : H (insert x T) = Function.update (H T) x (a + g) := by
        funext j
        by_cases h : j = x
        · subst h
          simp [H]
        · simp [H, h]
      have e2 : Function.update (H T) x a = H T := by
        apply Function.update_eq_self_iff.2
        simp [H, hx]
      have e3 : ∑ es ∈ Fintype.piFinset (fun _ : Fin l => S),
          F es (fun j => Function.update (H T) x g j (es j)) = 0 := by
        rw [← evalFin_eq_box F S]
        · exact hF (H T) x φ
        · intro j
          by_cases h : j = x
          · subst h
            simpa using hgg
          · simpa [Function.update_of_ne h] using hH T j
      rw [e1, box_update_add, e2, e3, add_zero]
      exact ih
  have hL : ∑' es : Fin l → Link ℤ, F es (fun i => a (es i) + grad (⇑φ) (es i)) =
      ∑' es : Fin l → Link ℤ, F es (fun i => H Finset.univ i (es i)) := by
    refine tsum_congr fun es => ?_
    congr 1
    funext i
    simp [H, hg, gradFin_apply]
  have hR : ∑' es : Fin l → Link ℤ, F es (fun i => a (es i)) =
      ∑' es : Fin l → Link ℤ, F es (fun i => H ∅ i (es i)) := by
    refine tsum_congr fun es => ?_
    simp [H]
  rw [hL, hR, tsum_eq_box F S _ (hH _), tsum_eq_box F S _ (hH _)]
  exact key _

theorem mem_Icc_of_pdist {x : Pt ℤ} {R : ℕ} (h : pdist x 0 ≤ R) (j : Dir) :
    x j ∈ Finset.Icc (-(R : ℤ)) R := by
  have h1 : CoordAbs.cabs ((x - 0) j) ≤ Finset.univ.sup fun i => CoordAbs.cabs ((x - 0) i) :=
    Finset.le_sup (f := fun i => CoordAbs.cabs ((x - 0) i)) (Finset.mem_univ j)
  have h2 : CoordAbs.cabs ((x - 0) j) ≤ R := h1.trans h
  simp only [Pi.sub_apply, Pi.zero_apply, sub_zero] at h2
  change Int.natAbs _ ≤ _ at h2
  rw [Finset.mem_Icc]
  omega

theorem exists_cut_links (f : Link ℤ → Lie N) (R : ℕ) :
    ∃ a : Link ℤ →₀ Lie N, ∀ e, a e = if pdist e.1 0 ≤ R then f e else 0 := by
  classical
  refine ⟨Finsupp.onFinset (ballLinks R) (fun e => if pdist e.1 0 ≤ R then f e else 0) ?_,
    fun e => rfl⟩
  intro e he
  have h : pdist e.1 0 ≤ R := by
    by_contra h
    exact he (if_neg h)
  simp only [ballLinks, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_univ, and_true]
  exact mem_Icc_of_pdist h

theorem exists_cut_pts (f : Pt ℤ → Lie N) (R : ℕ) :
    ∃ a : Pt ℤ →₀ Lie N, ∀ x, a x = if pdist x 0 ≤ R then f x else 0 := by
  classical
  refine ⟨Finsupp.onFinset (Fintype.piFinset fun _ : Dir => Finset.Icc (-(R : ℤ)) R)
    (fun x => if pdist x 0 ≤ R then f x else 0) ?_, fun x => rfl⟩
  intro x hx
  have h : pdist x 0 ≤ R := by
    by_contra h
    exact hx (if_neg h)
  exact Fintype.mem_piFinset.2 (mem_Icc_of_pdist h)

theorem tendsto_box {d : ℕ} (P : Poly N d) (ν : ℝ) (hν : 0 < ν) (hP : P.wnorm ν ≠ ⊤) (l : ℕ)
    (K : ℝ) (q : ℕ) (hK : 0 ≤ K) (G : ℕ → Field ℤ (Lie N)) (G' : Field ℤ (Lie N))
    (hb : ∀ R e, ‖G R e‖ ≤ K * (1 + (pdist e.1 0 : ℝ)) ^ q)
    (hlim : ∀ e, ∀ᶠ R in Filter.atTop, G R e = G' e) :
    Filter.Tendsto (fun R => ∑' es : Fin l → Link ℤ, P.coef l es (fun i => G R (es i)))
      Filter.atTop (nhds (∑' es : Fin l → Link ℤ, P.coef l es (fun i => G' (es i)))) := by
  refine tendsto_tsum_of_dominated_convergence (bound_summable P ν hν hP l K q) (fun es => ?_)
    (Filter.Eventually.of_forall fun R es => ?_)
  · have h : ∀ᶠ R in Filter.atTop, ∀ i, G R (es i) = G' (es i) :=
      Filter.eventually_all.2 fun i => hlim (es i)
    refine tendsto_const_nhds.congr' (h.mono fun R hR => ?_)
    simp only [hR]
  · rw [Real.norm_eq_abs]
    exact field_term_le (P.coef l) es (G R) K q hK (hb R)

theorem add_bound {A B : Field ℤ (Lie N)} {K₁ K₂ : ℝ} {q₁ q₂ : ℕ} (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂)
    (hA : ∀ e, ‖A e‖ ≤ K₁ * (1 + (pdist e.1 0 : ℝ)) ^ q₁)
    (hB : ∀ e, ‖B e‖ ≤ K₂ * (1 + (pdist e.1 0 : ℝ)) ^ q₂) (e : Link ℤ) :
    ‖A e + B e‖ ≤ (K₁ + K₂) * (1 + (pdist e.1 0 : ℝ)) ^ (max q₁ q₂) := by
  have h0 : (1 : ℝ) ≤ 1 + (pdist e.1 0 : ℝ) := by simp
  have e1 : (1 + (pdist e.1 0 : ℝ)) ^ q₁ ≤ (1 + (pdist e.1 0 : ℝ)) ^ (max q₁ q₂) :=
    pow_le_pow_right₀ h0 (le_max_left _ _)
  have e2 : (1 + (pdist e.1 0 : ℝ)) ^ q₂ ≤ (1 + (pdist e.1 0 : ℝ)) ^ (max q₁ q₂) :=
    pow_le_pow_right₀ h0 (le_max_right _ _)
  calc ‖A e + B e‖ ≤ ‖A e‖ + ‖B e‖ := norm_add_le _ _
    _ ≤ K₁ * (1 + (pdist e.1 0 : ℝ)) ^ q₁ + K₂ * (1 + (pdist e.1 0 : ℝ)) ^ q₂ := add_le_add (hA e) (hB e)
    _ ≤ _ := by nlinarith

theorem tsum_eq {d : ℕ} (P : Poly N d) (ν : ℝ) (hν : 0 < ν) (hP : P.wnorm ν ≠ ⊤)
    (hV : P.VanishesOnGrad) (A : Field ℤ (Lie N)) (K : ℝ) (q : ℕ) (hK : 0 ≤ K)
    (hA : ∀ e, ‖A e‖ ≤ K * (1 + (pdist e.1 0 : ℝ)) ^ q) (ψ : Pt ℤ → Lie N) (C : ℝ) (q' : ℕ)
    (hC : 0 ≤ C) (hψ : ∀ x, ‖ψ x‖ ≤ C * (1 + (pdist x 0 : ℝ)) ^ q') (l : ℕ) :
    ∑' es : Fin l → Link ℤ, P.coef l es (fun i => (A + grad ψ) (es i)) =
      ∑' es : Fin l → Link ℤ, P.coef l es (fun i => A (es i)) := by
  choose a ha using fun R : ℕ => exists_cut_links A R
  choose φ hφ using fun R : ℕ => exists_cut_pts ψ R
  have hK2 : 0 ≤ 2 * 2 ^ q' * C := by positivity
  have haR : ∀ R e, ‖a R e‖ ≤ K * (1 + (pdist e.1 0 : ℝ)) ^ q := by
    intro R e
    rw [ha R e]
    split_ifs
    · exact hA e
    · rw [norm_zero]
      positivity
  have hφR : ∀ R x, ‖φ R x‖ ≤ C * (1 + (pdist x 0 : ℝ)) ^ q' := by
    intro R x
    rw [hφ R x]
    split_ifs
    · exact hψ x
    · rw [norm_zero]
      positivity
  have hGA : Filter.Tendsto (fun R => ∑' es : Fin l → Link ℤ, P.coef l es (fun i => a R (es i)))
      Filter.atTop (nhds (∑' es : Fin l → Link ℤ, P.coef l es (fun i => A (es i)))) := by
    refine tendsto_box P ν hν hP l K q hK (fun R => ⇑(a R)) A haR fun e => ?_
    filter_upwards [Filter.eventually_ge_atTop (pdist e.1 0)] with R hR
    rw [ha R e, if_pos hR]
  have hGB : Filter.Tendsto (fun R => ∑' es : Fin l → Link ℤ,
      P.coef l es (fun i => a R (es i) + grad (⇑(φ R)) (es i))) Filter.atTop
      (nhds (∑' es : Fin l → Link ℤ, P.coef l es (fun i => (A + grad ψ) (es i)))) := by
    refine tendsto_box P ν hν hP l (K + 2 * 2 ^ q' * C) (max q q') (by positivity)
      (fun R e => a R e + grad (⇑(φ R)) e) (A + grad ψ)
      (fun R e => add_bound hK hK2 (haR R) (grad_bound (⇑(φ R)) C hC q' (hφR R)) e) fun e => ?_
    filter_upwards [Filter.eventually_ge_atTop (pdist e.1 0 + 1)] with R hR
    have h1 : pdist e.1 0 ≤ R := by omega
    have h2 : pdist e.tgt 0 ≤ R := (YMFlow.Lib.LatticeSym.pdist_tgt e).trans hR
    simp only [Pi.add_apply, grad, ha R e, hφ R, if_pos h1, if_pos h2]
  have heq : (fun R => ∑' es : Fin l → Link ℤ,
      P.coef l es (fun i => a R (es i) + grad (⇑(φ R)) (es i))) =
      fun R => ∑' es : Fin l → Link ℤ, P.coef l es (fun i => a R (es i)) :=
    funext fun R => finite_inv (P.coef l) (hV l) (a R) (φ R)
  rw [heq] at hGB
  exact tendsto_nhds_unique hGB hGA

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open MeasureTheory ProbabilityTheory Set Metric
variable {ι : Type} [Fintype ι] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- `‖Ψ w‖ ≤ C (1 + ‖w‖)^q`. -/
def PB {V : Type} [NormedAddCommGroup V] (Ψ : W → V) (C : ℝ) (q : ℕ) : Prop :=
  ∀ w, ‖Ψ w‖ ≤ C * (1 + ‖w‖) ^ q

/-- The interpolated point `θA + (1-θ)J + √(1-θ²) T x`. -/
def XX (A J : W) (T : EuclideanSpace ℝ ι →L[ℝ] W) (θ : ℝ) (x : EuclideanSpace ℝ ι) : W :=
  θ • A + (1 - θ) • J + Real.sqrt (1 - θ ^ 2) • T x

theorem integrable_poly (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] (q : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ ι => (1 + ‖x‖) ^ q) μ := by
  have h : ∀ x : EuclideanSpace ℝ ι,
      (1 + ‖x‖) ^ q = ∑ k ∈ Finset.range (q + 1), ‖x‖ ^ k * (q.choose k : ℝ) := by
    intro x
    rw [add_comm, add_pow]
    simp
  simp_rw [h]
  refine integrable_finsetSum _ fun k _ => ?_
  refine Integrable.mul_const ?_ _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact (IsGaussian.memLp_id μ (k : ENNReal) (by simp)).integrable_norm_pow hk.ne'

theorem integrable_of_poly {V : Type} [NormedAddCommGroup V] (μ : Measure (EuclideanSpace ℝ ι))
    [IsGaussian μ] {g : EuclideanSpace ℝ ι → V} (hg : AEStronglyMeasurable g μ) (C : ℝ) (q : ℕ)
    (hb : ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖) ^ q) : Integrable g μ :=
  ((integrable_poly μ q).const_mul C).mono' hg (ae_of_all _ hb)

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open MeasureTheory ProbabilityTheory Set Metric
variable {ι : Type} [Fintype ι] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable (A J : W) (T : EuclideanSpace ℝ ι →L[ℝ] W)

omit [Fintype ι] in
theorem continuous_XX_x (θ : ℝ) : Continuous (XX A J T θ) := by
  unfold XX; fun_prop

omit [Fintype ι] in
theorem continuous_XX_θ (x : EuclideanSpace ℝ ι) : Continuous (fun θ => XX A J T θ x) := by
  unfold XX; fun_prop

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open MeasureTheory ProbabilityTheory Set Metric
variable {ι : Type} [Fintype ι] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable (A J : W) (T : EuclideanSpace ℝ ι →L[ℝ] W)
variable {A J T}

theorem norm_XX_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (x : EuclideanSpace ℝ ι) :
    ‖XX A J T θ x‖ ≤ ‖A‖ + ‖J‖ + ‖T‖ * ‖x‖ := by
  unfold XX
  have hs : Real.sqrt (1 - θ ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith
  have hs0 : 0 ≤ Real.sqrt (1 - θ ^ 2) := Real.sqrt_nonneg _
  calc ‖θ • A + (1 - θ) • J + Real.sqrt (1 - θ ^ 2) • T x‖
      ≤ ‖θ • A‖ + ‖(1 - θ) • J‖ + ‖Real.sqrt (1 - θ ^ 2) • T x‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ ‖A‖ + ‖J‖ + ‖T‖ * ‖x‖ := by
        rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (by linarith),
          Real.norm_of_nonneg hs0]
        have h2 : ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
        have h3 : θ * ‖A‖ ≤ ‖A‖ := by nlinarith [norm_nonneg A]
        have h4 : (1 - θ) * ‖J‖ ≤ ‖J‖ := by nlinarith [norm_nonneg J]
        have h5 : Real.sqrt (1 - θ ^ 2) * ‖T x‖ ≤ ‖T‖ * ‖x‖ := by
          calc Real.sqrt (1 - θ ^ 2) * ‖T x‖ ≤ 1 * ‖T x‖ := by gcongr
            _ ≤ _ := by linarith
        linarith

theorem PB_XX {V : Type} [NormedAddCommGroup V] {Ψ : W → V} {C : ℝ} {q : ℕ} (hΨ : PB Ψ C q)
    {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {R : ℝ} (hR : ‖A‖ + ‖J‖ + ‖T‖ ≤ R)
    (x : EuclideanSpace ℝ ι) :
    ‖Ψ (XX A J T θ x)‖ ≤ C * ((1 + R) ^ q * (1 + ‖x‖) ^ q) := by
  have hC : 0 ≤ C := by
    have := hΨ 0
    simp at this
    exact (norm_nonneg _).trans this
  refine (hΨ _).trans ?_
  rw [← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ q) hC
  have h := norm_XX_le (A := A) (J := J) (T := T) h0 h1 x
  have hx := norm_nonneg x
  have hT : ‖T‖ * ‖x‖ ≤ R * ‖x‖ :=
    mul_le_mul_of_nonneg_right (by linarith [norm_nonneg A, norm_nonneg J]) hx
  nlinarith [norm_nonneg A, norm_nonneg J, norm_nonneg T]

theorem integrable_PB (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] {V : Type}
    [NormedAddCommGroup V] {Ψ : W → V} {C : ℝ} {q : ℕ} (hΨc : Continuous Ψ) (hb : PB Ψ C q) (A J : W) (T : EuclideanSpace ℝ ι →L[ℝ] W) {θ : ℝ}
    (h0θ : 0 ≤ θ) (h1θ : θ ≤ 1) : Integrable (fun x => Ψ (XX A J T θ x)) μ :=
  integrable_of_poly μ (hΨc.comp (continuous_XX_x A J T θ)).aestronglyMeasurable
    (C * (1 + (‖A‖ + ‖J‖ + ‖T‖)) ^ q) q fun x => by
      rw [mul_assoc]; exact PB_XX hb h0θ h1θ le_rfl x

/-- Continuity in `θ ∈ [0,1]` of the Gaussian integral. -/
theorem continuousOn_gint {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] {Ψ : W → V} (hΨ : Continuous Ψ) {C : ℝ}
    {q : ℕ} (hb : PB Ψ C q) (A J : W) (T : EuclideanSpace ℝ ι →L[ℝ] W) :
    ContinuousOn (fun θ : ℝ => ∫ x, Ψ (XX A J T θ x) ∂μ) (Icc 0 1) := by
  refine continuousOn_of_dominated
    (bound := fun x => C * ((1 + (‖A‖ + ‖J‖ + ‖T‖)) ^ q * (1 + ‖x‖) ^ q)) ?_ ?_ ?_ ?_
  · intro θ _
    exact (hΨ.comp (continuous_XX_x A J T θ)).aestronglyMeasurable
  · intro θ hθ
    exact ae_of_all _ fun x => PB_XX hb hθ.1 hθ.2 le_rfl x
  · exact ((integrable_poly μ q).const_mul _).const_mul _
  · exact ae_of_all _ fun x => (hΨ.comp (continuous_XX_θ A J T x)).continuousOn

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped ContDiff ENNReal
open YMFlow
variable {N : ℕ} {R : Type} [Fintype (Link R)] [DecidableEq R]

omit [DecidableEq R] in
theorem hasDerivAt_curve_Jensen {G : Field R (SU N) → ℝ} {U : Field R (SU N)}
    (hc : DifferentiableAt ℝ (fun A : Field R (Lie N) => G (expMul A U)) 0) (A : Field R (Lie N)) :
    HasDerivAt (fun t : ℝ => G (expMul (t • A) U))
      (fderiv ℝ (fun A : Field R (Lie N) => G (expMul A U)) 0 A) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => t • A) A 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const A
  have h2 : HasFDerivAt (fun A : Field R (Lie N) => G (expMul A U))
      (fderiv ℝ (fun A : Field R (Lie N) => G (expMul A U)) 0) ((0 : ℝ) • A) := by
    rw [zero_smul]; exact hc.hasFDerivAt
  exact h2.comp_hasDerivAt (0 : ℝ) h1

theorem fderiv_link {G : Field R (SU N) → ℝ} {U : Field R (SU N)}
    (hc : DifferentiableAt ℝ (fun A : Field R (Lie N) => G (expMul A U)) 0) (e : Link R) (X : Lie N) :
    fderiv ℝ (fun X : Lie N => G (expMul (atLink e X) U)) 0 X =
      fderiv ℝ (fun A : Field R (Lie N) => G (expMul A U)) 0 (atLink e X) := by
  have hs : HasFDerivAt (fun X : Lie N => (atLink e X : Field R (Lie N)))
      (ContinuousLinearMap.single ℝ (fun _ : Link R => Lie N) e) 0 :=
    (ContinuousLinearMap.single ℝ (fun _ : Link R => Lie N) e).hasFDerivAt
  have h2 : HasFDerivAt (fun A : Field R (Lie N) => G (expMul A U))
      (fderiv ℝ (fun A : Field R (Lie N) => G (expMul A U)) 0)
      ((fun X : Lie N => (atLink e X : Field R (Lie N))) 0) := by
    have : (fun X : Lie N => (atLink e X : Field R (Lie N))) 0 = 0 := by simp [atLink]
    rw [this]; exact hc.hasFDerivAt
  have := (h2.comp (0 : Lie N) hs).fderiv
  rw [show (fun X : Lie N => G (expMul (atLink e X) U)) =
      (fun A : Field R (Lie N) => G (expMul A U)) ∘ (fun X : Lie N => atLink e X) from rfl, this]
  simp [atLink]

/-- `∂_{X δ_e} G(U) = ⟨∇G(U)_e, X⟩` for a function with a differentiable chart. -/
theorem mixedDeriv_atLink {G : Field R (SU N) → ℝ} (hG : IsCk 6 G Finset.univ) (U : Field R (SU N))
    (e : Link R) (X : Lie N) :
    mixedDeriv G (fun _ : Fin 1 => atLink e X) U = inner ℝ (lieGrad G U e) X := by
  have hc : DifferentiableAt ℝ (fun A : Field R (Lie N) => G (expMul A U)) 0 :=
    (YMFlow.Lib.SUChart.contDiffAt_chartF hG U).differentiableAt (by simp)
  rw [mixedDeriv_one G _ U (YMFlow.Lib.Taylor.hasDerivAt_curve_Jensen hc _), inner_lieGrad, fderiv_link hc]

/-- A vector is bounded by the sum of the absolute values of its coordinates. -/
theorem norm_le_sum_inner (b : OrthonormalBasis (LieIdx N) ℝ (Lie N)) (v : Lie N) :
    ‖v‖ ≤ ∑ a, ‖inner ℝ v (b a)‖ := by
  conv_lhs => rw [← b.sum_repr' v]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_smul, b.norm_eq_one a, mul_one, real_inner_comm]

/-- `‖∇G(U)_e‖ ≤ Σ_a |∂_{b_a δ_e} G(U)|` in `[0, ∞]`. -/
theorem enorm_lieGrad_le {G : Field R (SU N) → ℝ} (hG : IsCk 6 G Finset.univ) (U : Field R (SU N))
    (e : Link R) (b : OrthonormalBasis (LieIdx N) ℝ (Lie N)) :
    ‖lieGrad G U e‖ₑ ≤ ∑ a, ‖mixedDeriv G (fun _ : Fin 1 => atLink e (b a)) U‖ₑ := by
  have h := norm_le_sum_inner b (lieGrad G U e)
  simp_rw [mixedDeriv_atLink hG U e]
  rw [← ofReal_norm]
  simp_rw [← ofReal_norm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

variable {N : ℕ}

theorem derivForm_apply {l : ℕ} (G : Field ℤ (SU N) → ℝ) (Y : Finset (Link ℤ)) (es : Fin l → Link ℤ)
    (x : Fin l → Lie N) :
    derivForm G Y l es x =
      if h : ∀ i, es i ∈ Y then
        derivX G Y 1 l (fun i => Pi.single (⟨es i, h i⟩ : Y) (x i)) else 0 := by
  unfold derivForm
  split_ifs with h
  · rfl
  · rfl

theorem derivForm_swap (G : Field ℤ (SU N) → ℝ) (Y : Finset (Link ℤ))
    (hG : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) G Y) (e e' : Link ℤ) (X X' : Lie N) :
    derivForm G Y 2 ![e', e] ![X', X] = derivForm G Y 2 ![e, e'] ![X, X'] := by
  rw [derivForm_apply, derivForm_apply]
  by_cases h : e ∈ Y ∧ e' ∈ Y
  · have h1 : ∀ i, (![e', e] : Fin 2 → Link ℤ) i ∈ Y := by
      intro i; fin_cases i
      · exact h.2
      · exact h.1
    have h2 : ∀ i, (![e, e'] : Fin 2 → Link ℤ) i ∈ Y := by
      intro i; fin_cases i
      · exact h.1
      · exact h.2
    rw [dif_pos h1, dif_pos h2]
    have hs : IsSymmSndFDerivAt ℝ (chart G Y 1) 0 :=
      (hG 1).isSymmSndFDerivAt (by
        simp only [minSmoothness_of_isRCLikeNormedField]
        exact WithTop.coe_le_coe.2 le_top)
    unfold derivX
    have := hs.iteratedFDeriv_cons (v := Pi.single (⟨e, h.1⟩ : Y) X) (w := Pi.single (⟨e', h.2⟩ : Y) X')
    have e1 : (fun i : Fin 2 => Pi.single (⟨(![e', e] : Fin 2 → Link ℤ) i, h1 i⟩ : Y)
        ((![X', X] : Fin 2 → Lie N) i)) =
        ![Pi.single (⟨e', h.2⟩ : Y) X', Pi.single (⟨e, h.1⟩ : Y) X] := by
      funext i; fin_cases i <;> rfl
    have e2 : (fun i : Fin 2 => Pi.single (⟨(![e, e'] : Fin 2 → Link ℤ) i, h2 i⟩ : Y)
        ((![X, X'] : Fin 2 → Lie N) i)) =
        ![Pi.single (⟨e, h.1⟩ : Y) X, Pi.single (⟨e', h.2⟩ : Y) X'] := by
      funext i; fin_cases i <;> rfl
    rw [e1, e2]
    exact this.symm
  · rw [dif_neg, dif_neg]
    · intro hh; exact h ⟨hh 0, hh 1⟩
    · intro hh; exact h ⟨hh 1, hh 0⟩

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

variable {E A ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedRing A]
  [NormedAlgebra ℝ A]

/-- The derivative at `0` of a list product of functions equal to `1` at `0` is the sum of the
derivatives. -/
theorem hasFDerivAt_listProd (φ : ι → E → A) (φ' : ι → E →L[ℝ] A)
    (hφ : ∀ i, HasFDerivAt (φ i) (φ' i) 0) (h1 : ∀ i, φ i 0 = 1) (l : List ι) :
    HasFDerivAt (fun x => (l.map fun i => φ i x).prod) (l.map φ').sum 0 := by
  induction l with
  | nil => simpa using hasFDerivAt_const (1 : A) (0 : E)
  | cons a l ih =>
    have h := (hφ a).fun_mul' ih
    have h2 : (l.map fun i => φ i 0).prod = 1 := by simp [h1]
    simpa [h1 a, h2, add_comm] using h

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

variable {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The iterated derivative at `0` of the slice `t ↦ f (y, t)` of a function which is `C^n` on an open
set containing `(y, 0)`. -/
theorem iteratedFDeriv_slice_Mixed {n : WithTop ℕ∞} (f : E₁ × E₂ → F) {W : Set (E₁ × E₂)}
    (hW : IsOpen W) (hf : ContDiffOn ℝ n f W) (y : E₁) (hy : (y, (0 : E₂)) ∈ W) {i : ℕ}
    (hi : (i : WithTop ℕ∞) ≤ n) :
    iteratedFDeriv ℝ i (fun t : E₂ => f (y, t)) 0 =
      (iteratedFDeriv ℝ i f (y, 0)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ E₁ E₂) := by
  set h : E₁ × E₂ → F := fun z => f (z + (y, 0)) with hh
  set W' : Set (E₁ × E₂) := (fun z => z + (y, 0)) ⁻¹' W with hW'
  have hW'o : IsOpen W' := hW.preimage (continuous_id.add continuous_const)
  have hh' : ContDiffOn ℝ n h W' :=
    hf.comp (contDiff_id.add contDiff_const).contDiffOn (Set.mapsTo_preimage _ _)
  set g := ContinuousLinearMap.inr ℝ E₁ E₂ with hg
  have hgo : IsOpen (g ⁻¹' W') := hW'o.preimage g.continuous
  have h0 : g 0 ∈ W' := by simpa [hW', hg] using hy
  have h0' : (0 : E₂) ∈ g ⁻¹' W' := h0
  have key := g.iteratedFDerivWithin_comp_right hh' hW'o.uniqueDiffOn hgo.uniqueDiffOn h0 hi
  rw [iteratedFDerivWithin_of_isOpen _ hgo h0', iteratedFDerivWithin_of_isOpen _ hW'o h0] at key
  have e1 : (h ∘ g) = fun t : E₂ => f (y, t) := by
    funext t; simp [hh, hg]
  rw [e1] at key
  rw [key, hh, iteratedFDeriv_comp_add_right]
  simp [hg]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The iterated derivative of a map into a finite product is bounded by the common bound of the
iterated derivatives of the components. -/
theorem norm_iteratedFDeriv_pi_le_Mixed {ι : Type*} [Fintype ι] {Ψ : E → ι → F} {x : E}
    {n : WithTop ℕ∞} {i : ℕ} (hi : (i : WithTop ℕ∞) ≤ n)
    (hΨ : ∀ e, ContDiffAt ℝ n (fun s => Ψ s e) x) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ e, ‖iteratedFDeriv ℝ i (fun s => Ψ s e) x‖ ≤ C) : ‖iteratedFDeriv ℝ i Ψ x‖ ≤ C := by
  have hΨ' : ContDiffAt ℝ n Ψ x := contDiffAt_pi.2 hΨ
  refine (iteratedFDeriv ℝ i Ψ x).opNorm_le_bound hC fun m => ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC (Finset.prod_nonneg fun _ _ => norm_nonneg _))).2
    fun e => ?_
  have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => F) e).iteratedFDeriv_comp_left
    hΨ' hi
  have h2 : (iteratedFDeriv ℝ i Ψ x m) e = iteratedFDeriv ℝ i (fun s => Ψ s e) x m := by
    have := congrArg (fun T => T m) h1
    simpa [Function.comp_def] using this.symm
  rw [h2]
  exact ((iteratedFDeriv ℝ i (fun s => Ψ s e) x).le_opNorm m).trans
    (mul_le_mul_of_nonneg_right (h e) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

/-- The bound `n! * C * D ^ n` for the `n`-th derivative of a composition at a point, for functions
which are `C^n` at the point only. -/
theorem norm_iteratedFDeriv_comp_le_at_Mixed {g : F → G} {f : E → F} {n : ℕ} {x : E}
    (hg : ContDiffAt ℝ n g (f x)) (hf : ContDiffAt ℝ n f x) {C D : ℝ}
    (hC : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n.factorial * C * D ^ n := by
  obtain ⟨t, ht, hft, hgt⟩ := (hg.contDiffWithinAt (s := Set.univ)).contDiffOn' le_rfl (by simp)
  obtain ⟨u, hu, hxu, hfu⟩ := (hf.contDiffWithinAt (s := Set.univ)).contDiffOn' le_rfl (by simp)
  simp only [Set.insert_eq_of_mem (Set.mem_univ _), Set.univ_inter] at hgt hfu
  have hs : IsOpen (u ∩ f ⁻¹' t) :=
    hfu.continuousOn.isOpen_inter_preimage hu ht
  have hxs : x ∈ u ∩ f ⁻¹' t := ⟨hxu, hft⟩
  have key := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (N := (n : WithTop ℕ∞)) (n := n)
    (s := u ∩ f ⁻¹' t) (t := t) (x := x) hgt (hfu.mono Set.inter_subset_left) le_rfl
    ht.uniqueDiffOn hs.uniqueDiffOn (fun y hy => hy.2) hxs (C := C) (D := D) ?_ ?_
  · rw [iteratedFDerivWithin_of_isOpen _ hs hxs] at key
    exact key
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen _ ht hft]
    exact hC i hi
  · intro i hi1 hi2
    rw [iteratedFDerivWithin_of_isOpen _ hs hxs]
    exact hD i hi1 hi2

/-- The iterated derivative of a composition with a continuous linear map on the right, for a function
which is `C^n` at the image point only. -/
theorem iteratedFDeriv_comp_clm_at {n : ℕ} {f : F → G} {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] (g : E' →L[ℝ] F) {x : E'} (hf : ContDiffAt ℝ n f (g x)) {i : ℕ}
    (hi : i ≤ n) :
    iteratedFDeriv ℝ i (f ∘ g) x =
      (iteratedFDeriv ℝ i f (g x)).compContinuousLinearMap fun _ => g := by
  obtain ⟨u, hu, hxu, hfu⟩ := (hf.contDiffWithinAt (s := Set.univ)).contDiffOn' le_rfl (by simp)
  simp only [Set.insert_eq_of_mem (Set.mem_univ _), Set.univ_inter] at hfu
  have hgo : IsOpen (g ⁻¹' u) := hu.preimage g.continuous
  have key := g.iteratedFDerivWithin_comp_right hfu hu.uniqueDiffOn hgo.uniqueDiffOn hxu
    (i := i) (by exact_mod_cast hi)
  rwa [iteratedFDerivWithin_of_isOpen _ hgo hxu, iteratedFDerivWithin_of_isOpen _ hu hxu] at key

/-- Adding a constant does not change the derivatives of positive order. -/
theorem iteratedFDeriv_add_const_at {f : E → G} {x : E} {i : ℕ} (hi : i ≠ 0)
    (hf : ContDiffAt ℝ i f x) (c : G) :
    iteratedFDeriv ℝ i (fun y => f y + c) x = iteratedFDeriv ℝ i f x := by
  have h := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := i) (f := f) (g := fun _ => c) hf
    contDiffAt_const
  have h2 : iteratedFDeriv ℝ i (fun _ : E => c) x = 0 := by
    have := iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := E) hi c
    exact congrFun this x
  rw [h2, add_zero] at h
  exact h

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped ENNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ} {R : Type} [CommRing R] [DecidableEq R]

omit [CommRing R] in
/-- `‖D^m f(V)‖ ≤ ‖f‖_{C^n}` for `m ≤ n`, as real numbers when the latter is finite. -/
theorem norm_derivX_le_cNorm_PerRule {f : Field R (SU N) → ℝ} {Y : Finset (Link R)} {n : ℕ}
    (h : cNorm f Y n ≠ ⊤) (V : Field R (SU N)) {m : ℕ} (hm : m ≤ n) :
    ‖derivX f Y V m‖ ≤ (cNorm f Y n).toReal := by
  have h1 : (‖derivX f Y V m‖₊ : ℝ≥0∞) ≤ cNorm f Y n :=
    (le_iSup (fun U => (‖derivX f Y U m‖₊ : ℝ≥0∞)) V).trans
      (le_iSup₂ (f := fun i (_ : i ∈ Finset.range (n + 1)) => supDeriv f Y i) m
        (Finset.mem_range.2 (Nat.lt_succ_of_le hm)))
  have := ENNReal.toReal_mono h h1
  simpa using this

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped ContDiff
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {Z : Type*} [MeasurableSpace Z] {P : MeasureTheory.Measure Z}

/-- The derivatives in the first variable of a smooth function of two variables are continuous in
the second one. -/
theorem iteratedFDeriv_fst_slice {g : E × Y → ℝ} (hg : ContDiff ℝ ∞ g) (n : ℕ) (a : E) (y : Y) :
    iteratedFDeriv ℝ n (fun x => g (x, y)) a =
      (iteratedFDeriv ℝ n g (a, y)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ E Y) := by
  have hh : ContDiff ℝ ∞ (fun p : E × Y => g (p + (0, y))) :=
    hg.comp (contDiff_id.add contDiff_const)
  have e : (fun x : E => g (x, y)) =
      (fun p : E × Y => g (p + (0, y))) ∘ (ContinuousLinearMap.inl ℝ E Y) := by
    funext x; simp
  rw [e, (ContinuousLinearMap.inl ℝ E Y).iteratedFDeriv_comp_right hh a
    (by exact_mod_cast le_top), iteratedFDeriv_comp_add_right]
  simp

end YMFlow.Lib.Taylor
