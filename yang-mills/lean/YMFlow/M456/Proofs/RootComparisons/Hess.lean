module

public import YMFlow.Paper.Defs.HS
public import YMFlow.Lib.Taylor.Taylor26
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor01
public import YMFlow.Lib.Taylor.Taylor13
public import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart09
public import YMFlow.Lib.SUChart.XR2

/-!
# x.rootcomparisons: Hessians along the exponential chart

For `f` with `A ↦ f(e^A U)` (`phi f U`) of class `C²` at `0`: `Hess f(U)(B,B) = D²φ(0)[B,B]`, its polarisation is
`D²φ(0)[B,C]`, sums split; `U ↦ Hess f(U)(B,B)` is measurable for a continuous `f` which is `C²` at every field;
for a gauge invariant `f`, `D²φ_{gU}(0)[u,v] = D²φ_U(0)[Ad u, Ad v]`, and the entries at `gU` are combinations with
coefficients of absolute value at most one of the coordinate derivatives at `U`.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.RootComparisons

open YMFlow Filter Topology

variable {N : ℕ} {L : ℕ+}

/-- `φ(A) = f(e^A U)`. -/
@[expose] def phi (f : Field (Torus L) (SU N) → ℝ) (U : Field (Torus L) (SU N)) (A : Field (Torus L) (Lie N)) : ℝ :=
  f (expMul A U)

theorem phi_eq_chart (f : Field (Torus L) (SU N) → ℝ) (U : Field (Torus L) (SU N)) :
    phi f U = chart f Finset.univ U ∘ YMFlow.Lib.Misc.iotaU L := by
  funext A
  simp only [phi, chart, Function.comp_apply]
  congr 1
  funext e
  simp [expMul, extendZero, YMFlow.Lib.Misc.iotaU]

theorem contDiffAt_phi {k : ℕ} {f : Field (Torus L) (SU N) → ℝ} (hf : IsCk k f Finset.univ)
    (U : Field (Torus L) (SU N)) : ContDiffAt ℝ k (phi f U) 0 := by
  rw [phi_eq_chart]
  have h := hf U
  rw [show (0 : ↥(Finset.univ : Finset (Link (Torus L))) → Lie N) = YMFlow.Lib.Misc.iotaU L 0 from
    (map_zero _).symm] at h
  exact h.comp 0 (YMFlow.Lib.Misc.iotaU L).contDiff.contDiffAt

/-- `Hess f(U)(B,B) = D²φ(0)[B,B]`. -/
theorem vHess_eq_D2 {f : Field (Torus L) (SU N) → ℝ} {U : Field (Torus L) (SU N)}
    (h : ContDiffAt ℝ 2 (phi f U) 0) (B : Field (Torus L) (Lie N)) :
    vHess f U B = iteratedFDeriv ℝ 2 (phi f U) 0 ![B, B] := by
  show iteratedDeriv 2 (fun t : ℝ => phi f U (t • B)) 0 = _
  exact YMFlow.Lib.Taylor.iteratedDeriv_line_TorusMoment h B

theorem D2_symm {g : Field (Torus L) (Lie N) → ℝ} (h : ContDiffAt ℝ 2 g 0) (B C : Field (Torus L) (Lie N)) :
    iteratedFDeriv ℝ 2 g 0 ![C, B] = iteratedFDeriv ℝ 2 g 0 ![B, C] := by
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact h.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) C B

/-- The polarisation of the Hessian is the second derivative of the chart. -/
theorem bilinOf_vHess {f : Field (Torus L) (SU N) → ℝ} {U : Field (Torus L) (SU N)}
    (h : ContDiffAt ℝ 2 (phi f U) 0) (B C : Field (Torus L) (Lie N)) :
    bilinOf (vHess f U) B C = iteratedFDeriv ℝ 2 (phi f U) 0 ![B, C] := by
  have hs := D2_symm h B C
  simp only [bilinOf, vHess_eq_D2 h, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hs ⊢
  simp only [map_add, IsAddApply.add_apply]
  linarith

/-- The second derivative of a sum. -/
theorem D2_add {f g : Field (Torus L) (SU N) → ℝ} {U : Field (Torus L) (SU N)}
    (hf : ContDiffAt ℝ 2 (phi f U) 0) (hg : ContDiffAt ℝ 2 (phi g U) 0) :
    iteratedFDeriv ℝ 2 (phi (fun V => f V + g V) U) 0 =
      iteratedFDeriv ℝ 2 (phi f U) 0 + iteratedFDeriv ℝ 2 (phi g U) 0 := by
  have e : phi (fun V => f V + g V) U = phi f U + phi g U := rfl
  rw [e]
  exact iteratedFDeriv_add_apply hf hg

/-! ## Measurability of the Hessian -/

/-- The line `t ↦ f(e^{tB}U)`. -/
def lineF (f : Field (Torus L) (SU N) → ℝ) (B : Field (Torus L) (Lie N)) (U : Field (Torus L) (SU N))
    (t : ℝ) : ℝ :=
  f (expMul (t • B) U)

theorem lineF_shift (f : Field (Torus L) (SU N) → ℝ) (B : Field (Torus L) (Lie N))
    (U : Field (Torus L) (SU N)) (t : ℝ) :
    (fun s => lineF f B U (s + t)) = lineF f B (expMul (t • B) U) := by
  funext s
  exact congrArg f (YMFlow.Lib.SUChart.expMul_add_smul B s t U)

theorem contDiffAt_lineF {f : Field (Torus L) (SU N) → ℝ} {U : Field (Torus L) (SU N)}
    (h : ContDiffAt ℝ 2 (phi f U) 0) (B : Field (Torus L) (Lie N)) : ContDiffAt ℝ 2 (lineF f B U) 0 := by
  have e : lineF f B U = phi f U ∘ fun t : ℝ => t • B := rfl
  rw [e]
  refine ContDiffAt.comp (0 : ℝ) ?_ (contDiff_id.smul contDiff_const).contDiffAt
  simpa using h

theorem continuous_expMul (A : Field (Torus L) (Lie N)) :
    Continuous fun U : Field (Torus L) (SU N) => expMul A U :=
  continuous_pi fun e => continuous_const.mul (continuous_apply e)

theorem deriv_lineF {f : Field (Torus L) (SU N) → ℝ} (B : Field (Torus L) (Lie N)) (U : Field (Torus L) (SU N))
    (t : ℝ) : deriv (lineF f B U) t = deriv (lineF f B (expMul (t • B) U)) 0 := by
  rw [← lineF_shift]
  have := deriv_comp_add_const (f := lineF f B U) (a := t) (x := 0)
  simpa using this.symm

/-- The Hessian along `B` of a continuous function which is `C²` in the chart at every field is
measurable in the field. -/
theorem measurable_vHess {f : Field (Torus L) (SU N) → ℝ} (hc : Continuous f)
    (h : ∀ U, ContDiffAt ℝ 2 (phi f U) 0) (B : Field (Torus L) (Lie N)) :
    Measurable fun U => vHess f U B := by
  have hdiff : ∀ U, DifferentiableAt ℝ (lineF f B U) 0 := fun U =>
    (contDiffAt_lineF (h U) B).differentiableAt (by norm_num)
  have hm1 : Measurable fun U => deriv (lineF f B U) 0 :=
    YMFlow.Lib.Taylor.measurable_of_hasDerivAt (q := lineF f B)
      (fun t => (hc.comp (continuous_expMul (t • B))).measurable) fun U => (hdiff U).hasDerivAt
  have hd2 : ∀ U, HasDerivAt (fun t : ℝ => deriv (lineF f B (expMul (t • B) U)) 0) (vHess f U B) 0 := by
    intro U
    have e : (fun t : ℝ => deriv (lineF f B (expMul (t • B) U)) 0) = deriv (lineF f B U) := by
      funext t; exact (deriv_lineF B U t).symm
    rw [e]
    have hc2 := contDiffAt_lineF (h U) B
    have hd : DifferentiableAt ℝ (deriv (lineF f B U)) 0 := by
      have h1 := hc2.fderiv_right (m := 1) (by norm_num)
      have h2 : DifferentiableAt ℝ (fderiv ℝ (lineF f B U)) 0 := h1.differentiableAt (by norm_num)
      have e2 : deriv (lineF f B U) = fun t => fderiv ℝ (lineF f B U) t 1 := by
        funext t; rfl
      rw [e2]
      exact h2.clm_apply (differentiableAt_const _)
    have e3 : vHess f U B = deriv (deriv (lineF f B U)) 0 := by
      show iteratedDeriv 2 (lineF f B U) 0 = _
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [e3]
    exact hd.hasDerivAt
  exact YMFlow.Lib.Taylor.measurable_of_hasDerivAt
    (q := fun U (t : ℝ) => deriv (lineF f B (expMul (t • B) U)) 0)
    (fun t => hm1.comp (continuous_expMul (t • B)).measurable) hd2

/-! ## Gauge transformations -/

/-! `A ↦ (Ad_{g(x)⁻¹} A_{(x,i)})` is the library's `YMFlow.Lib.SUChart.adF` (`YMFlow.Lib.SUChart.XR2`). -/

theorem gaugeAct_expMul_adField (g : Gauge (Torus L) N) (A : Field (Torus L) (Lie N))
    (U : Field (Torus L) (SU N)) : gaugeAct g (expMul (YMFlow.Lib.SUChart.adF g A) U) = expMul A (gaugeAct g U) := by
  funext e
  simp only [gaugeAct, expMul, YMFlow.Lib.SUChart.adF_apply]
  rw [YMFlow.Lib.SUChart.expSU_adSU, inv_inv]
  group

theorem phi_gauge {f : Field (Torus L) (SU N) → ℝ} (hG : GaugeInv f) (g : Gauge (Torus L) N)
    (U : Field (Torus L) (SU N)) : phi f (gaugeAct g U) = phi f U ∘ YMFlow.Lib.SUChart.adF g := by
  funext A
  simp only [phi, Function.comp_apply]
  rw [← gaugeAct_expMul_adField, hG]

theorem D2_gauge {f : Field (Torus L) (SU N) → ℝ} (hG : GaugeInv f) (g : Gauge (Torus L) N)
    {U : Field (Torus L) (SU N)} (h : ContDiffAt ℝ 2 (phi f U) 0) (u v : Field (Torus L) (Lie N)) :
    iteratedFDeriv ℝ 2 (phi f (gaugeAct g U)) 0 ![u, v] =
      iteratedFDeriv ℝ 2 (phi f U) 0 ![YMFlow.Lib.SUChart.adF g u, YMFlow.Lib.SUChart.adF g v] := by
  rw [phi_gauge hG, YMFlow.Lib.Taylor.iteratedFDeriv_comp_clm_at (n := 2) (YMFlow.Lib.SUChart.adF g)
    (by rw [map_zero]; exact h) le_rfl, map_zero]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- A bilinear expression in two expansions with coefficients of absolute value at most one. -/
theorem abs_D2_sum_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι κ : Type} [Fintype ι]
    [Fintype κ] (D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (v : ι → E) (w : κ → E) (ha : ∀ i, |a i| ≤ 1) (hb : ∀ k, |b k| ≤ 1) :
    |D ![∑ i, a i • v i, ∑ k, b k • w k]| ≤ ∑ i, ∑ k, |D ![v i, w k]| := by
  let Bl : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y => D ![x, y])
    (fun x x' y => by
      have := D.map_update_add ![x, y] 0 x x'
      have e : ∀ z : E, Function.update ![x, y] 0 z = ![z, y] := fun z => by
        funext j; fin_cases j <;> simp
      simpa [e] using this)
    (fun c x y => by
      have := D.map_update_smul ![x, y] 0 c x
      have e : ∀ z : E, Function.update ![x, y] 0 z = ![z, y] := fun z => by
        funext j; fin_cases j <;> simp
      simpa [e] using this)
    (fun x y y' => by
      have := D.map_update_add ![x, y] 1 y y'
      have e : ∀ z : E, Function.update ![x, y] 1 z = ![x, z] := fun z => by
        funext j; fin_cases j <;> simp
      simpa [e] using this)
    (fun c x y => by
      have := D.map_update_smul ![x, y] 1 c y
      have e : ∀ z : E, Function.update ![x, y] 1 z = ![x, z] := fun z => by
        funext j; fin_cases j <;> simp
      simpa [e] using this)
  have hB : ∀ x y, D ![x, y] = Bl x y := fun x y => rfl
  rw [hB, map_sum Bl, LinearMap.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, LinearMap.smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [map_smul, smul_eq_mul, abs_mul, abs_mul, ← hB]
  have h1 := ha i
  have h2 := hb k
  have h3 := abs_nonneg (D ![v i, w k])
  have h4 := abs_nonneg (b k)
  calc |a i| * (|b k| * |D ![v i, w k]|) ≤ 1 * (1 * |D ![v i, w k]|) := by gcongr
    _ = |D ![v i, w k]| := by ring

end YMFlow.M456.Proofs.RootComparisons
