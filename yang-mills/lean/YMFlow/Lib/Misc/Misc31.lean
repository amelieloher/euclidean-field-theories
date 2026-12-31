module

public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import YMFlow.M1.Statements.Facts
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc12
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Misc.Misc16
public import YMFlow.Lib.Misc.Misc17
public import YMFlow.Lib.Misc.Misc18
public import YMFlow.Lib.Misc.Misc22
public import YMFlow.Lib.Misc.Misc23
public import YMFlow.Lib.Misc.Misc24
public import YMFlow.Lib.Misc.Misc25
public import YMFlow.Lib.Misc.Misc26
public import YMFlow.Lib.Misc.Misc29
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Series.Series05

/-!
# YMFlow.Lib.Misc.Misc31

Library subject `Misc`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.Covariant.HoloM`
- `YMFlow.M2.Proofs.Covariant.One`
- `YMFlow.M2.Proofs.Covariant.Calc`
- `YMFlow.M2.Proofs.Covariant.P3c`
- `YMFlow.M2.Proofs.Covariant.TrE`
- `YMFlow.M2.Proofs.Covariant.TrE2`
- `YMFlow.M2.Proofs.Covariant.TrI`
- `YMFlow.M2.Proofs.Covariant.TrR`
- `YMFlow.M2.Proofs.Covariant.TrD`
- `YMFlow.M2.Proofs.Covariant.Jfr`
- `YMFlow.M2.Proofs.Covariant.P4a`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
variable {ι ι' ι'' : Type}
variable [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {Q : TKernelC ι ι}
  {Qz : Pt ℤ → Fin 3 → Matrix ι ι ℂ} {V : Set ℂ}

/-- **Multiplicativity** `f(Q)g(Q) = (fg)(Q)` (11:155), on concentric circles `R₁ < R₂`. -/
theorem holoQ_mul (hQ : IsCovC A A Q Qz) (hV : IsOpen V) (hg : ∀ z ∈ V, Good Q z) {c : ℂ}
    {R1 R2 : ℝ} (h1 : 0 ≤ R1) (h12 : R1 < R2) (hS1 : sphere c R1 ⊆ V) (hS2 : sphere c R2 ⊆ V)
    {U : Set ℂ} (hU : IsOpen U) (hB : closedBall c R2 ⊆ U) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hgd : DifferentiableOn ℂ g U) :
    M2.cmul (holoQ Q f c R1) (holoQ Q g c R2) = holoQ Q (fun z => f z * g z) c R1 := by
  have h2 : 0 ≤ R2 := h1.trans h12.le
  have hfc : ContinuousOn f (closedBall c R2) := hf.continuousOn.mono hB
  have hgc : ContinuousOn g (closedBall c R2) := hgd.continuousOn.mono hB
  have hs1 : sphere c R1 ⊆ closedBall c R2 :=
    sphere_subset_closedBall.trans (closedBall_subset_closedBall h12.le)
  have hs2 : sphere c R2 ⊆ closedBall c R2 := sphere_subset_closedBall
  have hX : KBt (holoQ Q f c R1) := (holoQ_isCovC hQ hV hg h1 hS1 (hfc.mono hs1)).kbt
  obtain ⟨c', C', p, hc', hC', hb⟩ := res_unif_sphere hQ fun z hz => hg z (hS2 hz)
  have hgk : ContinuousOn (fun z => (2 * Real.pi * Complex.I)⁻¹ * g z) (sphere c R2) :=
    continuousOn_const.mul (hgc.mono hs2)
  obtain ⟨H, hH, hHb⟩ := exists_bound_sphere hgk
  funext n y y'' i k
  rw [holoQ_eq' Q g, cmul_cint_right h2 hc' hC' hH hX hb hHb
    (fun n y y' i j => (res_contOn hQ hV hg n y y' i j).mono hS2) hgk,
    circleIntegral.integral_congr h2 fun w hw => holoQ_inner hQ hV hg h1 h12 hS1 hS2 hU hB hf hw _ n y y'' i k]
  have hne : ∀ q ∈ sphere c R2 ×ˢ sphere c R1, q.1 - q.2 ≠ 0 := by
    rintro ⟨w, z⟩ ⟨hw, hz⟩ e
    simp only at e hw hz
    rw [sub_eq_zero] at e; subst e
    rw [mem_sphere] at hz hw; linarith
  have hcF : ContinuousOn (fun q : ℂ × ℂ => (2 * Real.pi * Complex.I)⁻¹ * g q.1 *
      ((2 * Real.pi * Complex.I)⁻¹ * f q.2 * (q.1 - q.2)⁻¹ * res Q q.2 n y y'' i k))
      (sphere c R2 ×ˢ sphere c R1) := by
    have hg' := (hgc.mono hs2).comp continuous_fst.continuousOn fun q (hq : q ∈ sphere c R2 ×ˢ sphere c R1) => hq.1
    have hf' := (hfc.mono hs1).comp continuous_snd.continuousOn fun q (hq : q ∈ sphere c R2 ×ˢ sphere c R1) => hq.2
    have hr' := ((res_contOn hQ hV hg n y y'' i k).mono hS1).comp continuous_snd.continuousOn
      fun q (hq : q ∈ sphere c R2 ×ˢ sphere c R1) => hq.2
    have hi' := (continuous_fst.sub continuous_snd).continuousOn.inv₀ hne
    exact (continuousOn_const.mul hg').mul (((continuousOn_const.mul hf').mul hi').mul hr')
  rw [circleIntegral_swap (by rw [abs_of_nonneg h1, abs_of_nonneg h2]; exact hcF), holoQ_eq']
  refine circleIntegral.integral_congr h1 fun z hz => ?_
  have hzb : z ∈ ball c R2 := by rw [mem_sphere] at hz; rw [mem_ball]; linarith
  have hC := two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    countable_empty hzb hgc fun x hx => hgd.differentiableAt (hU.mem_nhds (hB (ball_subset_closedBall hx.1)))
  simp only [smul_eq_mul] at hC
  have e : (∮ w in C(c, R2), (2 * Real.pi * Complex.I)⁻¹ * g w *
      ((2 * Real.pi * Complex.I)⁻¹ * f z * (w - z)⁻¹ * res Q z n y y'' i k)) =
      ((2 * Real.pi * Complex.I)⁻¹ * f z * res Q z n y y'' i k) *
        ((2 * Real.pi * Complex.I)⁻¹ * ∮ w in C(c, R2), (w - z)⁻¹ * g w) := by
    rw [← circleIntegral.integral_const_mul, ← circleIntegral.integral_const_mul]
    congr 1; funext w; ring
  rw [e, hC]; ring

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sym_icoef {a : Pt ℤ → Matrix ι ι ℂ} (ha : YMFlow.Lib.Series.ED a) (hS : ∀ k, IsUnit (YMFlow.Lib.Series.sym a k)) (k : Dir → ℝ) :
    YMFlow.Lib.Series.sym (icoef (YMFlow.Lib.Series.sym a)) k = (YMFlow.Lib.Series.sym a k)⁻¹ := by
  have hb := ed_icoef ha hS
  have h := sym_conv ha hb k
  rw [show conv a (icoef (YMFlow.Lib.Series.sym a)) = fun z => if z = 0 then 1 else 0 from funext (conv_icoef ha hS hb),
    sym_delta] at h
  exact (Matrix.inv_eq_right_inv h.symm).symm

/-- A sequence with exponential decay and symbol `1` is `δ`. -/
theorem eq_delta_of_sym {a : Pt ℤ → Matrix ι ι ℂ} (ha : YMFlow.Lib.Series.ED a) (h1 : ∀ k, YMFlow.Lib.Series.sym a k = 1) (z : Pt ℤ) :
    a z = if z = 0 then 1 else 0 := by
  have hS : ∀ k, IsUnit (YMFlow.Lib.Series.sym a k) := fun k => by rw [h1]; exact isUnit_one
  have e : YMFlow.Lib.Series.sym a = fun _ => 1 := funext h1
  have := conv_icoef ha hS (ed_icoef ha hS) z
  rw [e, funext icoef_one, conv_delta] at this
  exact this

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A : Matrix ι ι ℂ} {Q : TKernelC ι ι} {Qz : Pt ℤ → Fin 3 → Matrix ι ι ℂ} {V : Set ℂ}

theorem sym_res_row (hQ : IsCovC A A Q Qz) {z : ℂ} (hz : Good Q z) (k : Dir → ℝ) :
    YMFlow.Lib.Series.sym (fun w => res Q z 0 0 w) k = (z • (1 : Matrix ι ι ℂ) - YMFlow.Lib.Series.sym (fun w => Q 0 0 w) k)⁻¹ := by
  have hrow := (hQ.res z).row0
  have ha : YMFlow.Lib.Series.ED fun w => (z • TKernelC.one - Q : TKernelC ι ι) 0 0 w := by
    rw [hrow]; exact (hQ.res z).ed 0
  have hS : ∀ k, IsUnit (YMFlow.Lib.Series.sym (fun w => (z • TKernelC.one - Q : TKernelC ι ι) 0 0 w) k) := fun k => by
    rw [hrow, sym_res hQ z k]; exact hz k
  simp only [res_row]
  rw [sym_icoef ha hS k, hrow, sym_res hQ z k]

/-- The symbol of the row of `f(Q)` at order `0`. -/
theorem sym_holoQ_row (hQ : IsCovC A A Q Qz) (hV : IsOpen V) (hg : ∀ z ∈ V, Good Q z) {c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hS : sphere c R ⊆ V) {f : ℂ → ℂ} (hf : ContinuousOn f (sphere c R)) (k : Dir → ℝ)
    (i j : ι) :
    YMFlow.Lib.Series.sym (fun w => holoQ Q f c R 0 0 w) k i j = (2 * Real.pi * Complex.I)⁻¹ *
      ∮ z in C(c, R), f z * (z • (1 : Matrix ι ι ℂ) - YMFlow.Lib.Series.sym (fun w => Q 0 0 w) k)⁻¹ i j := by
  obtain ⟨c', C', p, hc', hC', hb⟩ := res_unif_sphere hQ fun z hz => hg z (hS hz)
  obtain ⟨H, hH, hHb⟩ := exists_bound_sphere hf
  have hRa : |R| = R := abs_of_nonneg hR
  simp only [YMFlow.Lib.Series.sym, holoQ]
  have e1 : ∀ w, (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(c, R), f z * res Q z 0 0 w i j) * ewave k w =
      (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(c, R), ewave k w * (f z * res Q z 0 0 w i j) := by
    intro w; rw [mul_assoc, mul_comm (∮ _ in C(c, R), _) (ewave k w), circleIntegral.integral_const_mul]
  simp_rw [e1]
  rw [tsum_mul_left]
  congr 1
  rw [← circleIntegral_tsum (fun u => H * (C' * Real.exp (-(c' * pdist u 0))))
    ((YMFlow.Lib.Series.summable_exp_pt hc').mul_left C' |>.mul_left H)
    (fun u => by rw [hRa]; exact continuousOn_const.mul (hf.mul ((res_contOn hQ hV hg 0 0 u i j).mono hS)))
    (fun u z hz => by
      rw [hRa] at hz
      have := hb z hz 0 0 u i j
      simp only [YMFlow.Lib.LatticeSym.pdist_self', Nat.cast_zero, add_zero, one_pow, mul_one] at this
      rw [YMFlow.Lib.LatticeSym.pdist_comm'] at this
      rw [norm_mul, YMFlow.Lib.Misc.norm_wave, one_mul, norm_mul]
      exact mul_le_mul (hHb z hz) this (norm_nonneg _) hH)]
  refine circleIntegral.integral_congr hR fun z hz => ?_
  rw [← sym_res_row hQ (hg z (hS hz)) k]
  simp only [YMFlow.Lib.Series.sym]
  rw [← tsum_mul_left]
  exact tsum_congr fun u => by ring

/-- **`1(Q) = 1` at order `0`.** -/
theorem holoQ_one_0 (hQ : IsCovC A A Q Qz) (hV : IsOpen V) (hg : ∀ z ∈ V, Good Q z) {c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hS : sphere c R ⊆ V) (hM : ∀ k, (YMFlow.Lib.Series.sym (fun w => Q 0 0 w) k).IsHermitian)
    (hin : ∀ k l, ((hM k).eigenvalues l : ℂ) ∈ ball c R) :
    holoQ Q (fun _ => 1) c R 0 = idK := by
  have hcov := holoQ_isCovC hQ hV hg hR hS (f := fun _ => 1) continuousOn_const
  have hED : YMFlow.Lib.Series.ED fun w => holoQ Q (fun _ => 1) c R 0 0 w := by
    obtain ⟨c1, C1, p1, hc1, hC1, hb1⟩ := hcov.kbt 0
    refine ⟨c1, C1, hc1, hC1, fun w i j => ?_⟩
    have := hb1 0 w i j
    simp only [YMFlow.Lib.LatticeSym.pdist_self', Nat.cast_zero, add_zero, one_pow, mul_one] at this
    rwa [YMFlow.Lib.LatticeSym.pdist_comm'] at this
  have h1 : ∀ k, YMFlow.Lib.Series.sym (fun w => holoQ Q (fun _ => 1) c R 0 0 w) k = 1 := fun k => by
    ext i j
    rw [sym_holoQ_row hQ hV hg hR hS continuousOn_const k i j]
    simp only [one_mul]
    exact circ_inv_herm (hM k) (hin k) i j
  have hδ := eq_delta_of_sym hED h1
  funext y y'
  have e1 := hcov.k0 y (y' - y)
  have e2 := hcov.k0 0 (y' - y)
  rw [add_sub_cancel] at e1
  rw [zero_add] at e2
  rw [e1, ← e2, hδ]
  simp only [idK, sub_eq_zero, eq_comm]

/-- **`1(Q) = 1`** (11:155). -/
theorem holoQ_one (hQ : IsCovC A A Q Qz) (hV : IsOpen V) (hg : ∀ z ∈ V, Good Q z) {c : ℂ}
    {R1 R2 : ℝ} (h1 : 0 ≤ R1) (h12 : R1 < R2) (hS1 : sphere c R1 ⊆ V) (hS2 : sphere c R2 ⊆ V)
    (hM : ∀ k, (YMFlow.Lib.Series.sym (fun w => Q 0 0 w) k).IsHermitian)
    (hin : ∀ k l, ((hM k).eigenvalues l : ℂ) ∈ ball c R1) :
    holoQ Q (fun _ => 1) c R2 = TKernelC.one := by
  have hm := holoQ_mul hQ hV hg h1 h12 hS1 hS2 (U := univ) isOpen_univ (subset_univ _)
    (f := fun _ => 1) (g := fun _ => 1) (differentiableOn_const 1) (differentiableOn_const 1)
  simp only [mul_one] at hm
  exact eq_one_of_idem (holoQ_one_0 hQ hV hg h1 hS1 hM hin)
    (holoQ_one_0 hQ hV hg (h1.trans h12.le) hS2 hM fun k l => ball_subset_ball h12.le (hin k l)) hm.symm

/-- `z (z - Q)⁻¹ = 1 + Q (z - Q)⁻¹`. -/
theorem smul_res (hQ : IsCovC A A Q Qz) {z : ℂ} (hz : Good Q z) :
    z • res Q z = TKernelC.one + M2.cmul Q (res Q z) := by
  have h := (res_hyp hQ hz).mul_inv
  have hR : KBt (res Q z) := (res_hyp hQ hz).kbt
  have h1 : KBt (z • (TKernelC.one : TKernelC ι ι)) := fun n => KB_smul z (KBt_one n)
  rw [show res Q z = TKernelC.inv (z • TKernelC.one - Q) from rfl] at hR ⊢
  rw [cmul_sub_left h1 hQ.kbt hR, cmul_smul_left, one_cmul] at h
  exact sub_eq_iff_eq_add.mp h

/-- **`id(Q) = Q`** given `1(Q) = 1` (11:155). -/
theorem holoQ_id (hQ : IsCovC A A Q Qz) (hV : IsOpen V) (hg : ∀ z ∈ V, Good Q z) {c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hS : sphere c R ⊆ V) (h1 : holoQ Q (fun _ => 1) c R = TKernelC.one) :
    holoQ Q id c R = Q := by
  obtain ⟨c', C', p, hc', hC', hb⟩ := res_unif_sphere hQ fun z hz => hg z (hS hz)
  have hk : ContinuousOn (fun _ : ℂ => (2 * Real.pi * Complex.I)⁻¹ * 1) (sphere c R) := continuousOn_const
  obtain ⟨H, hH, hHb⟩ := exists_bound_sphere hk
  funext n y y' i j
  have e := cmul_cint_right hR hc' hC' hH hQ.kbt hb hHb
    (fun n y y' i j => (res_contOn hQ hV hg n y y' i j).mono hS) hk n y y' i j
  rw [← holoQ_eq', h1, cmul_one] at e
  rw [e, holoQ, ← circleIntegral.integral_const_mul]
  have e2 : ∀ z ∈ sphere c R, (2 * Real.pi * Complex.I)⁻¹ * (id z * res Q z n y y' i j) =
      (2 * Real.pi * Complex.I)⁻¹ * TKernelC.one n y y' i j +
        (2 * Real.pi * Complex.I)⁻¹ * 1 * M2.cmul Q (res Q z) n y y' i j := by
    intro z hz
    have := congrFun (congrFun (congrFun (congrFun (congrFun (smul_res hQ (hg z (hS hz))) n) y) y') i) j
    simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Pi.add_apply, Matrix.add_apply] at this
    simp only [id, this]; ring
  rw [circleIntegral.integral_congr hR e2, circleIntegral.integral_add
    (continuousOn_const.circleIntegrable hR) ?_, circ_const hR, zero_add]
  exact (hk.mul (cmul_contOn_right hc' hC' hQ.kbt hb
    (fun n y y' i j => (res_contOn hQ hV hg n y y' i j).mono hS) n y y' i j)).circleIntegrable hR

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric Matrix
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {adE : Matrix ι ι ℝ} {O : TKernel ι ι} {Oz : Pt ℤ → Fin 3 → Matrix ι ι ℝ}
  (hcov : O.IsCovariantWith adE adE Oz) (hpd' : ∀ k, (tSymbol Oz 0 k).PosDef)

include hcov hpd' in
/-- **Independence of the circle** (Cauchy, 11:155). -/
theorem holoC_indep {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {z | 0 < z.re}) {c : ℂ} {R : ℝ}
    (hA : Around O.specLo O.specHi c R) (hA0 : Around O.specLo O.specHi O.contourC O.contourR) :
    holoQ O.toC f c R = O.holoC f :=
  holoQ_indep (cov_toC hcov) (isOpen_goodR _ _) (good_goodR hcov hpd')
    (hf.mono fun _ hz => (mem_goodR.1 hz).1) (hA.circ hA0)

include hcov hpd' in
theorem holoC_isCovC [Nonempty ι] {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {z | 0 < z.re}) :
    IsCovC (cC adE) (cC adE) (O.holoC f) (holoZ (cC adE) O.toC f O.contourC O.contourR) := by
  have hA := around0 hcov hpd'
  exact holoQ_isCovC (cov_toC hcov) (isOpen_goodR _ _) (good_goodR hcov hpd') hA.1 hA.sphere_sub
    (hf.continuousOn.mono fun _ hz => (mem_goodR.1 (hA.sphere_sub hz)).1)

include hcov hpd' in
theorem holoC_real [Nonempty ι] {f : ℂ → ℂ}
    (hfr : ∀ z ∈ {z : ℂ | 0 < z.re}, f (starRingEnd ℂ z) = starRingEnd ℂ (f z)) :
    M2.tkIm (O.holoC f) = 0 := by
  have hA := around0 hcov hpd'
  have h := holoQ_conj (cov_toC hcov) (x := (O.specLo / 2 + 2 * O.specHi) / 2) (R := O.contourR) hA.1
    (fun z hz => good_goodR hcov hpd' z (hA.sphere_sub hz))
    (fun z hz => hfr z (mem_goodR.1 (hA.sphere_sub hz)).1)
  funext n y y'
  ext i j
  have e := congrFun (congrFun (congrFun (congrFun (congrFun h n) y) y') i) j
  simp only [conjT, conjK, Matrix.map_apply] at e
  simp only [M2.tkIm, Matrix.map_apply, Pi.zero_apply, Matrix.zero_apply]
  exact Complex.conj_eq_iff_im.1 e

include hcov hpd' in
theorem holoC_mul [Nonempty ι] {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f {z | 0 < z.re})
    (hg : DifferentiableOn ℂ g {z | 0 < z.re}) :
    O.holoC (fun z => f z * g z) = M2.cmul (O.holoC f) (O.holoC g) := by
  have hA := around0 hcov hpd'
  have hlo := specLo_pos (ed_row hcov) (pd_msym hcov hpd')
  have hA2 : Around O.specLo O.specHi O.contourC (O.contourR + O.specLo / 4) := by
    refine ⟨by linarith [hA.1], ?_, fun x hx => (hA.2.2 x hx).trans (by linarith)⟩
    simp only [TKernel.contourC, TKernel.contourR, holoCentre, holoRadius, ofReal_re]; linarith
  rw [← holoC_indep hcov hpd' hg hA2 hA, holoC_eq, holoC_eq]
  exact (holoQ_mul (cov_toC hcov) (isOpen_goodR _ _) (good_goodR hcov hpd') hA.1 (by linarith)
    hA.sphere_sub hA2.sphere_sub (isOpen_lt continuous_const continuous_re) hA2.ball_sub hf hg).symm

include hcov hpd' in
theorem holoC_one [Nonempty ι] : O.holoC (fun _ => 1) = TKernelC.one := by
  have hA := around0 hcov hpd'
  have hed := ed_row hcov
  have hpd := pd_msym hcov hpd'
  have hlo := specLo_pos hed hpd
  have hlh := specLo_le_specHi hed hpd
  have hA1 : Around O.specLo O.specHi O.contourC (O.specHi - O.specLo / 2) := by
    simp only [TKernel.contourC, holoCentre]
    refine ⟨by linarith, by simp only [ofReal_re]; linarith, fun x hx => ?_⟩
    rw [dist_eq, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_sub_lt_iff]
    constructor <;> linarith [hx.1, hx.2]
  rw [holoC_eq]
  refine holoQ_one (cov_toC hcov) (isOpen_goodR _ _) (good_goodR hcov hpd') hA1.1 ?_ hA1.sphere_sub
    hA.sphere_sub (fun k => (hpd k).1) fun k l => ?_
  · simp only [TKernel.contourR, holoRadius]; linarith
  · rw [mem_ball]
    exact hA1.2.2 _ (eig_mem hed hpd k l)

include hcov hpd' in
theorem holoC_id [Nonempty ι] : O.holoC id = O.toC := by
  have hA := around0 hcov hpd'
  have h1 := holoC_one hcov hpd'
  rw [holoC_eq] at h1 ⊢
  exact holoQ_id (cov_toC hcov) (isOpen_goodR _ _) (good_goodR hcov hpd') hA.1 hA.sphere_sub h1

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric Matrix
open scoped ComplexOrder

/-- The third clause of `Part3`: the calculus. -/
theorem part3c : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (adE : Matrix ι ι ℝ), adE.transpose = -adE →
    ∀ (O : TKernel ι ι) (Oz : Pt ℤ → Fin 3 → Matrix ι ι ℝ), O.IsCovariantWith adE adE Oz →
      O.adj = O → (∀ k, (tSymbol Oz 0 k).PosDef) →
      (∀ f : ℂ → ℂ, DifferentiableOn ℂ f M2.Covariant.rhp →
        M2.IsCov adE adE (O.holoC f).re ∧ M2.IsCov adE adE (M2.tkIm (O.holoC f)) ∧
        ((∀ z ∈ M2.Covariant.rhp, f (starRingEnd ℂ z) = starRingEnd ℂ (f z)) → M2.tkIm (O.holoC f) = 0)) ∧
      (∀ f g : ℂ → ℂ, DifferentiableOn ℂ f M2.Covariant.rhp → DifferentiableOn ℂ g M2.Covariant.rhp →
        O.holoC (fun z => f z * g z) = M2.cmul (O.holoC f) (O.holoC g)) ∧
      O.holoC (fun _ => 1) = TKernelC.one ∧ O.holoC id = O.toC := by
  intro ι _ _ adE _ O Oz hcov _ hpd'
  rw [rhp_eq]
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨fun f _ => ⟨isCov_of_isEmpty _ _, isCov_of_isEmpty _ _, fun _ => ?_⟩, fun _ _ _ _ =>
      tkC_ext_empty _ _, tkC_ext_empty _ _, tkC_ext_empty _ _⟩
    funext n y y'; exact Matrix.ext fun i => isEmptyElim i
  · refine ⟨fun f hf => ⟨⟨_, cov_re (holoC_isCovC hcov hpd' hf)⟩, ⟨_, cov_im (holoC_isCovC hcov hpd' hf)⟩,
      holoC_real hcov hpd'⟩, fun f g hf hg => holoC_mul hcov hpd' hf hg, holoC_one hcov hpd',
      holoC_id hcov hpd'⟩

/-- The spectral clause of `PartDom`. -/
theorem dom7 : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (adE : Matrix ι ι ℝ) (O : TKernel ι ι),
    M2.IsPosCov adE O →
    (Nonempty ι → 0 < O.specLo) ∧ O.specLo ≤ O.specHi ∧
    BddAbove (Set.range fun k => frobC ((O.toC 0).symbol0 k)) ∧
    (∀ (k : Dir → ℝ) (v : ι → ℂ),
      O.specLo * (∑ i, star (v i) * v i).re ≤ (∑ i, ∑ j, star (v i) * ((O.toC 0).symbol0 k i j * v j)).re ∧
      (∑ i, ∑ j, star (v i) * ((O.toC 0).symbol0 k i j * v j)).re ≤ O.specHi * (∑ i, star (v i) * v i).re) ∧
    (∀ lam : ℂ, (∀ x ∈ Set.Icc O.specLo O.specHi, (x : ℂ) ≠ lam) →
      M2.IsKernelC (KernelC.invTI ((lam • TKernelC.one - O.toC : TKernelC ι ι) 0)) ∧
        ∀ n, M2.IsKernelC (O.resolvent lam n)) ∧
    ∀ f : ℂ → ℂ, DifferentiableOn ℂ f {z | 0 < z.re} → ∀ (c : ℂ) (R : ℝ), 0 < R →
      Metric.closedBall c R ⊆ {z | 0 < z.re} → (∀ x ∈ Set.Icc O.specLo O.specHi, dist (x : ℂ) c < R) →
      ∀ n y y' i j, CircleIntegrable (fun z => f z * O.resolvent z n y y' i j) c R ∧
        (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(c, R), f z * O.resolvent z n y y' i j) =
          O.holoC f n y y' i j := by
  intro ι _ _ adE O ⟨Oz, hcov, _, hpd'⟩
  have hed := ed_row hcov
  have hpd := pd_msym hcov hpd'
  refine ⟨fun _ => specLo_pos hed hpd, specLo_le_specHi hed hpd, bddHi hed,
    fun k v => herm_quad (hpd k).1 v (eig_mem hed hpd k), fun lam hlam => ?_, ?_⟩
  · have h := res_hyp (cov_toC hcov) (good_of_off hed hpd hlam)
    exact ⟨isKernelC_of_KB h.kbM, fun n => isKernelC_of_KB (h.kbt n)⟩
  · intro f hf c R hR hB hin n y y' i j
    haveI : Nonempty ι := ⟨i⟩
    have hA := Around.of_iff hR hB hin
    have hA0 := around0 hcov hpd'
    refine ⟨circInt_res (cov_toC hcov) (isOpen_goodR _ _) (good_goodR hcov hpd') hA.1 hA.sphere_sub
      (hf.continuousOn.mono fun _ hz => (mem_goodR.1 (hA.sphere_sub hz)).1) n y y' i j, ?_⟩
    have := congrFun (congrFun (congrFun (congrFun (congrFun (holoC_indep hcov hpd' hf hA hA0) n) y) y') i) j
    exact this

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
variable {ι ι' ι'' : Type}
variable [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {J : Set ℝ} {θ0 : ℝ}
  {Q : ℝ → TKernelC ι ι} {Qz : ℝ → Pt ℤ → Fin 3 → Matrix ι ι ℂ} {Q' : TKernelC ι ι} {V : Set ℂ}
  {c0 C0 : ℝ} {p0 : ℕ}

theorem res_sub_param {s : ℝ} {z : ℂ} (hQs : IsCovC A A (Q s) (Qz s)) (hQ0 : IsCovC A A (Q θ0) (Qz θ0))
    (hgs : Good (Q s) z) (hg0 : Good (Q θ0) z) (hs : s ≠ θ0) :
    res (Q s) z - res (Q θ0) z =
      ((s - θ0 : ℝ) : ℂ) • M2.cmul (res (Q s) z) (M2.cmul (dq Q θ0 s) (res (Q θ0) z)) := by
  have hne : ((s - θ0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hs
  unfold res
  rw [sub_inv_eq (res_hyp hQs hgs) (res_hyp hQ0 hg0), dq, cmul_smul_left, cmul_smul_right, smul_smul,
    mul_inv_cancel₀ hne, one_smul]
  congr 2
  abel

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc.Fam

open YMFlow Complex Set MeasureTheory Filter Topology Metric
variable {ι ι' ι'' : Type}
variable [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {J : Set ℝ} {θ0 : ℝ}
  {Q : ℝ → TKernelC ι ι} {Qz : ℝ → Pt ℤ → Fin 3 → Matrix ι ι ℂ} {Q' : TKernelC ι ι} {V : Set ℂ}
  {c0 C0 : ℝ} {p0 : ℕ}

/-- Uniform bounds of the resolvents on `J × circle`. -/
theorem resB (F : Fam A J θ0 Q Qz Q' V c0 C0 p0) {c : ℂ} {R : ℝ} (hS : sphere c R ⊆ V) :
    ∃ c1 C1 : ℝ, ∃ p1 : ℕ, 0 < c1 ∧ 0 ≤ C1 ∧ ∀ s ∈ J, ∀ z ∈ sphere c R, KBqt c1 C1 p1 (res (Q s) z) := by
  obtain ⟨c1, C1, p1, hc1, hC1, hR1⟩ := inv_unif (P := ℝ × ℂ) (F.cpt.prod (isCompact_sphere c R))
    continuous_snd.continuousOn (Q := fun q => Q q.1) (Qz := fun q => Qz q.1) F.c0pos F.C0nn
    (fun q hq => F.cov q.1 hq.1) (fun q hq => F.bd q.1 hq.1)
    (fun w i j => (F.cont w i j).comp continuous_fst.continuousOn fun q hq => hq.1)
    (fun q hq => F.good q.1 hq.1 q.2 (hS hq.2))
  exact ⟨c1, C1, p1, hc1, hC1, fun s hs z hz => hR1 (s, z) ⟨hs, hz⟩⟩

/-- Common bounds for the resolvents, the difference quotients and the products. -/
theorem allB (F : Fam A J θ0 Q Qz Q' V c0 C0 p0) {c : ℂ} {R : ℝ} (hS : sphere c R ⊆ V) :
    ∃ m M : ℝ, ∃ P : ℕ, 0 < m ∧ 0 ≤ M ∧
      (∀ s ∈ J, ∀ z ∈ sphere c R, KBqt m M P (res (Q s) z)) ∧
      (∀ s ∈ J, s ≠ θ0 → ∀ z ∈ sphere c R, KBqt m M P (M2.cmul (dq Q θ0 s) (res (Q θ0) z))) ∧
      (∀ z ∈ sphere c R, KBqt m M P (M2.cmul Q' (res (Q θ0) z))) ∧
      (∀ s ∈ J, s ≠ θ0 → KBqt m M P (dq Q θ0 s)) ∧ KBqt m M P Q' := by
  obtain ⟨c1, C1, p1, hc1, hC1, hR1⟩ := F.resB hS
  have hm : 0 < min c0 c1 := lt_min F.c0pos hc1
  have hM : 0 ≤ max C0 C1 := le_max_of_le_left F.C0nn
  have rB : ∀ s ∈ J, ∀ z ∈ sphere c R, KBqt (min c0 c1) (max C0 C1) (p0 + p1) (res (Q s) z) :=
    fun s hs z hz => (hR1 s hs z hz).mono hC1 (min_le_right _ _) (le_max_right _ _) (Nat.le_add_left _ _)
  have dB : ∀ s ∈ J, s ≠ θ0 → KBqt (min c0 c1) (max C0 C1) (p0 + p1) (dq Q θ0 s) :=
    fun s hs hs' => (F.bdD s hs hs').mono F.C0nn (min_le_left _ _) (le_max_left _ _) (Nat.le_add_right _ _)
  have qB : KBqt (min c0 c1) (max C0 C1) (p0 + p1) Q' :=
    F.bd'.mono F.C0nn (min_le_left _ _) (le_max_left _ _) (Nat.le_add_right _ _)
  set C2 := 3 * compC (Fintype.card ι) (min c0 c1) (max C0 C1) (max C0 C1) (p0 + p1)
  have hC2 : 0 ≤ C2 := by have := compC_nonneg (Fintype.card ι) (min c0 c1) (p0 + p1) hM hM; positivity
  refine ⟨min c0 c1 / 2, max (max C0 C1) C2, p0 + p1 + (p0 + p1), by positivity,
    le_max_of_le_right hC2, fun s hs z hz => ?_, fun s hs hs' z hz => ?_, fun z hz => ?_,
    fun s hs hs' => ?_, ?_⟩
  · exact (rB s hs z hz).mono hM (by linarith) (le_max_left _ _) (Nat.le_add_right _ _)
  · exact (KBqt.cmul hm hM hM (dB s hs hs') (rB θ0 F.mem z hz)).mono hC2 le_rfl (le_max_right _ _) le_rfl
  · exact (KBqt.cmul hm hM hM qB (rB θ0 F.mem z hz)).mono hC2 le_rfl (le_max_right _ _) le_rfl
  · exact (dB s hs hs').mono hM (by linarith) (le_max_left _ _) (Nat.le_add_right _ _)
  · exact qB.mono hM (by linarith) (le_max_left _ _) (Nat.le_add_right _ _)

end YMFlow.Lib.Misc.Fam

namespace YMFlow.Lib.Misc.Fam

open YMFlow Complex Set MeasureTheory Filter Topology Metric
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {J : Set ℝ} {θ0 : ℝ}
  {Q : ℝ → TKernelC ι ι} {Qz : ℝ → Pt ℤ → Fin 3 → Matrix ι ι ℂ} {Q' : TKernelC ι ι} {V : Set ℂ}
  {c0 C0 : ℝ} {p0 : ℕ} {c : ℂ} {R : ℝ} {f : ℂ → ℂ}

theorem slope_eq (F : Fam A J θ0 Q Qz Q' V c0 C0 p0) (hR : 0 ≤ R) (hS : sphere c R ⊆ V)
    (hf : ContinuousOn f (sphere c R)) {s : ℝ} (hs : s ∈ J) (hs' : s ≠ θ0) (n : Fin 3) (y y'' : Pt ℤ)
    (i k : ι) :
    ((s - θ0 : ℝ) : ℂ)⁻¹ * (holoQ (Q s) f c R n y y'' i k - holoQ (Q θ0) f c R n y y'' i k) =
      (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(c, R),
        f z * M2.cmul (res (Q s) z) (M2.cmul (dq Q θ0 s) (res (Q θ0) z)) n y y'' i k := by
  have hne : ((s - θ0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hs'
  have hI : ∀ t ∈ J, CircleIntegrable (fun z => f z * res (Q t) z n y y'' i k) c R := fun t ht =>
    circInt_res (F.cov t ht) F.opn (F.good t ht) hR hS hf n y y'' i k
  simp only [holoQ]
  rw [← mul_sub, ← circleIntegral.integral_sub (hI s hs) (hI θ0 F.mem), mul_left_comm,
    ← circleIntegral.integral_const_mul]
  congr 1
  refine circleIntegral.integral_congr hR fun z hz => ?_
  have e := congrFun (congrFun (congrFun (congrFun (congrFun (res_sub_param (F.cov s hs) (F.cov θ0 F.mem)
    (F.good s hs z (hS hz)) (F.good θ0 F.mem z (hS hz)) hs') n) y) y'') i) k
  simp only [Pi.sub_apply, Matrix.sub_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul] at e
  rw [← mul_sub, e]
  field_simp

theorem res_tendsto (F : Fam A J θ0 Q Qz Q' V c0 C0 p0) (hS : sphere c R ⊆ V) {z : ℂ}
    (hz : z ∈ sphere c R) (n : Fin 3) (y y' : Pt ℤ) (i j : ι) :
    Tendsto (fun s => res (Q s) z n y y' i j) (𝓝[J \ {θ0}] θ0) (𝓝 (res (Q θ0) z n y y' i j)) := by
  obtain ⟨m, M, P, hm, hM, rB, iB, -, -, -⟩ := F.allB hS
  have hC3 : 0 ≤ 3 * compC (Fintype.card ι) m M M P := by
    have := compC_nonneg (Fintype.card ι) m P hM hM; positivity
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (g := fun s => |s - θ0| * (3 * compC (Fintype.card ι) m M M P * (1 + (pdist y 0 : ℝ)) ^ (P + P))) ?_
  · refine eventually_nhdsWithin_of_forall fun s hs => ?_
    have e := congrFun (congrFun (congrFun (congrFun (congrFun (res_sub_param (F.cov s hs.1)
      (F.cov θ0 F.mem) (F.good s hs.1 z (hS hz)) (F.good θ0 F.mem z (hS hz)) hs.2) n) y) y') i) j
    simp only [Pi.sub_apply, Matrix.sub_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul] at e
    rw [e, norm_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((KBqt.cmul hm hM hM (rB s hs.1 z hz) (iB s hs.1 hs.2 z hz)).le_at
      (by linarith) hC3 n y y' i j) (abs_nonneg _)
  · have : Tendsto (fun s : ℝ => |s - θ0|) (𝓝[J \ {θ0}] θ0) (𝓝 0) := by
      have h := (((continuous_sub_right θ0).abs).tendsto θ0).mono_left
        (nhdsWithin_le_nhds (s := J \ {θ0}))
      simpa using h
    simpa using this.mul_const (3 * compC (Fintype.card ι) m M M P * (1 + (pdist y 0 : ℝ)) ^ (P + P))

/-- **The slope of `f(Q_s)` at `θ₀`.** -/
theorem slope_tendsto (F : Fam A J θ0 Q Qz Q' V c0 C0 p0) (hR : 0 ≤ R) (hS : sphere c R ⊆ V)
    (hf : ContinuousOn f (sphere c R)) (n : Fin 3) (y y'' : Pt ℤ) (i k : ι) :
    Tendsto (fun s => ((s - θ0 : ℝ) : ℂ)⁻¹ * (holoQ (Q s) f c R n y y'' i k - holoQ (Q θ0) f c R n y y'' i k))
      (𝓝[J \ {θ0}] θ0) (𝓝 ((2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(c, R),
        f z * M2.cmul (res (Q θ0) z) (M2.cmul Q' (res (Q θ0) z)) n y y'' i k)) := by
  obtain ⟨m, M, P, hm, hM, rB, iB, iB0, dB, qB⟩ := F.allB hS
  obtain ⟨Hf, hHf0, hHf⟩ := exists_bound_sphere hf
  have hC3 : 0 ≤ 3 * compC (Fintype.card ι) m M M P := by
    have := compC_nonneg (Fintype.card ι) m P hM hM; positivity
  have hev : ∀ᶠ s in 𝓝[J \ {θ0}] θ0, s ∈ J ∧ s ≠ θ0 :=
    eventually_nhdsWithin_of_forall fun s hs => ⟨hs.1, hs.2⟩
  have hres : ∀ t ∈ J, ∀ n y y' i j, ContinuousOn (fun z => res (Q t) z n y y' i j) (sphere c R) :=
    fun t ht n y y' i j => (res_contOn (F.cov t ht) F.opn (F.good t ht) n y y' i j).mono hS
  refine Tendsto.congr' (hev.mono fun s hs => (F.slope_eq hR hS hf hs.1 hs.2 n y y'' i k).symm)
    (Tendsto.const_mul _ (circleIntegral_tendsto hR
      (B := Hf * (3 * compC (Fintype.card ι) m M M P * (1 + (pdist y 0 : ℝ)) ^ (P + P))) ?_ ?_ ?_))
  · filter_upwards [hev] with s hs
    exact hf.mul (cmul_contOn_both hm hM (fun z hz => rB s hs.1 z hz) (fun z hz => iB s hs.1 hs.2 z hz)
      (hres s hs.1) (fun n y y' i j => cmul_contOn_right hm hM ((dB s hs.1 hs.2).kbt hm hM)
        (fun z hz => rB θ0 F.mem z hz) (hres θ0 F.mem) n y y' i j) n y y'' i k)
  · filter_upwards [hev] with s hs
    intro z hz
    rw [norm_mul]
    exact mul_le_mul (hHf z hz) ((KBqt.cmul hm hM hM (rB s hs.1 z hz) (iB s hs.1 hs.2 z hz)).le_at
      (by linarith) hC3 n y y'' i k) (norm_nonneg _) hHf0
  · intro z hz
    refine Tendsto.const_mul (f z) (tendsto_cmul_apply hm hM hM (K := fun s => res (Q s) z)
      (L := fun s => M2.cmul (dq Q θ0 s) (res (Q θ0) z)) (hev.mono fun s hs => rB s hs.1 z hz)
      (hev.mono fun s hs => iB s hs.1 hs.2 z hz) (rB θ0 F.mem z hz) (iB0 z hz)
      (fun n y y' i j => F.res_tendsto hS hz n y y' i j) (fun n y y' i j => ?_) n y y'' i k)
    exact tendsto_cmul_apply hm hM hM (K := dq Q θ0) (L := fun _ => res (Q θ0) z)
      (hev.mono fun s hs => dB s hs.1 hs.2) (Eventually.of_forall fun _ => rB θ0 F.mem z hz) qB
      (rB θ0 F.mem z hz) F.der (fun _ _ _ _ _ => tendsto_const_nhds) n y y' i j

end YMFlow.Lib.Misc.Fam

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
open scoped ComplexOrder
variable {ι : Type} [Fintype ι]
variable [DecidableEq ι]

/-- **Integration by parts**: `∮ log z R(z)² = ∮ z⁻¹ R(z)`. -/
theorem circ_ibp {A : Matrix ι ι ℂ} {Q : TKernelC ι ι} {Qz : Pt ℤ → Fin 3 → Matrix ι ι ℂ} {V : Set ℂ}
    (hQ : IsCovC A A Q Qz) (hV : IsOpen V) (hg : ∀ z ∈ V, Good Q z) {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hS : sphere c R ⊆ V) (hre : ∀ z ∈ sphere c R, 0 < z.re) (n : Fin 3) (y y' : Pt ℤ) (i j : ι) :
    (∮ z in C(c, R), log z * M2.cmul (res Q z) (res Q z) n y y' i j) =
      ∮ z in C(c, R), z⁻¹ * res Q z n y y' i j := by
  obtain ⟨c', C', p, hc', hC', hb⟩ := res_unif_sphere hQ fun z hz => hg z (hS hz)
  have hres : ∀ n y y' i j, ContinuousOn (fun z => res Q z n y y' i j) (sphere c R) :=
    fun n y y' i j => (res_contOn hQ hV hg n y y' i j).mono hS
  have hslit : ∀ z ∈ sphere c R, z ∈ slitPlane := fun z hz => mem_slitPlane_iff.2 (Or.inl (hre z hz))
  have hne : ∀ z ∈ sphere c R, z ≠ 0 := fun z hz e => by have := hre z hz; rw [e, zero_re] at this; linarith
  have hlog : ContinuousOn log (sphere c R) := fun z hz => (continuousAt_clog (hslit z hz)).continuousWithinAt
  have hRR := cmul_contOn_both hc' hC' hb hb hres hres n y y' i j
  have hd : ∀ z ∈ sphere c R, HasDerivWithinAt (fun z => log z * res Q z n y y' i j)
      (z⁻¹ * res Q z n y y' i j + log z * -(M2.cmul (res Q z) (res Q z) n y y' i j)) (sphere c R) z :=
    fun z hz => ((hasDerivAt_log (hslit z hz)).mul
      (res_hasDerivAt hQ hV hg (hS hz) n y y' i j)).hasDerivWithinAt
  have h0 := circleIntegral.integral_eq_zero_of_hasDerivWithinAt hR hd
  simp only [mul_neg, ← sub_eq_add_neg] at h0
  have hi1 : CircleIntegrable (fun z => z⁻¹ * res Q z n y y' i j) c R :=
    ((continuousOn_inv₀.mono fun z hz => hne z hz).mul (hres n y y' i j)).circleIntegrable hR
  have hi2 : CircleIntegrable (fun z => log z * M2.cmul (res Q z) (res Q z) n y y' i j) c R :=
    (hlog.mul hRR).circleIntegrable hR
  rw [circleIntegral.integral_sub hi1 hi2, sub_eq_zero] at h0
  exact h0.symm

/-- The resolvent part of the trace limit: `(2πi)⁻¹∮ log z R(z)² = (z⁻¹)(Q)`. -/
theorem cint_log_res {A : Matrix ι ι ℂ} {Q : TKernelC ι ι} {Qz : Pt ℤ → Fin 3 → Matrix ι ι ℂ} {V : Set ℂ}
    (hQ : IsCovC A A Q Qz) (hV : IsOpen V) (hg : ∀ z ∈ V, Good Q z) {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hS : sphere c R ⊆ V) (hre : ∀ z ∈ sphere c R, 0 < z.re) :
    (fun n y y' i j => ∮ z in C(c, R), ((2 * Real.pi * Complex.I)⁻¹ * log z) *
      M2.cmul (res Q z) (res Q z) n y y' i j) = holoQ Q (fun z => z⁻¹) c R := by
  rw [holoQ_eq']
  funext n y y' i j
  simp only [mul_assoc, circleIntegral.integral_const_mul]
  rw [circ_ibp hQ hV hg hR hS hre]

/-- **The trace limit** at the complex level: `Σᵢ (2πi)⁻¹∮ log z (R Q' R)ᵢᵢ = Tr((z⁻¹)(Q) Q')`. -/
theorem trace_circ {A : Matrix ι ι ℂ} {Q Q' : TKernelC ι ι} {Qz Qz' : Pt ℤ → Fin 3 → Matrix ι ι ℂ}
    {V : Set ℂ} (hQ : IsCovC A A Q Qz) (hQ' : IsCovC A A Q' Qz') (hV : IsOpen V) (hg : ∀ z ∈ V, Good Q z)
    {c : ℂ} {R : ℝ} (hR : 0 ≤ R) (hS : sphere c R ⊆ V) (hre : ∀ z ∈ sphere c R, 0 < z.re) (n : Fin 3) :
    ∑ i, (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(c, R), log z *
      M2.cmul (res Q z) (M2.cmul Q' (res Q z)) n 0 0 i i =
      ∑ i, M2.cmul (holoQ Q (fun z => z⁻¹) c R) Q' n 0 0 i i := by
  obtain ⟨a1, B1, q1, ha1, hB1, hb1⟩ := res_unif_sphere hQ fun z hz => hg z (hS hz)
  obtain ⟨a2, B2, q2, ha2, hB2, hb2⟩ := hQ'.kbt.kbqt
  set a := min a1 a2
  set B := max B1 B2
  set q := max q1 q2
  have ha : 0 < a := lt_min ha1 ha2
  have hB : 0 ≤ B := hB1.trans (le_max_left _ _)
  have hRq : ∀ z ∈ sphere c R, KBqt a B q (res Q z) := fun z hz =>
    (hb1 z hz).mono hB1 (min_le_left _ _) (le_max_left _ _) (le_max_left _ _)
  have hQq : KBqt a B q Q' := hb2.mono hB2 (min_le_right _ _) (le_max_right _ _) (le_max_right _ _)
  set B3 := 3 * compC (Fintype.card ι) a B B q
  have hB3 : 0 ≤ B3 := by have := compC_nonneg (Fintype.card ι) a q hB hB; positivity
  set B4 := max B B3
  have hB4 : 0 ≤ B4 := hB.trans (le_max_left _ _)
  have ha2' : 0 < a / 2 := half_pos ha
  have hah : a / 2 ≤ a := half_le_self ha.le
  have hRR : ∀ z ∈ sphere c R, KBqt (a / 2) B4 (q + q) (M2.cmul (res Q z) (res Q z)) := fun z hz =>
    (KBqt.cmul ha hB hB (hRq z hz) (hRq z hz)).mono hB3 le_rfl (le_max_right _ _) le_rfl
  have hQR : ∀ z ∈ sphere c R, KBqt (a / 2) B4 (q + q) (M2.cmul Q' (res Q z)) := fun z hz =>
    (KBqt.cmul ha hB hB hQq (hRq z hz)).mono hB3 le_rfl (le_max_right _ _) le_rfl
  have hR4 : ∀ z ∈ sphere c R, KBqt (a / 2) B4 (q + q) (res Q z) := fun z hz =>
    (hRq z hz).mono hB hah (le_max_left _ _) (Nat.le_add_right _ _)
  have hQ4 : ∀ z ∈ sphere c R, KBqt (a / 2) B4 (q + q) Q' := fun _ _ =>
    hQq.mono hB hah (le_max_left _ _) (Nat.le_add_right _ _)
  have hres : ∀ n y y' i j, ContinuousOn (fun z => res Q z n y y' i j) (sphere c R) :=
    fun n y y' i j => (res_contOn hQ hV hg n y y' i j).mono hS
  have hRRc := cmul_contOn_both ha hB hRq hRq hres hres
  have hQRc := cmul_contOn_right ha hB hQ'.kbt hRq hres
  have hYc := cmul_contOn_both ha2' hB4 hR4 hQR hres hQRc
  have hWc := cmul_contOn_both ha2' hB4 hRR hQ4 hRRc fun n y y' i j => continuousOn_const
  have hslit : ∀ z ∈ sphere c R, z ∈ slitPlane := fun z hz => mem_slitPlane_iff.2 (Or.inl (hre z hz))
  have hlog : ContinuousOn log (sphere c R) :=
    fun z hz => (continuousAt_clog (hslit z hz)).continuousWithinAt
  set κ := (2 * Real.pi * Complex.I)⁻¹
  have hκl : ContinuousOn (fun z => κ * log z) (sphere c R) := continuousOn_const.mul hlog
  obtain ⟨H, hH, hHb⟩ := exists_bound_sphere hκl
  have hpt : ∀ z ∈ sphere c R, ∑ i, log z * M2.cmul (res Q z) (M2.cmul Q' (res Q z)) n 0 0 i i =
      ∑ i, log z * M2.cmul (M2.cmul (res Q z) (res Q z)) Q' n 0 0 i i := by
    intro z hz
    have hRc := res_isCovC hQ (hg z (hS hz))
    have kR := hRc.kbt
    have kQ := hQ'.kbt
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    change (M2.cmul (res Q z) (M2.cmul Q' (res Q z)) n 0 0).trace =
      (M2.cmul (M2.cmul (res Q z) (res Q z)) Q' n 0 0).trace
    rw [← cmul_assoc kR kQ kR, trace_cmul_comm (isCovC_cmul hRc hQ') hRc, cmul_assoc kR kR kQ]
  have hI : ∀ (F : ℂ → TKernelC ι ι), (∀ n y y' i j, ContinuousOn (fun z => F z n y y' i j) (sphere c R)) →
      ∀ i ∈ (Finset.univ : Finset ι), CircleIntegrable (fun z => log z * F z n 0 0 i i) c R :=
    fun F hF i _ => (hlog.mul (hF n 0 0 i i)).circleIntegrable hR
  rw [← Finset.mul_sum, ← circ_finset_sum _ (hI _ hYc),
    circleIntegral.integral_congr hR hpt, circ_finset_sum _ (hI _ hWc), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← cint_log_res hQ hV hg hR hS hre,
    cmul_cint_left hR ha2' hB4 hH hQ'.kbt hRR hHb hRRc hκl n 0 0 i i,
    ← circleIntegral.integral_const_mul]
  simp only [mul_assoc]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
open scoped ComplexOrder
variable {ι : Type} [Fintype ι]
variable [DecidableEq ι]
variable {adE : Matrix ι ι ℝ} {O : TKernel ι ι} {Oz : Pt ℤ → Fin 3 → Matrix ι ι ℝ}
  (hcov : O.IsCovariantWith adE adE Oz) (hpd' : ∀ k, (tSymbol Oz 0 k).PosDef)

include hcov hpd' in
/-- **`(z⁻¹)(𝒪) = 𝒪⁻¹`**. -/
theorem holoC_inv [Nonempty ι] : O.holoC (fun z => z⁻¹) = TKernelC.inv O.toC := by
  have hI := invHyp_toC hcov hpd'
  have hd : DifferentiableOn ℂ (fun z : ℂ => z⁻¹) {z | 0 < z.re} :=
    differentiableOn_id.inv fun z hz => ne_zero_of_re_pos hz
  have hid : DifferentiableOn ℂ id {z : ℂ | 0 < z.re} := differentiableOn_id
  have e1 : M2.cmul (O.holoC fun z => z⁻¹) O.toC = TKernelC.one := by
    rw [← holoC_id hcov hpd', ← holoC_mul hcov hpd' hd hid, ← holoC_one hcov hpd']
    exact holoC_congr hcov hpd' fun z hz => inv_mul_cancel₀ (ne_zero_of_re_pos hz)
  exact inv_unique hI.kb (holoC_isCovC hcov hpd' hd).kbt hI.kbt e1 hI.mul_inv

include hcov hpd' in
/-- **The trace limit** (11:137): `Σᵢ (2πi)⁻¹∮ log z (R 𝒪' R)ᵢᵢ = Tr(𝒪⁻¹𝒪')`. -/
theorem trace_limit [Nonempty ι] {O' : TKernel ι ι} {Oz' : Pt ℤ → Fin 3 → Matrix ι ι ℝ}
    (hcov' : O'.IsCovariantWith adE adE Oz') {c : ℂ} {R : ℝ} (hA : Around O.specLo O.specHi c R)
    (n : Fin 3) :
    ∑ i, (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(c, R), log z *
      M2.cmul (res O.toC z) (M2.cmul O'.toC (res O.toC z)) n 0 0 i i =
      (((O.inv.mul O').Tr n : ℝ) : ℂ) := by
  have hI := invHyp_toC hcov hpd'
  have hd : DifferentiableOn ℂ (fun z : ℂ => z⁻¹) {z | 0 < z.re} :=
    differentiableOn_id.inv fun z hz => ne_zero_of_re_pos hz
  rw [trace_circ (cov_toC hcov) (cov_toC hcov') (isOpen_goodR _ _) (good_goodR hcov hpd') hA.1
    hA.sphere_sub (fun z hz => hA.re_pos (mem_sphere.1 hz).le) n,
    holoC_indep hcov hpd' hd hA (around0 hcov hpd'), holoC_inv hcov hpd', ← inv_real hI]
  have kI : KBt O.inv.toC := by rw [inv_real hI]; exact hI.kbt
  rw [← toC_mul kI (cov_toC hcov').kbt, TKernel.Tr, trace_cC]
  rfl

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {adE : Matrix ι ι ℝ} {O : TKernel ι ι} {Oz : Pt ℤ → Fin 3 → Matrix ι ι ℝ}
  (hcov : O.IsCovariantWith adE adE Oz) (hpd' : ∀ k, (tSymbol Oz 0 k).PosDef)

include hcov hpd' in
theorem trLog_eq [Nonempty ι] {c : ℂ} {R : ℝ} (hA : Around O.specLo O.specHi c R) (n : Fin 3) :
    O.trLog n = (∑ i, holoQ O.toC log c R n 0 0 i i).re := by
  have hd : DifferentiableOn ℂ log {z : ℂ | 0 < z.re} := fun z hz =>
    (differentiableAt_log (mem_slitPlane_iff.2 (Or.inl hz))).differentiableWithinAt
  rw [holoC_indep hcov hpd' hd hA (around0 hcov hpd'), re_sum]
  rfl

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {adE : Matrix ι ι ℝ} {O O' : ℝ → TKernel ι ι} {Oz Oz' : ℝ → Pt ℤ → Fin 3 → Matrix ι ι ℝ}
  {a b θ0 c C : ℝ}

/-- **The trace derivative on `[a,b]`** (11:137). -/
theorem trLog_deriv_Icc [Nonempty ι] (hθ : θ0 ∈ Icc a b) (hc : 0 < c)
    (hcov : ∀ s ∈ Icc a b, (O s).IsCovariantWith adE adE (Oz s) ∧ (O' s).IsCovariantWith adE adE (Oz' s))
    (hb : ∀ s ∈ Icc a b, ∀ z n i j, |Oz s z n i j| ≤ C * Real.exp (-(c * pdist z 0)) ∧
      |Oz' s z n i j| ≤ C * Real.exp (-(c * pdist z 0)))
    (hd : ∀ s ∈ Icc a b, ∀ n y y' i j,
      HasDerivWithinAt (fun s => O s n y y' i j) (O' s n y y' i j) (Icc a b) s)
    (hpd : ∀ s ∈ Icc a b, ∀ k, (tSymbol (Oz s) 0 k).PosDef) (n : Fin 3) :
    HasDerivWithinAt (fun s => (O s).trLog n) (((O θ0).inv.mul (O' θ0)).Tr n) (Icc a b) θ0 := by
  set C' := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  have hb' : ∀ s ∈ Icc a b, ∀ z n i j, |Oz s z n i j| ≤ C' * Real.exp (-(c * pdist z 0)) ∧
      |Oz' s z n i j| ≤ C' * Real.exp (-(c * pdist z 0)) := fun s hs z n i j =>
    ⟨(hb s hs z n i j).1.trans (by gcongr; exact le_max_left _ _),
      (hb s hs z n i j).2.trans (by gcongr; exact le_max_left _ _)⟩
  have hrow : ∀ s ∈ Icc a b, ∀ w i j, ‖(O s).toC 0 0 w i j‖ ≤ C' * Real.exp (-(c * pdist w 0)) := by
    intro s hs w i j
    have e := (cov_toC (hcov s hs).1).k0 0 w
    rw [zero_add] at e
    rw [e]
    show ‖((Oz s w 0 i j : ℝ) : ℂ)‖ ≤ _
    rw [norm_real, Real.norm_eq_abs]
    exact (hb' s hs w 0 i j).1
  have hca : ∀ w i j, ContinuousOn (fun s => (O s).toC 0 0 w i j) (Icc a b) := fun w i j =>
    continuous_ofReal.comp_continuousOn fun s hs => (hd s hs 0 0 w i j).continuousWithinAt
  have hpdm : ∀ s ∈ Icc a b, ∀ k, (msym (O s) k).PosDef := fun s hs k => by
    rw [msym_eq (hcov s hs).1]; exact hpd s hs k
  obtain ⟨L, H, hL, hLH, hLH'⟩ := spec_unif isCompact_Icc hc hC' hrow hca hpdm
  have hA := around_LH hL hLH
  have hAs : ∀ s ∈ Icc a b, Around (O s).specLo (O s).specHi (((L / 2 + 2 * H) / 2 : ℝ) : ℂ)
      ((2 * H - L / 2) / 2) := fun s hs => hA.mono (hLH' s hs).1 (hLH' s hs).2
  have hgood : ∀ s ∈ Icc a b, ∀ z ∈ goodR L H, Good (O s).toC z := fun s hs z hz =>
    good_goodR (hcov s hs).1 (hpd s hs) z (goodR_mono (hLH' s hs).1 (hLH' s hs).2 hz)
  have F := fam_of hθ hc hC' hcov hb' hd hgood
  have hf : ContinuousOn log (sphere (((L / 2 + 2 * H) / 2 : ℝ) : ℂ) ((2 * H - L / 2) / 2)) := fun z hz =>
    (continuousAt_clog (mem_slitPlane_iff.2 (Or.inl (hA.re_pos (mem_sphere.1 hz).le)))).continuousWithinAt
  have hlim : ∀ i ∈ (Finset.univ : Finset ι), Tendsto (fun s => (((s - θ0 : ℝ) : ℂ))⁻¹ *
      (holoQ (O s).toC log (((L / 2 + 2 * H) / 2 : ℝ) : ℂ) ((2 * H - L / 2) / 2) n 0 0 i i -
        holoQ (O θ0).toC log (((L / 2 + 2 * H) / 2 : ℝ) : ℂ) ((2 * H - L / 2) / 2) n 0 0 i i))
      (𝓝[Icc a b \ {θ0}] θ0) (𝓝 ((2 * Real.pi * Complex.I)⁻¹ *
        ∮ z in C((((L / 2 + 2 * H) / 2 : ℝ) : ℂ), (2 * H - L / 2) / 2), log z *
          M2.cmul (res (O θ0).toC z) (M2.cmul (O' θ0).toC (res (O θ0).toC z)) n 0 0 i i)) :=
    fun i _ => F.slope_tendsto hA.1 hA.sphere_sub hf n 0 0 i i
  have hsum := tendsto_finsetSum _ hlim
  rw [trace_limit (hcov θ0 hθ).1 (hpd θ0 hθ) (hcov θ0 hθ).2 (hAs θ0 hθ) n] at hsum
  have hre := (continuous_re.tendsto _).comp hsum
  rw [ofReal_re] at hre
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine hre.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Function.comp_apply, slope_def_field, trLog_eq (hcov s hs.1).1 (hpd s hs.1) (hAs s hs.1) n,
    trLog_eq (hcov θ0 hθ).1 (hpd θ0 hθ) (hAs θ0 hθ) n, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← ofReal_inv, re_ofReal_mul, sub_re]
  ring

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
open scoped ComplexOrder

/-- The eighth clause of `PartDom`: the trace derivative for locally uniform families. -/
theorem dom8 : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (adE : Matrix ι ι ℝ), adE.transpose = -adE →
    ∀ (O O' : ℝ → TKernel ι ι) (S : Set ℝ), Convex ℝ S → M2.IsCovDiffFamilyLoc adE adE O O' S →
      (∀ θ ∈ S, (O θ).adj = O θ ∧
        ∀ Oz, (O θ).IsCovariantWith adE adE Oz → ∀ k, (tSymbol Oz 0 k).PosDef) →
      ∀ θ ∈ S, ∀ n : Fin 3,
        HasDerivWithinAt (fun s => (O s).trLog n) (((O θ).inv.mul (O' θ)).Tr n) S θ := by
  intro ι _ _ adE _ O O' S hS ⟨Oz, Oz', hcov, hloc, hd⟩ hpos θ0 h0 n
  rcases isEmpty_or_nonempty ι with hι | hι
  · have e1 : (fun s => (O s).trLog n) = fun _ => 0 := funext fun s => by
      simp [TKernel.trLog, TKernel.Tr, Matrix.trace]
    have e2 : ((O θ0).inv.mul (O' θ0)).Tr n = 0 := by simp [TKernel.Tr, Matrix.trace]
    rw [e1, e2]
    exact hasDerivWithinAt_const _ _ _
  obtain ⟨ρ, c, C, hρ, hc, hb⟩ := hloc θ0 h0
  refine deriv_of_Icc hS h0 hρ fun a b ha hb' hsub hlo hhi => ?_
  exact trLog_deriv_Icc ⟨ha, hb'⟩ hc (fun s hs => hcov s (hsub hs))
    (fun s hs => hb s (hsub hs) (abs_sub_lt_iff.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩))
    (fun s hs n y y' i j => (hd s (hsub hs) n y y' i j).mono hsub)
    (fun s hs => (hpos s (hsub hs)).2 _ (hcov s (hsub hs)).1) n

/-- **`Part3`**. -/
theorem part3 : _root_.YMFlow.M2.Covariant.Part3 :=
  ⟨fun _ _ _ _ _ _ _ _ hA hA' _ _ h hu => hasCovInv hA hA' h hu,
    fun _ _ _ _ _ _ _ h hu => real_inv h hu, part3c,
    fun ι _ _ adE hA O O' S hS h hpos θ hθ n => dom8 ι adE hA O O' S hS (loc_of_family h) hpos θ hθ n⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
open scoped ComplexOrder
variable {ι ι' ι'' : Type} [Fintype ι] [Fintype ι'] [Fintype ι'']
  {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ} {adE'' : Matrix ι'' ι'' ℝ}
variable [DecidableEq ι] [DecidableEq ι'] (hA : adE.transpose = -adE) (hA' : adE'.transpose = -adE')
  {A A' : TKernel ι ι'} {B : TKernel ι' ι}

include hA hA' in
omit [Fintype ι''] in
theorem inv_AA (hAc : M2.IsCov adE adE' A) (hBc : M2.IsCov adE' adE B) (h1 : A.mul B = TKernel.one)
    (h2 : B.mul A = TKernel.one) : (A.mul A.adj).inv = B.adj.mul B := by
  obtain ⟨Az, hAz⟩ := hAc
  obtain ⟨Bz, hBz⟩ := hBc
  have hAa := cov_adj_real hA hA' hAz
  have hBa := cov_adj_real hA' hA hBz
  have hQ := cov_mul_real hAz hAa
  have hpos := pos_AA hA hA' hAz hBz h1
  obtain ⟨hIc, -, hm'⟩ := real_inv hQ fun k => (hpos.2 _ hQ k).isUnit
  have kA := kbt_of_cov hAz
  have kB := kbt_of_cov hBz
  have kAa := kbt_of_cov hAa
  have kBa := kbt_of_cov hBa
  have kY := kbt_of_cov (cov_mul_real hBa hBz)
  have hY : (A.mul A.adj).mul (B.adj.mul B) = TKernel.one := by
    rw [rmul_assoc kA kAa kY, ← rmul_assoc kAa kBa kB, ← YMFlow.Lib.SUChart.adj_mul, h2, adj_one, rone_mul kB, h1]
  exact rinv_unique (kbt_of_cov hQ) (isCov_kbt hIc) kY hm' hY

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
open scoped ComplexOrder
variable {ι ι' ι'' : Type} [Fintype ι] [Fintype ι'] [Fintype ι'']
  {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ} {adE'' : Matrix ι'' ι'' ℝ}

/-- The ninth clause of `PartDom`: the derivative of `𝔧` for locally uniform families. -/
theorem dom9 : ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] (adE : Matrix ι ι ℝ)
    (adE' : Matrix ι' ι' ℝ), adE.transpose = -adE → adE'.transpose = -adE' →
    ∀ (A A' : ℝ → TKernel ι ι') (Ainv : ℝ → TKernel ι' ι) (S : Set ℝ), Convex ℝ S →
      M2.IsCovDiffFamilyLoc adE adE' A A' S →
      (∀ θ ∈ S, M2.IsCov adE' adE (Ainv θ) ∧ (A θ).mul (Ainv θ) = TKernel.one ∧
        (Ainv θ).mul (A θ) = TKernel.one) →
      ∀ θ ∈ S, ∀ n : Fin 3,
        HasDerivWithinAt (fun s => jfrak (A s) n) (((Ainv θ).mul (A' θ)).Tr n) S θ := by
  intro ι ι' _ _ _ _ adE adE' hA hA' A A' Ainv S hS hfam hinv θ hθ n
  have hQ := family_mul hS hfam (family_adj hA hA' hfam)
  obtain ⟨Az, Az', hc, -, -⟩ := hfam
  have hpos : ∀ θ ∈ S, ((A θ).mul (A θ).adj).adj = (A θ).mul (A θ).adj ∧
      ∀ Oz, ((A θ).mul (A θ).adj).IsCovariantWith adE adE Oz → ∀ k, (tSymbol Oz 0 k).PosDef :=
    fun θ hθ => pos_AA hA hA' (hc θ hθ).1 (hinv θ hθ).1.choose_spec (hinv θ hθ).2.1
  have d := (dom8 ι adE hA _ _ S hS hQ hpos θ hθ n).const_mul (1 / 2)
  rw [inv_AA hA hA' ⟨_, (hc θ hθ).1⟩ (hinv θ hθ).1 (hinv θ hθ).2.1 (hinv θ hθ).2.2,
    tr_AA hA hA' ⟨_, (hc θ hθ).1⟩ ⟨_, (hc θ hθ).2⟩ (hinv θ hθ).1 (hinv θ hθ).2.2] at d
  exact d

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem res_one {z : ℂ} (hz : z ≠ 1) :
    (TKernel.one : TKernel ι ι).resolvent z = (z - 1)⁻¹ • TKernelC.one := by
  have hQ := isCovC_one (0 : Matrix ι ι ℂ)
  have hg : Good (TKernelC.one : TKernelC ι ι) z := fun k => by
    rw [hQ.row0, sym_oneZ]
    have e : z • (1 : Matrix ι ι ℂ) - 1 = (z - 1) • 1 := by rw [sub_smul, one_smul]
    rw [e]
    exact isUnit_smul_one (sub_ne_zero.2 hz)
  have hI := res_hyp hQ hg
  have hne : z - 1 ≠ 0 := sub_ne_zero.2 hz
  have eK : z • TKernelC.one - (TKernel.one : TKernel ι ι).toC = (z - 1) • TKernelC.one := by
    rw [one_toC, sub_smul, one_smul]
  unfold TKernel.resolvent
  rw [one_toC] at eK ⊢
  refine (inv_unique hI.kb (KBt_smul _ KBt_one) hI.kbt ?_ hI.mul_inv).symm
  rw [show z • TKernelC.one - TKernelC.one = (z - 1) • (TKernelC.one : TKernelC ι ι) by
    rw [sub_smul, one_smul], cmul_smul_left, cmul_smul_right, one_cmul, smul_smul, inv_mul_cancel₀ hne,
    one_smul]

theorem one_mem_spec [Nonempty ι] :
    (1 : ℝ) ∈ Icc (TKernel.one : TKernel ι ι).specLo (TKernel.one : TKernel ι ι).specHi := by
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have h := (dom7 ι 0 TKernel.one one_pos_cov).2.2.2.1 0 (Pi.single i0 1)
  have e : ∀ k, ((TKernel.one : TKernel ι ι).toC 0).symbol0 k = 1 := fun k => by
    rw [symbol0_eq, msym_eq (cov_one 0), tSymbol_oneZr]
  simp only [e] at h
  have s1 : (∑ i, star ((Pi.single i0 (1 : ℂ) : ι → ℂ) i) * (Pi.single i0 (1 : ℂ) : ι → ℂ) i) = 1 := by
    rw [Finset.sum_eq_single i0 (fun b _ hb => by simp [hb]) (by simp)]; simp
  have s2 : (∑ i, ∑ j, star ((Pi.single i0 (1 : ℂ) : ι → ℂ) i) *
      ((1 : Matrix ι ι ℂ) i j * (Pi.single i0 (1 : ℂ) : ι → ℂ) j)) = 1 := by
    rw [Finset.sum_eq_single i0 (fun b _ hb => by simp [hb]) (by simp)]
    rw [Finset.sum_eq_single i0 (fun b _ hb => by simp [hb]) (by simp)]; simp
  rw [s1, s2] at h
  simp only [one_re, mul_one] at h
  exact ⟨h.1, h.2⟩

theorem holoC_log_one [Nonempty ι] : (TKernel.one : TKernel ι ι).holoC log = 0 := by
  have hpd : ∀ k, (tSymbol (oneZr (ι := ι)) 0 k).PosDef := fun k => by
    rw [tSymbol_oneZr]; exact Matrix.PosDef.one
  have hA := around0 (cov_one (0 : Matrix ι ι ℝ)) hpd
  have h1 := hA.2.2 1 one_mem_spec
  have hd : DifferentiableOn ℂ log (closedBall (TKernel.one : TKernel ι ι).contourC
      (TKernel.one : TKernel ι ι).contourR) := fun z hz =>
    (differentiableAt_log (mem_slitPlane_iff.2 (Or.inl (hA.ball_sub hz)))).differentiableWithinAt
  have hC := hd.circleIntegral_sub_inv_smul (w := 1) (by rw [mem_ball]; exact_mod_cast h1)
  rw [log_one, smul_zero] at hC
  funext n y y' i j
  simp only [TKernel.holoC, Pi.zero_apply, Matrix.zero_apply]
  have e : (∮ z in C((TKernel.one : TKernel ι ι).contourC, (TKernel.one : TKernel ι ι).contourR),
      log z * (TKernel.one : TKernel ι ι).resolvent z n y y' i j) =
      ∮ z in C((TKernel.one : TKernel ι ι).contourC, (TKernel.one : TKernel ι ι).contourR),
        (TKernelC.one n y y' i j : ℂ) * ((z - 1)⁻¹ • log z) := by
    refine circleIntegral.integral_congr hA.1 fun z hz => ?_
    have hz1 : z ≠ 1 := fun e => by
      rw [mem_sphere] at hz; rw [e] at hz; exact_mod_cast (lt_irrefl _ (hz ▸ h1))
    simp only [res_one hz1, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [e, circleIntegral.integral_const_mul, hC, mul_zero, mul_zero]

theorem trLog_one (n : Fin 3) : (TKernel.one : TKernel ι ι).trLog n = 0 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [TKernel.trLog, TKernel.Tr, Matrix.trace]
  · simp [TKernel.trLog, TKernel.logT, TKernel.Tr, TKernelC.re, holoC_log_one]

end YMFlow.Lib.Misc
