module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Algebra.Module.Multilinear.Topology
public import YMFlow.Lib.Gaussian.Gaussian01
public import YMFlow.Lib.Gaussian.Gaussian03
public import YMFlow.Lib.Haar.Haar03
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Cstar
public import YMFlow.M1.Defs.Forms
public import YMFlow.M1.Defs.Fourier
public import YMFlow.M1.Defs.Gauge
public import YMFlow.M1.Defs.GaussPoly
public import YMFlow.M1.Defs.Nodes
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Local

/-!
# YMFlow.Lib.Taylor.PJ1

For the M1/M2 lemmas, moved unchanged except for the namespace, `private` and the names of
library lemmas, from:
- `YMFlow.M1.Proofs.LocalFn.Gauge`: `projLink_add_nat`, `projLink_sub_nat`, `segPos_periodic`, `segNeg_periodic`, `segProd_periodic`, `proj_pathPt`, `pathProd_periodic`, `loopHol_periodic`, `gaugeAct_treeGaugeZ`, `G_periodic_eq`
- `YMFlow.M1.Proofs.LocalFn.Line`: `iteratedDeriv_line`, `taylor_line`
- `YMFlow.M1.Proofs.LocalFn.Pair`: `re_star_fourierField_le`, `pair_bounds`
- `YMFlow.M1.Proofs.LocalFn.PolyK`: `derivForm_apply`, `nnnorm_cmm_smul_le`
- `YMFlow.M1.Proofs.LocalFn.Proj`: `gradVec`, `Vsub`, `projM`, `mem_orth_of_orth`, `expand_orth`, `proj_orth`
- `YMFlow.M1.Proofs.LocalFn.Contract`: `Orth`, `smul`, `sum`, `slot_swap`, `GP`, `contract2`
- `YMFlow.M1.Proofs.LocalFn.Contract4`: `sw12`, `sw23`, `rec`, `swap12`, `swap23`, `pair01_23`, `pair02_13`, `pair03_12`
- `YMFlow.M1.Proofs.LocalFn.Slot`: `slot_orth`
- `YMFlow.M1.Proofs.LocalFn.Taylor`: `iteratedFDeriv_chart_eq`
- `YMFlow.M1.Proofs.LocalFn.Wick`: `sum_fin_two`, `sum_fin_four`, `gaussTerm_two`, `vec4`, `gaussTerm_four`
- `YMFlow.M1.Proofs.LocalFn.Reduce`: `cX`, `cX_update`, `slot_orth_X`, `upd2_0`, `upd2_1`, `upd4_0`, `upd4_1`, `upd4_2`, `upd4_3`, `gaussTerm_zero_form`, `cX_injective`, `formGaussExp_eq_sum`, …
-/

@[expose] public section

section

noncomputable section

namespace YMFlow.Lib.Taylor

open YMFlow

variable {N : ℕ} {L : ℕ+}

theorem projLink_add_nat (p : Pt ℤ) (i : Dir) (n : ℕ) :
    projLink L (p + (n : ℤ) • unit i, i) = (proj L p + (n : Torus L) • unit i, i) := by
  refine Prod.ext (funext fun j => ?_) rfl
  by_cases hj : j = i <;> simp [projLink, proj, unit, hj]

theorem projLink_sub_nat (p : Pt ℤ) (i : Dir) (n : ℕ) :
    projLink L (p - (n : ℤ) • unit i, i) = (proj L p - (n : Torus L) • unit i, i) := by
  refine Prod.ext (funext fun j => ?_) rfl
  by_cases hj : j = i <;> simp [projLink, proj, unit, hj]

theorem segPos_periodic {G : Type} [Group G] (U : Link (Torus L) → G) (p : Pt ℤ) (i : Dir) (k : ℕ) :
    segPos (periodic L U) p i k = segPos U (proj L p) i k := by
  induction k with
  | zero => simp [segPos]
  | succ k ih =>
    simp only [segPos, ih, periodic]
    rw [projLink_add_nat]

theorem segNeg_periodic {G : Type} [Group G] (U : Link (Torus L) → G) (p : Pt ℤ) (i : Dir) (k : ℕ) :
    segNeg (periodic L U) p i k = segNeg U (proj L p) i k := by
  induction k with
  | zero => simp [segNeg]
  | succ k ih =>
    simp only [segNeg, ih, periodic]
    rw [projLink_sub_nat]

theorem segProd_periodic {G : Type} [Group G] (U : Link (Torus L) → G) (p : Pt ℤ) (i : Dir) (t : ℤ) :
    segProd (periodic L U) p i t = segProd U (proj L p) i t := by
  unfold segProd
  split_ifs
  · exact segPos_periodic U p i _
  · exact segNeg_periodic U p i _

theorem proj_pathPt (o z : Pt ℤ) (k : ℕ) :
    proj L (pathPt o z k) = pathPt (proj L o) z k := by
  funext j
  simp only [proj, pathPt, Pi.add_apply, Finset.sum_apply]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> simp [unit, Pi.single_apply]

theorem pathProd_periodic {G : Type} [Group G] (U : Link (Torus L) → G) (o z : Pt ℤ) :
    pathProd (periodic L U) o z = pathProd U (proj L o) z := by
  unfold pathProd
  simp only [segProd_periodic, ← proj_pathPt]

theorem loopHol_periodic {G : Type} [Group G] (U : Link (Torus L) → G) (z : Pt ℤ) (i : Dir) :
    loopHol (periodic L U) (0 : Pt ℤ) z i = loopHol U (0 : Pt (Torus L)) z i := by
  unfold loopHol
  simp only [Int.cast_id]
  have h0 : proj L (0 : Pt ℤ) = 0 := by funext j; simp [proj]
  have h1 : (periodic L U) ((0 : Pt ℤ) + fun k => z k, i) =
      U ((0 : Pt (Torus L)) + fun k => ((z k : ℤ) : Torus L), i) := by
    simp only [periodic, projLink]
    congr 1
    refine Prod.ext (funext fun j => ?_) rfl
    simp [proj]
  rw [pathProd_periodic, pathProd_periodic, h1, h0]

/-- On the links of the box, the gauge transformed field is the holonomy of the loop. -/
theorem gaugeAct_treeGaugeZ {G : Type} [Group G] (R : ℕ) (U : Field ℤ (SU N)) (e : Link ℤ)
    (he : InBox R e) :
    gaugeAct (treeGaugeZ 0 R U) U e = loopHol U 0 e.1 e.2 := by
  obtain ⟨h1, h2⟩ := he
  unfold gaugeAct treeGaugeZ loopHol
  rw [if_pos h1, if_pos h2]
  have hpt : ((0 : Pt ℤ) + fun k => (Int.cast (e.1 k) : ℤ)) = e.1 := by
    funext k; simp
  have ht : e.tgt - 0 = e.1 + unit e.2 := by simp [Link.tgt]
  rw [hpt, ht, sub_zero]

/-- On the event `|B| ≤ L < √β`, the gauge transformed periodic field is `exp(β^{-1/2} B)` on the box, and
a gauge invariant function of the links of the box takes the same value at `Ũ` and at it. -/
theorem G_periodic_eq {c₁ : ℝ} (hc : LogRadius N c₁) {G : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)}
    (hD : DependsOn G (X : Set (Link ℤ))) (hinv : GaugeInv G) {R : ℕ} (hX : ∀ e ∈ X, InBox R e)
    {β : ℝ} (hβ : 0 < β) {X₀ : Lie N} (hX₀ : ‖X₀‖ = 1) {Lb : ℝ} (hLb : Lb < Real.sqrt β)
    (U : Field (Torus L) (SU N)) (hB : ∀ e, ‖Bfield β c₁ X₀ R U e‖ ≤ Lb) :
    G (periodic L U) = G (expField ((Real.sqrt β)⁻¹ • Bfield β c₁ X₀ R U)) := by
  have hs : Real.sqrt β ≠ 0 := (Real.sqrt_pos.2 hβ).ne'
  calc G (periodic L U) = G (gaugeAct (treeGaugeZ 0 R (periodic L U)) (periodic L U)) :=
        (hinv _ _).symm
    _ = _ := hD _ _ fun e he => ?_
  have he' : InBox R e := hX e (Finset.mem_coe.1 he)
  rw [gaugeAct_treeGaugeZ (G := SU N) R _ e he', loopHol_periodic]
  have hBe : Bfield β c₁ X₀ R U e = if absSU (loopHol U 0 e.1 e.2) < c₁ then
      Real.sqrt β • logSU (loopHol U 0 e.1 e.2) else Real.sqrt β • X₀ := by
    unfold Bfield
    rw [if_pos he']
  by_cases hlt : absSU (loopHol U 0 e.1 e.2) < c₁
  · simp only [expField, Pi.smul_apply]
    rw [hBe, if_pos hlt, smul_smul, inv_mul_cancel₀ hs, one_smul]
    exact ((hc.2.2.1 _ hlt).2.1).symm
  · exfalso
    have := hB e
    rw [hBe, if_neg hlt, norm_smul, hX₀, mul_one, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.2 hβ)]
      at this
    linarith

end YMFlow.Lib.Taylor
end
end

section

noncomputable section

namespace YMFlow.Lib.Taylor

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The iterated derivatives of `s ↦ h (s a)` are `s ↦ D^j h(s a)[a,…,a]`. -/
theorem iteratedDeriv_line_LocalFn (h : E → ℝ) (a : E) (n : ℕ) (U : Set ℝ) (hU : IsOpen U)
    (hsm : ∀ t ∈ U, ContDiffAt ℝ (n : WithTop ℕ∞) h (t • a)) :
    ∀ j ≤ n, ∀ t ∈ U, iteratedDeriv j (fun s : ℝ => h (s • a)) t =
      iteratedFDeriv ℝ j h (t • a) (fun _ => a) := by
  intro j
  induction j with
  | zero =>
    intro _ t _
    simp [iteratedFDeriv_zero_apply]
  | succ j ih =>
    intro hj t ht
    have hj' : j ≤ n := by omega
    have hev : iteratedDeriv j (fun s : ℝ => h (s • a)) =ᶠ[nhds t]
        fun s => iteratedFDeriv ℝ j h (s • a) (fun _ => a) := by
      filter_upwards [hU.mem_nhds ht] with s hs
      exact ih hj' s hs
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hcd : ContDiffAt ℝ ((j + 1 : ℕ) : WithTop ℕ∞) h (t • a) :=
      (hsm t ht).of_le (by exact_mod_cast hj)
    have hD : DifferentiableAt ℝ (iteratedFDeriv ℝ j h) (t • a) :=
      (hcd.iteratedFDeriv_right (m := 1) (i := j) (by norm_cast; omega)).differentiableAt (by norm_cast)
    have hline : HasDerivAt (fun s : ℝ => s • a) a t := by
      simpa using (hasDerivAt_id t).smul_const a
    have h1 := hD.hasFDerivAt.comp_hasDerivAt t hline
    have h2 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E) ℝ (fun _ => a)).hasFDerivAt.comp_hasDerivAt
      t h1
    refine h2.deriv.trans ?_
    rw [iteratedFDeriv_succ_apply_left]
    rfl

theorem taylor_line [FiniteDimensional ℝ E] (h : E → ℝ) (n : ℕ)
    (hh : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) h 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, ∀ a : E, ‖a‖ ≤ ρ →
      |h a - ∑ j ∈ Finset.range (n + 1), ((j.factorial : ℝ)⁻¹) * iteratedFDeriv ℝ j h 0 (fun _ => a)| ≤
        C * ‖a‖ ^ (n + 1) := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.eventually_nhds_iff.1 (hh.eventually (by simp))
  set ρ := ρ₀ / 2 with hρ
  have hρpos : 0 < ρ := by positivity
  have hcont : ContinuousOn (fun y => ‖iteratedFDeriv ℝ (n + 1) h y‖) (Metric.closedBall (0 : E) ρ) := by
    intro y hy
    have hy' : dist y 0 < ρ₀ := by
      have := Metric.mem_closedBall.1 hy
      rw [dist_zero_right] at this ⊢
      linarith
    have hc := (hball hy').continuousAt_iteratedFDeriv (k := n + 1) le_rfl
    exact hc.norm.continuousWithinAt
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall (0 : E) ρ).exists_bound_of_continuousOn hcont
  refine ⟨ρ, hρpos, C₁ / (n.factorial : ℝ), fun a ha => ?_⟩
  set φ : ℝ → ℝ := fun s => h (s • a) with hφ
  set U : Set ℝ := {t | ‖t • a‖ < ρ₀} with hUdef
  have hUo : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hsm : ∀ t ∈ U, ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) h (t • a) := fun t ht =>
    hball (by rw [dist_zero_right]; exact ht)
  have hIU : Icc (0 : ℝ) 1 ⊆ U := by
    intro t ht
    show ‖t • a‖ < ρ₀
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc t * ‖a‖ ≤ 1 * ‖a‖ := by gcongr; exact ht.2
      _ ≤ ρ := by simpa using ha
      _ < ρ₀ := by rw [hρ]; linarith
  have hline : ∀ t : ℝ, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s : ℝ => s • a) t :=
    fun t => (contDiff_id.smul contDiff_const).contDiffAt
  have hφcd : ∀ t ∈ U, ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) φ t := fun t ht =>
    ContDiffAt.comp t (hsm t ht) ((hline t).of_le (by exact_mod_cast le_top))
  have hcdOn : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) φ (Icc 0 1) := fun t ht =>
    (hφcd t (hIU ht)).contDiffWithinAt
  have hderiv := YMFlow.Lib.Taylor.iteratedDeriv_line_LocalFn h a (n + 1) U hUo hsm
  have hbd : ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin (n + 1) φ (Icc 0 1) y‖ ≤
      C₁ * ‖a‖ ^ (n + 1) := by
    intro y hy
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) (hφcd y (hIU hy)) hy,
      hderiv (n + 1) le_rfl y (hIU hy)]
    have hya : ‖y • a‖ ≤ ρ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hy.1]
      calc y * ‖a‖ ≤ 1 * ‖a‖ := by gcongr; exact hy.2
        _ ≤ ρ := by simpa using ha
    have h1 := hC₁ (y • a) (Metric.mem_closedBall.2 (by simpa [dist_zero_right] using hya))
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
    calc ‖iteratedFDeriv ℝ (n + 1) h (y • a) (fun _ => a)‖
        ≤ ‖iteratedFDeriv ℝ (n + 1) h (y • a)‖ * ∏ _i : Fin (n + 1), ‖a‖ :=
          (iteratedFDeriv ℝ (n + 1) h (y • a)).le_opNorm _
      _ ≤ C₁ * ‖a‖ ^ (n + 1) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          gcongr
  have hT := taylor_mean_remainder_bound (f := φ) (a := 0) (b := 1) (C := C₁ * ‖a‖ ^ (n + 1)) (n := n)
    zero_le_one hcdOn ⟨zero_le_one, le_rfl⟩ hbd
  rw [taylor_within_apply] at hT
  have hterm : ∀ j ∈ Finset.range (n + 1), (((j.factorial : ℝ)⁻¹ * (1 - 0) ^ j) •
      iteratedDerivWithin j φ (Icc 0 1) 0) =
      ((j.factorial : ℝ)⁻¹) * iteratedFDeriv ℝ j h 0 (fun _ => a) := by
    intro j hj
    have hj' : j ≤ n + 1 := by have := Finset.mem_range.1 hj; omega
    have h0 : (0 : ℝ) ∈ U := hIU ⟨le_rfl, zero_le_one⟩
    have hcdj : ContDiffAt ℝ (j : WithTop ℕ∞) φ 0 := (hφcd 0 h0).of_le (by exact_mod_cast hj')
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hcdj ⟨le_rfl, zero_le_one⟩,
      hderiv j hj' 0 h0]
    simp
  rw [Finset.sum_congr rfl hterm] at hT
  have e1 : φ 1 = h a := by simp [hφ]
  rw [e1] at hT
  rw [Real.norm_eq_abs] at hT
  refine hT.trans (le_of_eq ?_)
  simp only [sub_zero, one_pow, mul_one]
  ring

end YMFlow.Lib.Taylor
end
end

section

noncomputable section

namespace YMFlow.Lib.Taylor

open YMFlow MeasureTheory Matrix
open scoped ComplexOrder MatrixOrder

theorem re_star_fourierField_le (g : Field ℤ ℝ) (hg : Summable fun e => |g e|) (k : Dir → ℝ) :
    (star (fourierField g k) ⬝ᵥ fourierField g k).re ≤ 4 * (∑' e, |g e|) ^ 2 := by
  have h1 : (star (fourierField g k) ⬝ᵥ fourierField g k).re = ∑ d, ‖fourierField g k d‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul']
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [h1]
  calc ∑ d, ‖fourierField g k d‖ ^ 2 ≤ ∑ _d : Dir, (∑' e, |g e|) ^ 2 :=
        Finset.sum_le_sum fun d _ =>
          pow_le_pow_left₀ (norm_nonneg _) (YMFlow.Lib.Haar.norm_fourierField_le g hg k d) 2
    _ = 4 * (∑' e, |g e|) ^ 2 := by simp

theorem pair_bounds {Cq : ℝ} {Y : (Dir → ℝ) → Matrix Dir Dir ℂ} (hY : YMFlow.Lib.SUChart.GoodSym Cq Y)
    (hCq : 0 ≤ Cq) (hI : IntegrableOn (fun k => (hsq k)⁻¹) kbox) (g : Field ℤ ℝ)
    (hg : Summable fun e => |g e|) :
    0 ≤ fourierPair Y g g ∧ fourierPair Y g g ≤
      ((2 * Real.pi) ^ 4)⁻¹ * (4 * Cq * ∫ k in kbox, (hsq k)⁻¹) * (∑' e, |g e|) ^ 2 := by
  have hI0 : 0 ≤ ∫ k in kbox, (hsq k)⁻¹ :=
    integral_nonneg fun k => inv_nonneg.2 (YMFlow.Lib.Misc.hsq_nonneg k)
  have hR : 0 ≤ ((2 * Real.pi) ^ 4)⁻¹ * (4 * Cq * ∫ k in kbox, (hsq k)⁻¹) * (∑' e, |g e|) ^ 2 := by
    positivity
  unfold fourierPair
  by_cases hint : Integrable (fun k => star (fourierField g k) ⬝ᵥ (Y k *ᵥ fourierField g k))
      (volume.restrict kbox)
  swap
  · rw [integral_undef hint, Complex.zero_re, mul_zero]
    exact ⟨le_rfl, hR⟩
  rw [← YMFlow.Lib.SUChart.integral_re_complex hint]
  have hmeas : MeasurableSet kbox := by unfold kbox; exact measurableSet_Icc
  constructor
  · refine mul_nonneg (by positivity) (integral_nonneg_of_ae ?_)
    filter_upwards [YMFlow.Lib.Misc.ae_ne_zero_kbox, ae_restrict_mem hmeas] with k hk0 hk
    have := (Matrix.nonneg_iff_posSemidef.1 (hY.1 k hk hk0)).dotProduct_mulVec_nonneg
      (fourierField g k)
    exact (Complex.nonneg_iff.1 this).1
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hint2 : IntegrableOn (fun k => 4 * Cq * (hsq k)⁻¹ * (∑' e, |g e|) ^ 2) kbox :=
      (hI.const_mul (4 * Cq)).mul_const _
    calc ∫ k in kbox, (star (fourierField g k) ⬝ᵥ (Y k *ᵥ fourierField g k)).re
        ≤ ∫ k in kbox, 4 * Cq * (hsq k)⁻¹ * (∑' e, |g e|) ^ 2 := by
          refine integral_mono_ae (Complex.reCLM.integrable_comp hint) hint2 ?_
          filter_upwards [YMFlow.Lib.Misc.ae_ne_zero_kbox, ae_restrict_mem hmeas] with k hk0 hk
          refine (hY.2.2 k hk hk0 _).trans ?_
          have h0 : 0 ≤ Cq * (hsq k)⁻¹ := mul_nonneg hCq (inv_nonneg.2 (YMFlow.Lib.Misc.hsq_nonneg k))
          have := mul_le_mul_of_nonneg_left (re_star_fourierField_le g hg k) h0
          nlinarith
      _ = 4 * Cq * (∫ k in kbox, (hsq k)⁻¹) * (∑' e, |g e|) ^ 2 := by
          rw [integral_mul_const, integral_const_mul]

end YMFlow.Lib.Taylor
end
end

section

noncomputable section

namespace YMFlow.Lib.Taylor

open YMFlow MeasureTheory
open scoped ENNReal NNReal

variable {N : ℕ}

theorem derivForm_apply_LocalFn (G : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ)) (l : ℕ)
    (es : Fin l → Link ℤ) (Y : Fin l → Lie N) :
    derivForm G X l es Y = if h : ∀ i, es i ∈ X then
      iteratedFDeriv ℝ l (chart G X 1) 0 (fun i => Pi.single (⟨es i, h i⟩ : X) (Y i)) else 0 := by
  unfold derivForm
  split_ifs with h
  · simp [derivX]
  · rfl

variable {G : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)} {k : ℕ} {hk : k ≤ 4}
  {hG : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) G X}

/-! ## Norms of `polyK` -/

theorem nnnorm_cmm_smul_le {l : ℕ} (c : ℝ)
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) : ‖c • F‖₊ ≤ ‖c‖₊ * ‖F‖₊ := by
  rw [← NNReal.coe_le_coe]
  push_cast
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  rw [smul_apply, smul_eq_mul, norm_mul]
  have := F.le_opNorm m
  calc ‖c‖ * ‖F m‖ ≤ ‖c‖ * (‖F‖ * ∏ i, ‖m i‖) := by gcongr
    _ = _ := by ring

/-! ## Scalar multiples -/

variable {d : ℕ}

end YMFlow.Lib.Taylor
end
end

section

noncomputable section

namespace YMFlow.Lib.Taylor

open YMFlow

variable (X : Finset (Link ℤ))

/-- The restriction to `X` of the gradient of `φ`, as a vector of `ℝ^X`. -/
def gradVec (φ : Pt ℤ →₀ ℝ) : EuclideanSpace ℝ X := WithLp.toLp 2 fun e : X => grad (⇑φ) e.1

/-- The span of the restrictions of the gradients. -/
def Vsub : Submodule ℝ (EuclideanSpace ℝ X) := Submodule.span ℝ (Set.range (gradVec X))

/-- The matrix of the orthogonal projection onto the complement of `Vsub`. -/
def projM (e e' : X) : ℝ := ((Vsub X)ᗮ.starProjection (EuclideanSpace.single e' (1 : ℝ))) e

theorem mem_orth_of_orth (g : X → ℝ) (hg : ∀ φ : Pt ℤ →₀ ℝ, ∑ e : X, g e * grad (⇑φ) e.1 = 0) :
    (WithLp.toLp 2 g : EuclideanSpace ℝ X) ∈ (Vsub X)ᗮ := by
  rw [Submodule.mem_orthogonal']
  intro u hu
  refine Submodule.span_induction (p := fun u _ => inner ℝ (WithLp.toLp 2 g : EuclideanSpace ℝ X) u = 0)
    ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨φ, rfl⟩
    simp only [gradVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [← hg φ]
    exact Finset.sum_congr rfl fun e _ => by simp [mul_comm]
  · simp
  · intro x y _ _ hx hy
    rw [inner_add_right, hx, hy, add_zero]
  · intro a x _ hx
    rw [inner_smul_right, hx, mul_zero]

theorem expand_orth (g : X → ℝ) (hg : ∀ φ : Pt ℤ →₀ ℝ, ∑ e : X, g e * grad (⇑φ) e.1 = 0) (e : X) :
    g e = ∑ e' : X, projM X e e' * g e' := by
  have h1 := (Submodule.starProjection_eq_self_iff (K := (Vsub X)ᗮ)
    (v := (WithLp.toLp 2 g : EuclideanSpace ℝ X))).2 (mem_orth_of_orth X g hg)
  have h2 : (WithLp.toLp 2 g : EuclideanSpace ℝ X) =
      ∑ e' : X, g e' • EuclideanSpace.single e' (1 : ℝ) := by
    ext x
    simp [Finset.sum_apply, Pi.single_apply]
  have h3 := congrArg (fun v : EuclideanSpace ℝ X => v e) h1
  simp only at h3
  rw [h2] at h3
  rw [← h3]
  simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, projM]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

theorem proj_orth (e' : X) (φ : Pt ℤ →₀ ℝ) : ∑ e : X, projM X e e' * grad (⇑φ) e.1 = 0 := by
  have hmem := Submodule.starProjection_apply_mem ((Vsub X)ᗮ) (EuclideanSpace.single e' (1 : ℝ))
  have hv : gradVec X φ ∈ Vsub X := Submodule.subset_span ⟨φ, rfl⟩
  have := (Submodule.mem_orthogonal _ _).1 hmem _ hv
  simp only [gradVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at this
  rw [← this]
  exact Finset.sum_congr rfl fun e _ => by simp [projM]

end YMFlow.Lib.Taylor
end
end

section

noncomputable section

namespace YMFlow.Lib.Taylor

open YMFlow

variable (X : Finset (Link ℤ))

/-- A function on `X` which is orthogonal to the restrictions of all gradients. -/
def Orth (g : X → ℝ) : Prop := ∀ φ : Pt ℤ →₀ ℝ, ∑ e : X, g e * grad (⇑φ) e.1 = 0

variable {X}

theorem Orth.smul {g : X → ℝ} (c : ℝ) (hg : Orth X g) : Orth X (fun e => c * g e) := by
  intro φ
  simp only [mul_assoc, ← Finset.mul_sum, hg φ, mul_zero]

theorem Orth.sum {κ : Type} (s : Finset κ) {g : κ → X → ℝ} (hg : ∀ k ∈ s, Orth X (g k)) :
    Orth X (fun e => ∑ k ∈ s, g k e) := by
  intro φ
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun k hk => hg k hk φ

/-- One slot: for `g` orthogonal to the gradients, `Σ_e h(e) g(e) = Σ_{e'} (Σ_e h(e) P(e,e')) g(e')`. -/
theorem slot_swap {g : X → ℝ} (hg : Orth X g) (h : X → ℝ) :
    ∑ e, h e * g e = ∑ e', (∑ e, h e * projM X e e') * g e' := by
  have : ∀ e, g e = ∑ e', projM X e e' * g e' := expand_orth X g hg
  calc ∑ e, h e * g e = ∑ e, h e * ∑ e', projM X e e' * g e' :=
        Finset.sum_congr rfl fun e _ => by rw [← this e]
    _ = ∑ e, ∑ e', h e * projM X e e' * g e' :=
        Finset.sum_congr rfl fun e _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ e', ∑ e, h e * projM X e e' * g e' := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun e' _ => by rw [Finset.sum_mul]

/-- The projected kernel `Γ^Π(e', e'') = Σ_{e,e*} P(e,e') Γ(e,e*) P(e*,e'')`. -/
def GP (Γ : X → X → ℝ) (e' e'' : X) : ℝ := ∑ e, ∑ e2, projM X e e' * Γ e e2 * projM X e2 e''

theorem contract2 (Γ W : X → X → ℝ) (h0 : ∀ e1, Orth X (fun e0 => W e0 e1))
    (h1 : ∀ e0, Orth X (W e0)) :
    ∑ e0, ∑ e1, Γ e0 e1 * W e0 e1 = ∑ e0, ∑ e1, GP Γ e0 e1 * W e0 e1 := by
  have hA : ∀ e1, ∑ e0, Γ e0 e1 * W e0 e1 =
      ∑ e0', (∑ e0, Γ e0 e1 * projM X e0 e0') * W e0' e1 := fun e1 =>
    slot_swap (h0 e1) (fun e0 => Γ e0 e1)
  calc ∑ e0, ∑ e1, Γ e0 e1 * W e0 e1 = ∑ e1, ∑ e0, Γ e0 e1 * W e0 e1 := Finset.sum_comm
    _ = ∑ e1, ∑ e0', (∑ e0, Γ e0 e1 * projM X e0 e0') * W e0' e1 :=
        Finset.sum_congr rfl fun e1 _ => hA e1
    _ = ∑ e0', ∑ e1, (∑ e0, Γ e0 e1 * projM X e0 e0') * W e0' e1 := Finset.sum_comm
    _ = ∑ e0', ∑ e1', (∑ e1, (∑ e0, Γ e0 e1 * projM X e0 e0') * projM X e1 e1') * W e0' e1' :=
        Finset.sum_congr rfl fun e0' _ => slot_swap (h1 e0') _
    _ = _ := by
        refine Finset.sum_congr rfl fun e0' _ => Finset.sum_congr rfl fun e1' _ => ?_
        congr 1
        unfold GP
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e2 _ => ?_
        ring

end YMFlow.Lib.Taylor
end
end

section

noncomputable section

namespace YMFlow.Lib.Taylor

open YMFlow

variable {X : Finset (Link ℤ)}

theorem sw12 (f : X → X → X → X → ℝ) :
    ∑ e0, ∑ e1, ∑ e2, ∑ e3, f e0 e1 e2 e3 = ∑ e0, ∑ e1, ∑ e2, ∑ e3, f e0 e2 e1 e3 := by
  refine Finset.sum_congr rfl fun e0 _ => ?_
  exact Finset.sum_comm

theorem sw23 (f : X → X → X → X → ℝ) :
    ∑ e0, ∑ e1, ∑ e2, ∑ e3, f e0 e1 e2 e3 = ∑ e0, ∑ e1, ∑ e2, ∑ e3, f e0 e1 e3 e2 := by
  refine Finset.sum_congr rfl fun e0 _ => Finset.sum_congr rfl fun e1 _ => ?_
  exact Finset.sum_comm

/-- The slot hypotheses of a weight of four slots. -/
structure Slots4 (W : X → X → X → X → ℝ) : Prop where
  s0 : ∀ e1 e2 e3, Orth X (fun e0 => W e0 e1 e2 e3)
  s1 : ∀ e0 e2 e3, Orth X (fun e1 => W e0 e1 e2 e3)
  s2 : ∀ e0 e1 e3, Orth X (fun e2 => W e0 e1 e2 e3)
  s3 : ∀ e0 e1 e2, Orth X (fun e3 => W e0 e1 e2 e3)

theorem Slots4.swap12 {W : X → X → X → X → ℝ} (h : Slots4 W) :
    Slots4 (fun e0 e1 e2 e3 => W e0 e2 e1 e3) :=
  ⟨fun e1 e2 e3 => h.s0 e2 e1 e3, fun e0 e2 e3 => h.s2 e0 e2 e3, fun e0 e1 e3 => h.s1 e0 e1 e3,
    fun e0 e1 e2 => h.s3 e0 e2 e1⟩

theorem Slots4.swap23 {W : X → X → X → X → ℝ} (h : Slots4 W) :
    Slots4 (fun e0 e1 e2 e3 => W e0 e1 e3 e2) :=
  ⟨fun e1 e2 e3 => h.s0 e1 e3 e2, fun e0 e2 e3 => h.s1 e0 e3 e2, fun e0 e1 e3 => h.s3 e0 e1 e3,
    fun e0 e1 e2 => h.s2 e0 e1 e2⟩

theorem pair01_23 (Γ : X → X → ℝ) (W : X → X → X → X → ℝ) (h : Slots4 W) :
    ∑ e0, ∑ e1, ∑ e2, ∑ e3, Γ e0 e1 * Γ e2 e3 * W e0 e1 e2 e3 =
      ∑ e0, ∑ e1, ∑ e2, ∑ e3, GP Γ e0 e1 * GP Γ e2 e3 * W e0 e1 e2 e3 := by
  set V : X → X → ℝ := fun e0 e1 => ∑ e2, ∑ e3, GP Γ e2 e3 * W e0 e1 e2 e3 with hV
  have h1 : ∀ e0 e1, ∑ e2, ∑ e3, Γ e0 e1 * Γ e2 e3 * W e0 e1 e2 e3 =
      Γ e0 e1 * V e0 e1 := by
    intro e0 e1
    have := contract2 Γ (fun e2 e3 => W e0 e1 e2 e3) (fun e3 => h.s2 e0 e1 e3) (fun e2 => h.s3 e0 e1 e2)
    rw [hV]
    simp only
    rw [← this]
    simp only [Finset.mul_sum, mul_assoc]
  have h2 : ∀ e0 e1, ∑ e2, ∑ e3, GP Γ e0 e1 * GP Γ e2 e3 * W e0 e1 e2 e3 =
      GP Γ e0 e1 * V e0 e1 := by
    intro e0 e1
    simp only [hV, Finset.mul_sum, mul_assoc]
  have hV0 : ∀ e1, Orth X (fun e0 => V e0 e1) := fun e1 =>
    Orth.sum _ fun e2 _ => Orth.sum _ fun e3 _ => by
      simpa using (h.s0 e1 e2 e3).smul (GP Γ e2 e3)
  have hV1 : ∀ e0, Orth X (V e0) := fun e0 =>
    Orth.sum _ fun e2 _ => Orth.sum _ fun e3 _ => by
      simpa using (h.s1 e0 e2 e3).smul (GP Γ e2 e3)
  simp_rw [h1, h2]
  exact contract2 Γ V hV0 hV1

theorem pair02_13 (Γ : X → X → ℝ) (W : X → X → X → X → ℝ) (h : Slots4 W) :
    ∑ e0, ∑ e1, ∑ e2, ∑ e3, Γ e0 e2 * Γ e1 e3 * W e0 e1 e2 e3 =
      ∑ e0, ∑ e1, ∑ e2, ∑ e3, GP Γ e0 e2 * GP Γ e1 e3 * W e0 e1 e2 e3 := by
  have := pair01_23 Γ _ h.swap12
  rw [sw12 (fun e0 e1 e2 e3 => Γ e0 e2 * Γ e1 e3 * W e0 e1 e2 e3),
    sw12 (fun e0 e1 e2 e3 => GP Γ e0 e2 * GP Γ e1 e3 * W e0 e1 e2 e3)]
  exact this

theorem pair03_12 (Γ : X → X → ℝ) (W : X → X → X → X → ℝ) (h : Slots4 W) :
    ∑ e0, ∑ e1, ∑ e2, ∑ e3, Γ e0 e3 * Γ e1 e2 * W e0 e1 e2 e3 =
      ∑ e0, ∑ e1, ∑ e2, ∑ e3, GP Γ e0 e3 * GP Γ e1 e2 * W e0 e1 e2 e3 := by
  have := pair02_13 Γ _ h.swap23
  rw [sw23 (fun e0 e1 e2 e3 => Γ e0 e3 * Γ e1 e2 * W e0 e1 e2 e3),
    sw23 (fun e0 e1 e2 e3 => GP Γ e0 e3 * GP Γ e1 e2 * W e0 e1 e2 e3)]
  exact this

end YMFlow.Lib.Taylor
end
end

section

noncomputable section

namespace YMFlow.Lib.Taylor

open YMFlow

variable {N : ℕ}

theorem slot_orth {l : ℕ} (F : Form N l) (hF : F.VanishesOnGrad) (X : Finset (Link ℤ))
    (hX : ∀ es : Fin l → Link ℤ, (∃ i, es i ∉ X) → F es = 0)
    (es : Fin l → Link ℤ) (i : Fin l) (a : Fin l → Lie N) (φ : Pt ℤ →₀ ℝ) :
    ∑ e ∈ X, grad (⇑φ) e * F (Function.update es i e) a = 0 := by
  classical
  set φ' : Pt ℤ →₀ Lie N := φ.mapRange (fun r => r • a i) (zero_smul ℝ _) with hφ'
  set A : Fin l → (Link ℤ →₀ Lie N) := fun j => Finsupp.single (es j) (a j) with hA
  have h0 := hF A i φ'
  set T : Fin l → Finset (Link ℤ) := fun j => if j = i then X ∪ (gradFin φ').support else {es j}
    with hT
  have hsub : ∀ j, (Function.update A i (gradFin φ') j).support ⊆ T j := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp [hT]
    · simp only [Function.update_of_ne hj, hT, if_neg hj, hA]
      exact Finsupp.support_single_subset
  rw [YMFlow.Lib.Gaussian.evalFin_eq_of_subset F _ T hsub] at h0
  have hg : ∀ e, gradFin φ' e = grad (⇑φ) e • a i := by
    intro e
    simp [gradFin_apply, grad, hφ']
    rw [← sub_smul]
  have hbij : ∑ es' ∈ Fintype.piFinset T,
      F es' (fun j => Function.update A i (gradFin φ') j (es' j)) =
      ∑ e ∈ X ∪ (gradFin φ').support, grad (⇑φ) e * F (Function.update es i e) a := by
    refine Finset.sum_nbij' (fun es' => es' i) (fun e => Function.update es i e) ?_ ?_ ?_ ?_ ?_
    · intro es' hes'
      simpa [hT] using (Fintype.mem_piFinset.1 hes') i
    · intro e he
      refine Fintype.mem_piFinset.2 fun j => ?_
      by_cases hj : j = i
      · subst hj; simpa [hT] using he
      · simp [hT, hj]
    · intro es' hes'
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · have := (Fintype.mem_piFinset.1 hes') j
        simp only [hT, if_neg hj, Finset.mem_singleton] at this
        simp [hj, this]
    · intro e _
      simp
    · intro es' hes'
      have hes'' : es' = Function.update es i (es' i) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · have := (Fintype.mem_piFinset.1 hes') j
          simp only [hT, if_neg hj, Finset.mem_singleton] at this
          simp [hj, this]
      rw [hes'']
      simp only [Function.update_self]
      have hv : (fun j => Function.update A i (gradFin φ') j (Function.update es i (es' i) j)) =
          Function.update a i (grad (⇑φ) (es' i) • a i) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [hg]
        · simp [Function.update_of_ne hj, hA]
      rw [hv, ContinuousMultilinearMap.map_update_smul, Function.update_eq_self]
      rfl
  rw [hbij] at h0
  rw [← h0]
  refine Finset.sum_subset Finset.subset_union_left fun e _ he => ?_
  rw [hX _ ⟨i, by simpa using he⟩]
  simp

end YMFlow.Lib.Taylor
end
end

section

noncomputable section

namespace YMFlow.Lib.Taylor

open YMFlow

variable {N : ℕ} {G : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)}

/-- `D^l h(0)[a,…,a]` for the chart `h = G(exp ·)` at the field `a = A|_X`, as a finite sum over the
tuples of links of `X`. -/
theorem iteratedFDeriv_chart_eq (l : ℕ) (A : Field ℤ (Lie N)) :
    iteratedFDeriv ℝ l (chart G X 1) 0 (fun _ => fun f : X => A f.1) =
      ∑ es ∈ Fintype.piFinset (fun _ : Fin l => X), derivForm G X l es (fun i => A (es i)) := by
  classical
  have hv : (fun _ : Fin l => fun f : X => A f.1) =
      fun _ => ∑ x : X, Pi.single x (A x.1) := by
    funext i
    exact (Finset.univ_sum_single (fun x : X => A x.1)).symm
  rw [hv]
  have := (iteratedFDeriv ℝ l (chart G X 1) 0).map_sum
    (fun (_ : Fin l) (x : X) => (Pi.single x (A x.1) : X → Lie N))
  rw [this]
  refine Finset.sum_bij (fun f _ => fun i => (f i).1) (fun f _ => ?_) (fun f _ g _ hfg => ?_)
    (fun es hes => ?_) (fun f _ => ?_)
  · exact Fintype.mem_piFinset.2 fun i => (f i).2
  · funext i
    exact Subtype.ext (congrFun hfg i)
  · exact ⟨fun i => ⟨es i, Fintype.mem_piFinset.1 hes i⟩, Finset.mem_univ _, rfl⟩
  · rw [YMFlow.Lib.Taylor.derivForm_apply_LocalFn, dif_pos (fun i => (f i).2)]

end YMFlow.Lib.Taylor
end
end

section

noncomputable section

namespace YMFlow.Lib.Taylor

open YMFlow MeasureTheory ProbabilityTheory

variable {N : ℕ}

theorem sum_fin_two {A : Type} [Fintype A] (g : (Fin 2 → A) → ℝ) :
    ∑ α : Fin 2 → A, g α = ∑ a : A, ∑ b : A, g ![a, b] := by
  rw [YMFlow.Lib.Gaussian.sum_pi_succ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [YMFlow.Lib.Gaussian.sum_pi_succ]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_unique]
  congr 1

theorem sum_fin_four {A : Type} [Fintype A] (g : (Fin 4 → A) → ℝ) :
    ∑ α : Fin 4 → A, g α = ∑ a : A, ∑ b : A, ∑ c : A, ∑ d : A, g ![a, b, c, d] := by
  rw [YMFlow.Lib.Gaussian.sum_pi_succ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [YMFlow.Lib.Gaussian.sum_pi_succ]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [YMFlow.Lib.Gaussian.sum_pi_succ]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [YMFlow.Lib.Gaussian.sum_pi_succ]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_unique]
  congr 1

theorem gaussTerm_two (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) (Γ : Kern)
    (es : Fin 2 → Link ℤ) (hpsd : (covMat (N := N) Γ es).PosSemidef)
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Lie N) ℝ) :
    gaussTerm Γ 0 es F = Γ (es 0) (es 1) * ∑ a, F (fun _ => lieBasis N a) := by
  rw [YMFlow.Lib.Gaussian.gaussTerm_eq_sum hM Γ es hpsd F, sum_fin_two, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h : ∀ b : LieIdx N, ∫ x : EuclideanSpace ℝ (Fin 2 × LieIdx N), x (0, a) * x (1, b)
      ∂(multivariateGaussian 0 (covMat Γ es)) = if a = b then Γ (es 0) (es 1) else 0 := fun b => by
    rw [YMFlow.Lib.Gaussian.integral_coord_mul hpsd]
    simp [covMat]
  simp_rw [h]
  rw [Finset.sum_eq_single a]
  · have : (fun i : Fin 2 => lieBasis N (![a, a] i)) = fun _ => lieBasis N a := by
      funext i
      fin_cases i <;> rfl
    rw [this, if_pos rfl, mul_comm]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem vec4 (a b c d : LieIdx N) :
    (fun i : Fin 4 => lieBasis N (![a, b, c, d] i)) = ![lieBasis N a, lieBasis N b, lieBasis N c, lieBasis N d] := by
  funext i
  fin_cases i <;> rfl

theorem gaussTerm_four (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) (Γ : Kern)
    (es : Fin 4 → Link ℤ) (hpsd : (covMat (N := N) Γ es).PosSemidef)
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Lie N) ℝ) :
    gaussTerm Γ 0 es F =
      Γ (es 0) (es 1) * Γ (es 2) (es 3) *
          ∑ a, ∑ c, F ![lieBasis N a, lieBasis N a, lieBasis N c, lieBasis N c] +
        Γ (es 0) (es 2) * Γ (es 1) (es 3) *
          ∑ a, ∑ b, F ![lieBasis N a, lieBasis N b, lieBasis N a, lieBasis N b] +
        Γ (es 0) (es 3) * Γ (es 1) (es 2) *
          ∑ a, ∑ b, F ![lieBasis N a, lieBasis N b, lieBasis N b, lieBasis N a] := by
  rw [YMFlow.Lib.Gaussian.gaussTerm_eq_sum hM Γ es hpsd F, sum_fin_four]
  have h : ∀ a b c d : LieIdx N, ∫ x : EuclideanSpace ℝ (Fin 4 × LieIdx N),
      ∏ i, x (i, (![a, b, c, d] : Fin 4 → LieIdx N) i) ∂(multivariateGaussian 0 (covMat Γ es)) =
      (if a = b then Γ (es 0) (es 1) else 0) * (if c = d then Γ (es 2) (es 3) else 0) +
      (if a = c then Γ (es 0) (es 2) else 0) * (if b = d then Γ (es 1) (es 3) else 0) +
      (if a = d then Γ (es 0) (es 3) else 0) * (if b = c then Γ (es 1) (es 2) else 0) := by
    intro a b c d
    simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three]
    rw [YMFlow.Lib.Gaussian.integral_coord_mul4 hM hpsd]
    simp [covMat]
  simp_rw [h]
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  congr 1
  · simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, vec4]
    simp only [← Finset.sum_mul]
    ring
  · simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      vec4]
    simp only [← Finset.sum_mul]
    ring
  · simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, vec4]
    simp only [← Finset.sum_mul]
    ring

end YMFlow.Lib.Taylor
end
end

section

noncomputable section

namespace YMFlow.Lib.Taylor

open YMFlow MeasureTheory ProbabilityTheory

variable {N : ℕ} {X : Finset (Link ℤ)}

/-- The tuple of links of a tuple of elements of `X`. -/
def cX {l : ℕ} (es : Fin l → X) : Fin l → Link ℤ := fun i => (es i).1

theorem cX_update {l : ℕ} (es : Fin l → X) (i : Fin l) (e : X) :
    Function.update (cX es) i e.1 = cX (Function.update es i e) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [cX]
  · simp [cX, Function.update_of_ne hj]

theorem slot_orth_X {l : ℕ} (F : Form N l) (hF : F.VanishesOnGrad)
    (hX : ∀ es : Fin l → Link ℤ, (∃ i, es i ∉ X) → F es = 0)
    (es : Fin l → X) (i : Fin l) (a : Fin l → Lie N) :
    Orth X (fun e => F (cX (Function.update es i e)) a) := by
  intro φ
  have h := slot_orth F hF X hX (cX es) i a φ
  rw [← Finset.sum_coe_sort X] at h
  simp only [cX_update] at h
  rw [← h]
  exact Finset.sum_congr rfl fun e _ => mul_comm _ _

theorem upd2_0 (e0 e1 e : X) : Function.update ![e0, e1] 0 e = ![e, e1] := by
  funext j; fin_cases j <;> simp [Function.update]

theorem upd2_1 (e0 e1 e : X) : Function.update ![e0, e1] 1 e = ![e0, e] := by
  funext j; fin_cases j <;> simp [Function.update]

theorem upd4_0 (e0 e1 e2 e3 e : X) :
    Function.update ![e0, e1, e2, e3] 0 e = ![e, e1, e2, e3] := by
  funext j; fin_cases j <;> simp [Function.update]

theorem upd4_1 (e0 e1 e2 e3 e : X) :
    Function.update ![e0, e1, e2, e3] 1 e = ![e0, e, e2, e3] := by
  funext j; fin_cases j <;> simp [Function.update]

theorem upd4_2 (e0 e1 e2 e3 e : X) :
    Function.update ![e0, e1, e2, e3] 2 e = ![e0, e1, e, e3] := by
  funext j; fin_cases j <;> simp [Function.update]

theorem upd4_3 (e0 e1 e2 e3 e : X) :
    Function.update ![e0, e1, e2, e3] 3 e = ![e0, e1, e2, e] := by
  funext j; fin_cases j <;> simp [Function.update]

theorem gaussTerm_zero_form {l : ℕ} (Γ : Kern) (es : Fin l → Link ℤ) :
    gaussTerm (N := N) Γ 0 es 0 = 0 := by
  simp [gaussTerm]

theorem cX_injective {l : ℕ} : Function.Injective (cX (X := X) (l := l)) := by
  intro f g h
  funext i
  exact Subtype.ext (congrFun h i)

theorem formGaussExp_eq_sum {l : ℕ} (F : Form N l)
    (hX : ∀ es : Fin l → Link ℤ, (∃ i, es i ∉ X) → F es = 0) (Γ : Kern) :
    formGaussExp F 0 Γ = ∑ es : Fin l → X, gaussTerm Γ 0 (cX es) (F (cX es)) := by
  classical
  unfold formGaussExp
  rw [tsum_eq_sum (s := (Finset.univ : Finset (Fin l → X)).image cX)]
  · rw [Finset.sum_image fun f _ g _ h => cX_injective h]
  · intro es hes
    have : ∃ i, es i ∉ X := by
      by_contra h
      push Not at h
      exact hes (Finset.mem_image.2 ⟨fun i => ⟨es i, h i⟩, Finset.mem_univ _, rfl⟩)
    rw [hX es this, gaussTerm_zero_form]

/-- The trace weight of a form of degree two. -/
def W2 (F : Form N 2) (e0 e1 : X) : ℝ := ∑ a, F (cX ![e0, e1]) (fun _ => lieBasis N a)

theorem formGaussExp_two (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) (F : Form N 2)
    (hX : ∀ es : Fin 2 → Link ℤ, (∃ i, es i ∉ X) → F es = 0) (Γ : Kern)
    (hG : ∀ (l : ℕ) (es : Fin l → Link ℤ), (Matrix.of fun i j : Fin l => Γ (es i) (es j)).PosSemidef) :
    formGaussExp F 0 Γ = ∑ e0 : X, ∑ e1 : X, Γ e0.1 e1.1 * W2 F e0 e1 := by
  rw [formGaussExp_eq_sum F hX, sum_fin_two]
  refine Finset.sum_congr rfl fun e0 _ => Finset.sum_congr rfl fun e1 _ => ?_
  rw [gaussTerm_two hM Γ _ (covMat_posSemidef Γ _ (hG 2 _))]
  rfl

theorem W2_slots (F : Form N 2) (hF : F.VanishesOnGrad)
    (hX : ∀ es : Fin 2 → Link ℤ, (∃ i, es i ∉ X) → F es = 0) :
    (∀ e1 : X, Orth X (fun e0 => W2 F e0 e1)) ∧ ∀ e0 : X, Orth X (W2 F e0) := by
  constructor
  · intro e1
    refine Orth.sum _ fun a _ => ?_
    simpa [upd2_0] using slot_orth_X F hF hX ![e1, e1] 0 (fun _ => lieBasis N a)
  · intro e0
    refine Orth.sum _ fun a _ => ?_
    simpa [upd2_1] using slot_orth_X F hF hX ![e0, e0] 1 (fun _ => lieBasis N a)

/-- A trace weight of a form of degree four. -/
def Wv (F : Form N 4) (v : LieIdx N → LieIdx N → Fin 4 → Lie N) (e0 e1 e2 e3 : X) : ℝ :=
  ∑ a, ∑ c, F (cX ![e0, e1, e2, e3]) (v a c)

theorem Wv_slots (F : Form N 4) (hF : F.VanishesOnGrad)
    (hX : ∀ es : Fin 4 → Link ℤ, (∃ i, es i ∉ X) → F es = 0)
    (v : LieIdx N → LieIdx N → Fin 4 → Lie N) : Slots4 (Wv (X := X) F v) := by
  refine ⟨fun e1 e2 e3 => ?_, fun e0 e2 e3 => ?_, fun e0 e1 e3 => ?_, fun e0 e1 e2 => ?_⟩
  · refine Orth.sum _ fun a _ => Orth.sum _ fun c _ => ?_
    simpa [upd4_0] using slot_orth_X F hF hX ![e1, e1, e2, e3] 0 (v a c)
  · refine Orth.sum _ fun a _ => Orth.sum _ fun c _ => ?_
    simpa [upd4_1] using slot_orth_X F hF hX ![e0, e0, e2, e3] 1 (v a c)
  · refine Orth.sum _ fun a _ => Orth.sum _ fun c _ => ?_
    simpa [upd4_2] using slot_orth_X F hF hX ![e0, e1, e1, e3] 2 (v a c)
  · refine Orth.sum _ fun a _ => Orth.sum _ fun c _ => ?_
    simpa [upd4_3] using slot_orth_X F hF hX ![e0, e1, e2, e2] 3 (v a c)

/-- The three trace weights of a form of degree four. -/
def Wa (F : Form N 4) : X → X → X → X → ℝ :=
  Wv F fun a c => ![lieBasis N a, lieBasis N a, lieBasis N c, lieBasis N c]

def Wb (F : Form N 4) : X → X → X → X → ℝ :=
  Wv F fun a c => ![lieBasis N a, lieBasis N c, lieBasis N a, lieBasis N c]

def Wc (F : Form N 4) : X → X → X → X → ℝ :=
  Wv F fun a c => ![lieBasis N a, lieBasis N c, lieBasis N c, lieBasis N a]

theorem formGaussExp_four (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) (F : Form N 4)
    (hX : ∀ es : Fin 4 → Link ℤ, (∃ i, es i ∉ X) → F es = 0) (Γ : Kern)
    (hG : ∀ (l : ℕ) (es : Fin l → Link ℤ), (Matrix.of fun i j : Fin l => Γ (es i) (es j)).PosSemidef) :
    formGaussExp F 0 Γ = ∑ e0 : X, ∑ e1 : X, ∑ e2 : X, ∑ e3 : X,
      (Γ e0.1 e1.1 * Γ e2.1 e3.1 * Wa F e0 e1 e2 e3 + Γ e0.1 e2.1 * Γ e1.1 e3.1 * Wb F e0 e1 e2 e3 +
        Γ e0.1 e3.1 * Γ e1.1 e2.1 * Wc F e0 e1 e2 e3) := by
  rw [formGaussExp_eq_sum F hX, sum_fin_four]
  refine Finset.sum_congr rfl fun e0 _ => Finset.sum_congr rfl fun e1 _ =>
    Finset.sum_congr rfl fun e2 _ => Finset.sum_congr rfl fun e3 _ => ?_
  rw [gaussTerm_four hM Γ _ (covMat_posSemidef Γ _ (hG 4 _))]
  rfl

end YMFlow.Lib.Taylor
end
end
