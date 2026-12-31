module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.PSeries
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.FlowBounds
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Statements.Laws
public import YMFlow.Lib.Gaussian.Gaussian01
public import YMFlow.Lib.Gaussian.Gaussian03

/-!
# YMFlow.Lib.Gaussian.Gaussian05

Library subject `Gaussian`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.F2_3.Ibp`
- `YMFlow.M2.Proofs.HeatGauss.Heat`
- `YMFlow.M1.Proofs.Fe.Gauss`
- `YMFlow.M1.Proofs.Tail.MomentCore`
- `YMFlow.M2.Proofs.LaplaceAsymp.GaussT`
- `YMFlow.M1.Proofs.ManySteps.Trunc`
- `YMFlow.M1.Proofs.Tail.Moment`
- `YMFlow.M1.Proofs.Tail.FlowMoment`
- `YMFlow.M1.Proofs.F2_3`
- `YMFlow.M1.Proofs.Maxwell.FibreT`
- `YMFlow.M2.Proofs.Curls.FormClosed`
- `YMFlow.M2.Proofs.Curls.Moment`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Gaussian

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Matrix MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem ibp (m : EuclideanSpace ℝ ι) {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef)
    (f : EuclideanSpace ℝ ι → ℝ) (hf : ContDiff ℝ 1 f) (C : ℝ) (q : ℕ)
    (hb : ∀ x, |f x| ≤ C * (1 + ‖x‖) ^ q ∧ ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ q) (i : ι) :
    ∫ x, (x i - m i) * f x ∂(multivariateGaussian m Γ) =
      ∑ j, Γ i j * ∫ x, fderiv ℝ f x (EuclideanSpace.single j 1) ∂(multivariateGaussian m Γ) := by
  obtain ⟨A, hA⟩ := exists_factor hΓ
  rw [← realize m A Γ hA]
  have hT : Continuous fun z : EuclideanSpace ℝ ι => m + YMFlow.matCLM A z := by fun_prop
  have hC := bound_nonneg hb
  have hf' : Continuous fun x => fderiv ℝ f x := hf.continuous_fderiv one_ne_zero
  have hbd := comp_bounds m A (f := f) C q hb
  have hK : 0 ≤ C * (1 + ‖m‖ + ‖YMFlow.matCLM A‖) ^ q := by positivity
  have hφ : ContDiff ℝ 1 (fun z => f (m + YMFlow.matCLM A z)) :=
    hf.comp (contDiff_const.add (YMFlow.matCLM A).contDiff)
  have hfd : ∀ z, fderiv ℝ (fun z => f (m + YMFlow.matCLM A z)) z =
      (fderiv ℝ f (m + YMFlow.matCLM A z)).comp (YMFlow.matCLM A) := fun z =>
    (((hf.differentiable one_ne_zero) _).hasFDerivAt.comp z
      ((YMFlow.matCLM A).hasFDerivAt.const_add m)).fderiv
  have hφb : ∀ z, |f (m + YMFlow.matCLM A z)| ≤ (C * (1 + ‖m‖ + ‖YMFlow.matCLM A‖) ^ q * (1 + ‖YMFlow.matCLM A‖)) *
        (1 + ‖z‖) ^ q ∧ ‖fderiv ℝ (fun z => f (m + YMFlow.matCLM A z)) z‖ ≤
        (C * (1 + ‖m‖ + ‖YMFlow.matCLM A‖) ^ q * (1 + ‖YMFlow.matCLM A‖)) * (1 + ‖z‖) ^ q := by
    intro z
    have hz : 0 ≤ (1 + ‖z‖) ^ q := by positivity
    have h1 : 1 ≤ 1 + ‖YMFlow.matCLM A‖ := by linarith [norm_nonneg (YMFlow.matCLM A)]
    refine ⟨(hbd z).1.trans ?_, ?_⟩
    · calc _ = (C * (1 + ‖m‖ + ‖YMFlow.matCLM A‖) ^ q) * 1 * (1 + ‖z‖) ^ q := by ring
        _ ≤ _ := by gcongr
    · rw [hfd z]
      calc ‖(fderiv ℝ f (m + YMFlow.matCLM A z)).comp (YMFlow.matCLM A)‖
          ≤ ‖fderiv ℝ f (m + YMFlow.matCLM A z)‖ * ‖YMFlow.matCLM A‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ((C * (1 + ‖m‖ + ‖YMFlow.matCLM A‖) ^ q) * (1 + ‖z‖) ^ q) * (1 + ‖YMFlow.matCLM A‖) :=
            mul_le_mul (hbd z).2 (by linarith) (norm_nonneg _) (by positivity)
        _ = _ := by ring
  have hint : ∀ j : ι, Integrable (fun z => fderiv ℝ f (m + YMFlow.matCLM A z) (EuclideanSpace.single j 1))
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    intro j
    refine integrable_std_of_bound ((hf'.comp hT).clm_apply continuous_const).aestronglyMeasurable
      (C * (1 + ‖m‖ + ‖YMFlow.matCLM A‖) ^ q) q fun z => ?_
    calc ‖fderiv ℝ f (m + YMFlow.matCLM A z) (EuclideanSpace.single j 1)‖
        ≤ ‖fderiv ℝ f (m + YMFlow.matCLM A z)‖ * ‖(EuclideanSpace.single j (1 : ℝ))‖ :=
          (fderiv ℝ f _).le_opNorm _
      _ ≤ _ := by simpa using (hbd z).2
  have hm : Measurable fun z : EuclideanSpace ℝ ι => m + YMFlow.matCLM A z := hT.measurable
  have lhs : ∫ x, (x i - m i) * f x ∂((stdGaussian (EuclideanSpace ℝ ι)).map
      (fun z => m + YMFlow.matCLM A z)) =
      ∫ z, inner ℝ (YMFlow.matCLM A.transpose (EuclideanSpace.single i (1 : ℝ))) z *
        f (m + YMFlow.matCLM A z) ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
    have hcont : Continuous fun x : EuclideanSpace ℝ ι => (x i - m i) * f x :=
      ((PiLp.continuous_apply 2 _ i).sub continuous_const).mul hf.continuous
    rw [integral_map hm.aemeasurable hcont.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp [inner_matCLM_single]
  rw [lhs, stein _ hφ _ q (fun z => hφb z)]
  have step : ∀ z, fderiv ℝ (fun z => f (m + YMFlow.matCLM A z)) z
      (YMFlow.matCLM A.transpose (EuclideanSpace.single i (1 : ℝ))) =
      ∑ j, Γ i j * fderiv ℝ f (m + YMFlow.matCLM A z) (EuclideanSpace.single j (1 : ℝ)) := by
    intro z
    rw [hfd z, ContinuousLinearMap.comp_apply, matCLM_matCLM, hA, matCLM_single, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
    congr 1
    exact (hΓ.isHermitian.apply i j).symm.trans (by simp) |>.symm
  simp_rw [step]
  rw [integral_finsetSum _ fun j _ => (hint j).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_map hm.aemeasurable
    ((hf'.clm_apply continuous_const).aestronglyMeasurable)]

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open MeasureTheory ProbabilityTheory MvPolynomial
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem integral_evA_X_mul (S : Matrix σ σ ℝ) (hS : S.PosSemidef) (V : σ → ℝ) (a : σ)
    (q : MvPolynomial σ ℝ) :
    ∫ x, evA V (X a * q) x ∂(multivariateGaussian 0 S) =
      V a * ∫ x, evA V q x ∂(multivariateGaussian 0 S) +
        ∑ b, S a b * ∫ x, evA V (pderiv b q) x ∂(multivariateGaussian 0 S) := by
  obtain ⟨C₀, q₀, hb⟩ := evA_growth' V q
  have hibp := ibp (0 : EuclideanSpace ℝ σ) hS (evA V q) (contDiff_evA V q) C₀ q₀ hb a
  have e1 : ∀ x : EuclideanSpace ℝ σ, evA V (X a * q) x = V a * evA V q x + (x a - (0 : EuclideanSpace ℝ σ) a) * evA V q x := by
    intro x; rw [evA_mul, evA_X]; simp; ring
  have e2 : ∀ (b : σ) (x : EuclideanSpace ℝ σ),
      fderiv ℝ (evA V q) x (EuclideanSpace.single b 1) = evA V (pderiv b q) x := by
    intro b x
    rw [(hasFDerivAt_evA V q x).fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single b (fun c _ hc => by simp [hc]) (by simp)]
    simp
  simp only [e1]
  have hi1 : Integrable (fun x => V a * evA V q x) (multivariateGaussian 0 S) :=
    (integrable_evA S V q).const_mul _
  have hi2 : Integrable (fun x : EuclideanSpace ℝ σ => (x a - (0 : EuclideanSpace ℝ σ) a) * evA V q x)
      (multivariateGaussian 0 S) := by
    refine (integrable_evA S V (X a * q)).sub hi1 |>.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, e1]; ring
  rw [integral_add hi1 hi2, integral_const_mul, hibp]
  simp only [e2]

theorem gauss_poly (S : Matrix σ σ ℝ) (hS : S.PosSemidef) (V : σ → ℝ) (p : MvPolynomial σ ℝ) :
    ∫ x, evA V p x ∂(multivariateGaussian 0 S) = eval V (heatT (fun a b => S a b) p) := by
  have hsym : ∀ a b, S a b = S b a := fun a b => by
    have := hS.isHermitian.apply a b
    simpa using this.symm
  suffices h : ∀ D, ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ D →
      ∫ x, evA V p x ∂(multivariateGaussian 0 S) = eval V (heatT (fun a b => S a b) p) from
    h _ p le_rfl
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
  intro p hp
  -- monomials
  have hmono : ∀ (m : σ →₀ ℕ) (c : ℝ), (m.sum fun _ e => e) ≤ D →
      ∫ x, evA V (monomial m c) x ∂(multivariateGaussian 0 S) =
        eval V (heatN (fun a b => S a b) (D + 1) (monomial m c)) := by
    intro m c hm
    by_cases h0 : m = 0
    · subst h0
      rw [← C_apply, heatN_eq_heatT _ (by simp), heatT_C]
      simp [evA_C]
    · obtain ⟨a, ha⟩ : ∃ a, m a ≠ 0 := by
        by_contra hc
        push Not at hc
        exact h0 (Finsupp.ext hc)
      set m' := m - Finsupp.single a 1
      have hsplit : m = Finsupp.single a 1 + m' := by
        ext b
        by_cases hb : b = a
        · subst hb; simp [m']; omega
        · simp [m', Ne.symm hb]
      have hdeg : (m'.sum fun _ e => e) + 1 = m.sum fun _ e => e := by
        rw [hsplit, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl, add_comm]
      have hq : (monomial m' c).totalDegree ≤ D - 1 := by
        have h1 := totalDegree_monomial_le m' c
        have h2 : (m'.sum fun _ => id) = m'.sum fun _ e => e := rfl
        omega
      have em : monomial m c = X a * monomial m' c := by
        rw [hsplit, X, monomial_mul, one_mul]
      have hXq : (X a * monomial m' c).totalDegree + 1 ≤ D + 1 := by
        have h1 := totalDegree_mul (X a) (monomial m' c)
        rw [totalDegree_X] at h1
        omega
      rw [em, integral_evA_X_mul S hS V a, ih (D - 1) (by omega) _ hq,
        heatN_eq_heatT _ hXq, heatT_X_mul _ hsym]
      simp only [map_add, map_mul, eval_X, map_sum, eval_C]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      have hb := totalDegree_pderiv_le' b (monomial m' c)
      rw [ih (D - 1) (by omega) _ (by omega)]
  have hp' : ∀ N, heatN (fun a b => S a b) N p =
      ∑ m ∈ p.support, heatN (fun a b => S a b) N (monomial m (coeff m p)) := by
    intro N
    conv_lhs => rw [p.as_sum]
    rw [heatN_sum]
  have hint : ∀ m ∈ p.support,
      Integrable (evA V (monomial m (coeff m p))) (multivariateGaussian 0 S) :=
    fun m _ => integrable_evA S V _
  have hsum : ∀ x, evA V p x = ∑ m ∈ p.support, evA V (monomial m (coeff m p)) x := by
    intro x
    simp only [evA]
    rw [← map_sum, ← p.as_sum]
  simp only [hsum]
  rw [integral_finsetSum _ hint, ← heatN_eq_heatT _ (Nat.succ_le_succ hp), hp', map_sum]
  exact Finset.sum_congr rfl fun m hm => hmono m _ ((le_totalDegree hm).trans hp)

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open YMFlow MeasureTheory
variable {N : ℕ}

theorem sum_free {b : ℕ} {L : ℕ+} (f : Link (Torus L) → ℝ) (hf : ∀ e, inTreeT b e → f e = 0) :
    ∑ e, f e = ∑ e : FreeT b L, f e.1 := by
  classical
  have h1 : ∑ e : FreeT b L, f e.1 = ∑ e ∈ Finset.univ.filter (fun e => ¬ inTreeT b e), f e :=
    (Finset.sum_subtype (Finset.univ.filter (fun e => ¬ inTreeT b e)) (fun e => by simp) f).symm
  rw [h1]
  refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_).symm
  exact hf e (by simpa using he)

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open MeasureTheory
open scoped ENNReal
open YMFlow
variable {N : ℕ}

theorem measurable_absSU : Measurable (absSU : SU N → ℝ) :=
  (Real.continuous_sqrt.comp (continuous_const.mul (continuous_rho N))).measurable

theorem tau_lower {c C : ℝ} {Cj : ℕ → ℝ} {L : ℕ+} {α : ℝ} {H : Field (Torus L) (SU N) → ℝ}
    (d : AdmissibleData N c C Cj L α H) : 0 < d.τ ∧ c / Real.sqrt α ≤ d.τ := by
  have hc : 0 < c := d.W.c_pos
  have hα : 0 < α := by linarith [d.three_le]
  have hs : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have h1 := d.tau_bounds.1
  rw [← Real.sqrt_eq_rpow] at h1
  have he : Real.exp (-(Real.log (Real.log α) ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  have he0 : 0 < Real.exp (-(Real.log (Real.log α) ^ 2)) := Real.exp_pos _
  have hτ : 0 < d.τ := by
    by_contra hneg
    rw [not_lt] at hneg
    have : d.τ * Real.sqrt α * Real.exp (-(Real.log (Real.log α) ^ 2)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hneg hs.le) he0.le
    linarith
  refine ⟨hτ, ?_⟩
  rw [div_le_iff₀ hs]
  calc c ≤ d.τ * Real.sqrt α * Real.exp (-(Real.log (Real.log α) ^ 2)) := h1
    _ ≤ d.τ * Real.sqrt α * 1 := by gcongr
    _ = d.τ * Real.sqrt α := mul_one _

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open MeasureTheory Matrix
open scoped RealInnerProductSpace MatrixOrder
variable {N : ℕ} {b : ℕ} {L : ℕ+}

theorem continuous_fieldOfCoord :
    Continuous (fieldOfCoord : EuclideanSpace ℝ (Link (Torus L) × LieIdx N) → Field (Torus L) (Lie N)) := by
  unfold fieldOfCoord
  fun_prop

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open YMFlow
variable {N : ℕ}

theorem evalFin_eq_tsum {l : ℕ} (F : Form N l) (A : Fin l → (Link ℤ →₀ Lie N)) :
    F.evalFin A = ∑' es : Fin l → Link ℤ, F es (fun s => A s (es s)) := by
  classical
  unfold Form.evalFin
  symm
  refine tsum_eq_sum fun es hes => ?_
  obtain ⟨s, hs⟩ : ∃ s, es s ∉ (A s).support := by
    by_contra h
    push Not at h
    exact hes (Fintype.mem_piFinset.2 h)
  exact (F es).map_coord_zero s (Finsupp.notMem_support_iff.1 hs)

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open MeasureTheory
open scoped ENNReal
open YMFlow
variable {N : ℕ}

theorem one_le_log {α : ℝ} (h : 3 ≤ α) : 1 ≤ Real.log α := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1)
    (Real.exp_one_lt_three.le.trans h)

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open MeasureTheory
open scoped ENNReal
open YMFlow
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem law_prob (hJ : _root_.YMFlow.Joint.Stmt N ε K) (F : Flow K) (m : ℕ) (hm : F.Def m) :
    IsProbabilityMeasure (F.law m hm) := by
  have h := (hJ.2 F).1 m hm
  rw [← h.2.2.1]
  haveI := F.isProbabilityMeasure_chainLaw m hm
  exact Measure.isProbabilityMeasure_map h.2.1.aemeasurable

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open MeasureTheory ProbabilityTheory

theorem ibpStmt : _root_.YMFlow.Facts.Gauss.IbpStmt := by
  intro ι _ _ m Γ hΓ f hf ⟨C, q, hb⟩ i
  exact ibp m hΓ f hf C q hb i

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open Set Metric Filter Topology MeasureTheory
open YMFlow

/-- Five integrations by parts on a fibre, with the integral over `[-π,π]` as a set integral. -/
theorem fibre_box (R : ℤ) (hR : R ≠ 0) (u : ℝ → ℂ) (J : Set ℝ) (hJ : IsOpen J)
    (hIJ : Icc (-Real.pi) Real.pi ⊆ J) (hu : ContDiffOn ℝ 5 u J)
    (hb : ∀ j < 5, iteratedDeriv j u (-Real.pi) = iteratedDeriv j u Real.pi) :
    ‖∫ x in Icc (-Real.pi) Real.pi, u x * wave (-(R : ℝ)) x‖ ≤
      (|(R : ℝ)| ^ 5)⁻¹ * ∫ x in (-Real.pi)..Real.pi, ‖iteratedDeriv 5 u x‖ := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have h := ibp_box (-R) (neg_ne_zero.2 hR) u J hJ hIJ hu hb
  push_cast at h
  rwa [abs_neg] at h

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open YMFlow
variable {N : ℕ}

theorem apply_update_eq {l : ℕ} (A : Fin l → (Link ℤ →₀ Lie N)) (i : Fin l)
    (D : Link ℤ →₀ Lie N) (es : Fin l → Link ℤ) :
    (fun j => Function.update A i D j (es j)) = Function.update (fun j => A j (es j)) i (D (es i)) := by
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [Function.update_of_ne h]

theorem evalFin_update_add {l : ℕ} (F : Form N l) (A : Fin l → (Link ℤ →₀ Lie N)) (i : Fin l)
    (B C : Link ℤ →₀ Lie N) :
    F.evalFin (Function.update A i (B + C)) =
      F.evalFin (Function.update A i B) + F.evalFin (Function.update A i C) := by
  classical
  set S : Fin l → Finset (Link ℤ) := fun j => (A j).support ∪ (B.support ∪ C.support)
  have hS : ∀ D : Link ℤ →₀ Lie N, D.support ⊆ B.support ∪ C.support →
      ∀ j, (Function.update A i D j).support ⊆ S j := by
    intro D hD j
    by_cases h : j = i
    · subst h
      simp only [Function.update_self]
      exact hD.trans Finset.subset_union_right
    · rw [Function.update_of_ne h]
      exact Finset.subset_union_left
  rw [evalFin_eq_of_subset F _ S (hS _ Finsupp.support_add),
    evalFin_eq_of_subset F _ S (hS _ Finset.subset_union_left),
    evalFin_eq_of_subset F _ S (hS _ Finset.subset_union_right), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun es _ => ?_
  rw [apply_update_eq, apply_update_eq, apply_update_eq, Finsupp.add_apply,
    ContinuousMultilinearMap.map_update_add]

theorem evalFin_update_zero {l : ℕ} (F : Form N l) (A : Fin l → (Link ℤ →₀ Lie N)) (i : Fin l) :
    F.evalFin (Function.update A i 0) = 0 := by
  have := evalFin_update_add F A i 0 0
  rw [add_zero] at this
  linarith

theorem evalFin_update_sum {l : ℕ} (F : Form N l) (A : Fin l → (Link ℤ →₀ Lie N)) (i : Fin l)
    {ι : Type} (s : Finset ι) (B : ι → Link ℤ →₀ Lie N) :
    F.evalFin (Function.update A i (∑ a ∈ s, B a)) = ∑ a ∈ s, F.evalFin (Function.update A i (B a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using evalFin_update_zero F A i
  | insert a s ha ih => rw [Finset.sum_insert ha, evalFin_update_add, ih, Finset.sum_insert ha]

theorem evalFin_update_sub {l : ℕ} (F : Form N l) (A : Fin l → (Link ℤ →₀ Lie N)) (i : Fin l)
    (B C : Link ℤ →₀ Lie N) :
    F.evalFin (Function.update A i (B - C)) =
      F.evalFin (Function.update A i B) - F.evalFin (Function.update A i C) := by
  have := evalFin_update_add F A i (B - C) C
  rw [sub_add_cancel] at this
  linarith

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open scoped ENNReal
open YMFlow

theorem summable_shift {f : Pt ℤ → ℝ} (hf : Summable f) (z : Pt ℤ) : Summable fun y => f (y - z) :=
  (Equiv.subRight z).summable_iff.2 hf

end YMFlow.Lib.Gaussian
