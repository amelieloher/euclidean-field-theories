module

public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Laws
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M2.Statements.OneStep
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc12
public import YMFlow.Lib.Misc.Misc14

/-!
# YMFlow.Lib.Misc.Misc16

Library subject `Misc`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.Covariant.RInv`
- `YMFlow.M2.Proofs.Covariant.CovInv`
- `YMFlow.M2.Proofs.Covariant.Unif`
- `YMFlow.M2.Proofs.ScalingAll.Dec2`
- `YMFlow.M2.Proofs.BypartsP.PBound`
- `YMFlow.M2.Proofs.Covariant.Resolv`
- `YMFlow.M2.Proofs.Covariant.ResolvU`
- `YMFlow.M2.Proofs.CriticalField.Lim2`
- `YMFlow.M2.Proofs.Output.Box`
- `YMFlow.M2.Proofs.Covariant.Circle`
- `YMFlow.M2.Proofs.Covariant.HoloA`
- `YMFlow.M2.Proofs.BypartsP.KMeas`
- `YMFlow.M2.Proofs.Covariant.HoloC`
- `YMFlow.M2.Proofs.Covariant.Swap`
- `YMFlow.M2.Proofs.Covariant.HoloM`
- `YMFlow.M2.Proofs.Covariant.One`
- `YMFlow.M2.Proofs.Covariant.Spec`
- `YMFlow.M2.Proofs.CriticalField.Clause2a`
- `YMFlow.M2.Proofs.Covariant.SpecO`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' : Type}

theorem conjT_one [DecidableEq ι] : conjT (TKernelC.one : TKernelC ι ι) = TKernelC.one := by
  funext n y y'; ext i j
  simp only [conjT, conjK, TKernelC.one, Matrix.map_apply]
  split_ifs <;> simp [Matrix.one_apply]

theorem conjT_toC (O : TKernel ι ι') : conjT O.toC = O.toC := by
  funext n y y'; ext i j; simp [conjT, conjK, TKernel.toC, KernelM.toC]

theorem re_toC_of_conj {K : TKernelC ι ι'} (h : conjT K = K) : K.re.toC = K := by
  funext n y y'; ext i j
  have := congrFun (congrFun (congrFun (congrFun (congrFun h n) y) y') i) j
  simp only [conjT, conjK, Matrix.map_apply] at this
  simp only [TKernel.toC, KernelM.toC, TKernelC.re, Matrix.map_apply]
  exact Complex.conj_eq_iff_re.1 this

theorem one_toC [DecidableEq ι] : (TKernel.one : TKernel ι ι).toC = TKernelC.one := by
  funext n y y'; ext i j
  simp only [TKernel.toC, KernelM.toC, TKernel.one, TKernelC.one, Matrix.map_apply]
  split_ifs <;> simp [Matrix.one_apply]; split_ifs <;> simp

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']

theorem isUnit_of_inv {M : Matrix ι ι' ℂ} {N : Matrix ι' ι ℂ} (h1 : M * N = 1) (h2 : N * M = 1) :
    IsUnit (M.conjTranspose * M) ∧ IsUnit (M * M.conjTranspose) := by
  have e1 : N.conjTranspose * M.conjTranspose = 1 := by
    rw [← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_one]
  have e2 : M.conjTranspose * N.conjTranspose = 1 := by
    rw [← Matrix.conjTranspose_mul, h2, Matrix.conjTranspose_one]
  refine ⟨⟨⟨_, N * N.conjTranspose, ?_, ?_⟩, rfl⟩, ⟨⟨_, N.conjTranspose * N, ?_, ?_⟩, rfl⟩⟩
  · calc M.conjTranspose * M * (N * N.conjTranspose) = M.conjTranspose * (M * N) * N.conjTranspose := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, Matrix.mul_one, e2]
  · calc N * N.conjTranspose * (M.conjTranspose * M) = N * (N.conjTranspose * M.conjTranspose) * M := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [e1, Matrix.mul_one, h2]
  · calc M * M.conjTranspose * (N.conjTranspose * N) = M * (M.conjTranspose * N.conjTranspose) * N := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [e2, Matrix.mul_one, h1]
  · calc N.conjTranspose * N * (M * M.conjTranspose) = N.conjTranspose * (N * M) * M.conjTranspose := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h2, Matrix.mul_one, e1]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Filter Topology
variable {ι ι' ι'' : Type}

/-- A kernel bound with given constants. -/
def KBq (c C : ℝ) (p : ℕ) (K : KernelC ι ι') : Prop :=
  ∀ y y' i j, ‖K y y' i j‖ ≤ C * (1 + (pdist y 0 : ℝ)) ^ p * Real.exp (-(c * pdist y y'))

/-- The same bound for the three coefficients of a `t`-kernel. -/
def KBqt (c C : ℝ) (p : ℕ) (K : TKernelC ι ι') : Prop := ∀ n, KBq c C p (K n)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc.KBq

open YMFlow Filter Topology
variable {ι ι' ι'' : Type}

theorem kb {c C : ℝ} {p : ℕ} {K : KernelC ι ι'} (hc : 0 < c) (hC : 0 ≤ C) (h : KBq c C p K) :
    KB K :=
  ⟨c, C, p, hc, hC, h⟩

end YMFlow.Lib.Misc.KBq

namespace YMFlow.Lib.Misc.KBqt

open YMFlow Filter Topology
variable {ι ι' ι'' : Type}

theorem kbt {c C : ℝ} {p : ℕ} {K : TKernelC ι ι'} (hc : 0 < c) (hC : 0 ≤ C) (h : KBqt c C p K) :
    KBt K := fun n => (h n).kb hc hC

end YMFlow.Lib.Misc.KBqt

namespace YMFlow.Lib.Misc.KB

open YMFlow Filter Topology
variable {ι ι' ι'' : Type}

/-- A kernel bound gives explicit constants. -/
theorem kbq {K : KernelC ι ι'} (h : KB K) : ∃ c C : ℝ, ∃ p : ℕ, 0 < c ∧ 0 ≤ C ∧ KBq c C p K := h

end YMFlow.Lib.Misc.KB

namespace YMFlow.Lib.Misc.KBq

open YMFlow Filter Topology
variable {ι ι' ι'' : Type}

theorem add {c C1 C2 : ℝ} {p : ℕ} {K L : KernelC ι ι'} (hK : KBq c C1 p K) (hL : KBq c C2 p L) :
    KBq c (C1 + C2) p (K + L) := by
  intro y y' i j
  simp only [Pi.add_apply, Matrix.add_apply]
  refine (norm_add_le _ _).trans ?_
  have := add_le_add (hK y y' i j) (hL y y' i j)
  linarith

theorem neg {c C : ℝ} {p : ℕ} {K : KernelC ι ι'} (hK : KBq c C p K) : KBq c C p (-K) := by
  intro y y' i j
  simpa using hK y y' i j

theorem sub {c C1 C2 : ℝ} {p : ℕ} {K L : KernelC ι ι'} (hK : KBq c C1 p K) (hL : KBq c C2 p L) :
    KBq c (C1 + C2) p (K - L) := by
  rw [sub_eq_add_neg]; exact hK.add hL.neg

end YMFlow.Lib.Misc.KBq

namespace YMFlow.Lib.Misc

open scoped ENNReal
open YMFlow MeasureTheory
variable {N : ℕ}

theorem ldist_le_diam {l : ℕ} (es : Fin l → Link ℤ) (s t : Fin l) : ldist (es s) (es t) ≤ tupleDiam es :=
  Finset.le_sup (f := fun st : Fin l × Fin l => ldist (es st.1) (es st.2)) (Finset.mem_univ (s, t))

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Metric
open scoped Nat ENNReal
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}

/-- A vector whose pairings are bounded. -/
theorem norm_le_of_inner_le {w : Lie N} {M : ℝ} (hM : 0 ≤ M) (h : ∀ v : Lie N, inner ℝ w v ≤ M * ‖v‖) :
    ‖w‖ ≤ M := by
  by_cases hw : w = 0
  · rw [hw, norm_zero]; exact hM
  · have h1 := h w
    rw [real_inner_self_eq_norm_sq] at h1
    have hp : 0 < ‖w‖ := norm_pos_iff.2 hw
    nlinarith

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology
variable {ι ι' ι'' : Type}
variable [Fintype ι']

theorem comp_smul_left (a : ℂ) (K : KernelC ι ι') (L : KernelC ι' ι'') :
    (a • K).comp L = a • K.comp L := by
  funext y y''
  simp only [KernelC.comp, Pi.smul_apply, Matrix.smul_mul]
  exact tsum_const_smul'' a

theorem comp_smul_right (a : ℂ) (K : KernelC ι ι') (L : KernelC ι' ι'') :
    K.comp (a • L) = a • K.comp L := by
  funext y y''
  simp only [KernelC.comp, Pi.smul_apply, Matrix.mul_smul]
  exact tsum_const_smul'' a

theorem cmul_smul_left (a : ℂ) (K : TKernelC ι ι') (L : TKernelC ι' ι'') :
    M2.cmul (a • K) L = a • M2.cmul K L := by
  refine YMFlow.Lib.Misc.fin3_ext ?_ ?_ ?_ <;> simp only [cmul_0, cmul_1, cmul_2, Pi.smul_apply, comp_smul_left, smul_add]

theorem cmul_smul_right (a : ℂ) (K : TKernelC ι ι') (L : TKernelC ι' ι'') :
    M2.cmul K (a • L) = a • M2.cmul K L := by
  refine YMFlow.Lib.Misc.fin3_ext ?_ ?_ ?_ <;> simp only [cmul_0, cmul_1, cmul_2, Pi.smul_apply, comp_smul_right, smul_add]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology
variable {ι ι' ι'' : Type}
variable [Fintype ι] [Fintype ι'] {A : Matrix ι ι ℂ} {A' : Matrix ι' ι' ℂ}

/-- The coefficients of the unit. -/
def oneZ [DecidableEq ι] : Pt ℤ → Fin 3 → Matrix ι ι ℂ := fun w n => if w = 0 ∧ n = 0 then 1 else 0

omit [Fintype ι'] in
theorem texp_sub (x : ℂ) (A : Matrix ι ι ℂ) (P Q : Fin 3 → Matrix ι ι' ℂ) :
    texp x A (P - Q) = texp x A P - texp x A Q := by
  refine fin3_ext ?_ ?_ ?_ <;> simp only [texp_0, texp_1, texp_2, Pi.sub_apply, Matrix.mul_sub,
    smul_sub] <;> abel

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology
variable {ι ι' ι'' : Type}
variable [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

/-- The resolvent `(z - Q)⁻¹`. -/
def res (Q : TKernelC ι ι) (z : ℂ) : TKernelC ι ι := TKernelC.inv (z • TKernelC.one - Q)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
variable {Q : TKernelC ι ι} {Qz : Pt ℤ → Fin 3 → Matrix ι ι ℂ}

theorem exists_closedBall_good {V : Set ℂ} (hV : IsOpen V) {w : ℂ} (hw : w ∈ V) :
    ∃ r > 0, Metric.closedBall w r ⊆ V := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hV w hw
  exact ⟨r / 2, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hb⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped Topology ENNReal
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

theorem ptDiam_anchor_le {n : ℕ} (x x' : Pt ℤ) (v : Fin n → Pt ℤ) :
    M2.ptDiam (Fin.append ![x] v) ≤ M2.ptDiam (Fin.append ![x, x'] v) := by
  have key : ∀ i : Fin (1 + n), ∃ i' : Fin (2 + n), Fin.append ![x] v i = Fin.append ![x, x'] v i' := by
    intro i
    induction i using Fin.addCases with
    | left i0 =>
      refine ⟨Fin.castAdd n (0 : Fin 2), ?_⟩
      rw [Fin.append_left, Fin.append_left]
      fin_cases i0; rfl
    | right k => exact ⟨Fin.natAdd 2 k, by rw [Fin.append_right, Fin.append_right]⟩
  unfold M2.ptDiam
  refine Finset.sup_le fun st _ => ?_
  obtain ⟨i', hi⟩ := key st.1
  obtain ⟨j', hj⟩ := key st.2
  rw [hi, hj]
  exact Finset.le_sup (f := fun st : Fin (2 + n) × Fin (2 + n) =>
    pdist (Fin.append ![x, x'] v st.1) (Fin.append ![x, x'] v st.2)) (Finset.mem_univ (i', j'))

/-- A coefficient bound with two anchors gives one with the first anchor. -/
theorem coeff_anchor {G : Field ℤ (Lie N) → ℝ} {B₀ : Field ℤ (Lie N)} {x x' : Pt ℤ} {n : ℕ} {c C : ℝ}
    (hc : 0 ≤ c) (h : M2.CoeffBound G B₀ ![x, x'] n c C) : M2.CoeffBound G B₀ ![x] n c C := by
  refine ⟨h.1, fun fs Ys => ?_⟩
  have h2 := h.2 fs Ys
  rcases le_or_gt 0 (C * ∏ i, ‖Ys i‖) with hP | hP
  · have hle : (M2.ptDiam (Fin.append ![x] fun i => (fs i).1) : ℝ) ≤
        M2.ptDiam (Fin.append ![x, x'] fun i => (fs i).1) := by exact_mod_cast ptDiam_anchor_le x x' (fun i => (fs i).1)
    have he : Real.exp (-(c * M2.ptDiam (Fin.append ![x, x'] fun i => (fs i).1))) ≤
        Real.exp (-(c * M2.ptDiam (Fin.append ![x] fun i => (fs i).1))) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hle hc))
    calc |dirDeriv G B₀ fs Ys| ≤ C * Real.exp (-(c * M2.ptDiam (Fin.append ![x, x'] fun i => (fs i).1))) *
          ∏ i, ‖Ys i‖ := h2
      _ = (C * ∏ i, ‖Ys i‖) * Real.exp (-(c * M2.ptDiam (Fin.append ![x, x'] fun i => (fs i).1))) := by ring
      _ ≤ (C * ∏ i, ‖Ys i‖) * Real.exp (-(c * M2.ptDiam (Fin.append ![x] fun i => (fs i).1))) :=
          mul_le_mul_of_nonneg_left he hP
      _ = _ := by ring
  · exfalso
    have : C * Real.exp (-(c * M2.ptDiam (Fin.append ![x, x'] fun i => (fs i).1))) * ∏ i, ‖Ys i‖ < 0 := by
      have := mul_neg_of_neg_of_pos hP (Real.exp_pos (-(c * M2.ptDiam (Fin.append ![x, x'] fun i => (fs i).1))))
      linarith [show C * Real.exp (-(c * M2.ptDiam (Fin.append ![x, x'] fun i => (fs i).1))) * ∏ i, ‖Ys i‖ =
        C * (∏ i, ‖Ys i‖) * Real.exp (-(c * M2.ptDiam (Fin.append ![x, x'] fun i => (fs i).1))) by ring]
    linarith [abs_nonneg (dirDeriv G B₀ fs Ys)]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Finset
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The cube `[-R, R]⁴` of `ℤ⁴`. -/
def cubeI (R : ℤ) : Finset (Pt ℤ) := Fintype.piFinset fun _ => Icc (-R) R

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric

/-- Circle integrals commute with sums bounded uniformly on the circle. -/
theorem circleIntegral_tsum {β : Type} [Countable β] {F : β → ℂ → ℂ} {c : ℂ} {R : ℝ}
    (b : β → ℝ) (hb : Summable b) (hF : ∀ u, ContinuousOn (F u) (sphere c |R|))
    (hFb : ∀ u, ∀ z ∈ sphere c |R|, ‖F u z‖ ≤ b u) :
    (∮ z in C(c, R), ∑' u, F u z) = ∑' u, ∮ z in C(c, R), F u z := by
  have hcm : ∀ θ, circleMap c R θ ∈ sphere c |R| := circleMap_mem_sphere' c R
  have hcont : ∀ u, Continuous fun θ => F u (circleMap c R θ) := fun u =>
    (hF u).comp_continuous (continuous_circleMap c R) hcm
  refine ((intervalIntegral.hasSum_integral_of_dominated_convergence (fun u _ => |R| * b u)
    (fun u => ?_) (fun u => ?_) ?_ ?_ ?_).tsum_eq).symm
  · have : Continuous fun θ => deriv (circleMap c R) θ • F u (circleMap c R θ) := by
      simp only [deriv_circleMap]
      exact ((continuous_circleMap 0 R).mul continuous_const).smul (hcont u)
    exact this.aestronglyMeasurable
  · refine Eventually.of_forall fun θ _ => ?_
    rw [deriv_circleMap, norm_smul, norm_mul, norm_circleMap_zero, norm_I, mul_one]
    exact mul_le_mul_of_nonneg_left (hFb u _ (hcm θ)) (abs_nonneg R)
  · exact Eventually.of_forall fun θ _ => hb.mul_left _
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun θ _ => ?_
    have hs : Summable fun u => F u (circleMap c R θ) :=
      Summable.of_norm_bounded hb fun u => hFb u _ (hcm θ)
    exact hs.hasSum.const_smul _

theorem conj_intervalIntegral (f : ℝ → ℂ) (a b : ℝ) :
    starRingEnd ℂ (∫ θ in a..b, f θ) = ∫ θ in a..b, starRingEnd ℂ (f θ) := by
  simp only [intervalIntegral, map_sub]
  rw [← integral_conj, ← integral_conj]

theorem conj_circleMap (x R θ : ℝ) : starRingEnd ℂ (circleMap (x : ℂ) R θ) = circleMap (x : ℂ) R (-θ) := by
  simp only [circleMap, map_add, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
  push_cast; ring_nf

/-- The conjugate of a circle integral around a real centre. -/
theorem circleIntegral_conj (x R : ℝ) (h : ℂ → ℂ) :
    starRingEnd ℂ (∮ z in C((x : ℂ), R), h z) =
      -∮ z in C((x : ℂ), R), starRingEnd ℂ (h (starRingEnd ℂ z)) := by
  set f : ℝ → ℂ := fun θ => circleMap 0 R θ * I * starRingEnd ℂ (h (starRingEnd ℂ (circleMap (x : ℂ) R θ)))
  have hf : Function.Periodic f (2 * Real.pi) := fun θ => by
    simp only [f, periodic_circleMap 0 R θ, periodic_circleMap (x : ℂ) R θ]
  have e1 : starRingEnd ℂ (∮ z in C((x : ℂ), R), h z) = ∫ θ in (0 : ℝ)..2 * Real.pi, -f (-θ) := by
    rw [circleIntegral, conj_intervalIntegral]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [f, deriv_circleMap, smul_eq_mul, map_mul, conj_circleMap, neg_neg, Complex.conj_I]
    have : starRingEnd ℂ (circleMap 0 R θ) = circleMap 0 R (-θ) := by
      simpa using conj_circleMap 0 R θ
    rw [this]; ring
  have e2 : (∮ z in C((x : ℂ), R), starRingEnd ℂ (h (starRingEnd ℂ z))) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, f θ := by
    rw [circleIntegral]
    exact intervalIntegral.integral_congr fun θ _ => by simp only [f, deriv_circleMap, smul_eq_mul]
  rw [e1, e2, intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg, neg_zero]
  congr 1
  have := hf.intervalIntegral_add_eq (-(2 * Real.pi)) 0
  simpa using this

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
variable {ι ι' : Type}

/-- The matrix multiplying `P m` in `texp x A P n`. -/
def tcoef [Fintype ι] [DecidableEq ι] (x : ℂ) (A : Matrix ι ι ℂ) (n m : Fin 3) : Matrix ι ι ℂ :=
  if (m : ℕ) ≤ n then ((x ^ ((n : ℕ) - m) / (((n : ℕ) - m).factorial : ℂ))) • A ^ ((n : ℕ) - m) else 0

theorem texp_eq_sum [Fintype ι] [DecidableEq ι] (x : ℂ) (A : Matrix ι ι ℂ) (P : Fin 3 → Matrix ι ι' ℂ)
    (n : Fin 3) : texp x A P n = ∑ m, tcoef x A n m * P m := by
  fin_cases n <;> simp [texp, tcoef, Fin.sum_univ_three, pow_two, Matrix.mul_assoc] <;> abel

theorem texp_apply_sum [Fintype ι] [DecidableEq ι] (x : ℂ) (A : Matrix ι ι ℂ) (P : Fin 3 → Matrix ι ι' ℂ)
    (n : Fin 3) (i : ι) (j : ι') :
    texp x A P n i j = ∑ q : Fin 3 × ι, tcoef x A n q.1 i q.2 * P q.1 q.2 j := by
  rw [texp_eq_sum, Matrix.sum_apply, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply]

theorem circ_lin {β : Type} [Fintype β] {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (w : β → ℂ) (F : β → ℂ → ℂ)
    (hF : ∀ b, CircleIntegrable (fun z => f z * F b z) c R) :
    (∮ z in C(c, R), f z * ∑ b, w b * F b z) = ∑ b, w b * ∮ z in C(c, R), f z * F b z := by
  have e : (fun z => f z * ∑ b, w b * F b z) = fun z => ∑ b, w b * (f z * F b z) := by
    funext z; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
  have hI : ∀ b ∈ (Finset.univ : Finset β), CircleIntegrable (fun z => w b * (f z * F b z)) c R :=
    fun b _ => (hF b).const_fun_smul (a := w b)
  rw [e, circleIntegral.integral_fun_sum hI]
  exact Finset.sum_congr rfl fun b _ => circleIntegral.integral_const_mul _ _ _ _

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
variable {ι ι' : Type}
variable [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {Q : TKernelC ι ι}
  {Qz : Pt ℤ → Fin 3 → Matrix ι ι ℂ} {V : Set ℂ}

/-- `f(Q) = (2πi)⁻¹∮ f(z)(z - Q)⁻¹ dz` over the circle `C(c, R)`. -/
def holoQ (Q : TKernelC ι ι) (f : ℂ → ℂ) (c : ℂ) (R : ℝ) : TKernelC ι ι :=
  fun n y y' i j => (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(c, R), f z * res Q z n y y' i j

theorem holoC_eq (O : TKernel ι ι) (f : ℂ → ℂ) : O.holoC f = holoQ O.toC f O.contourC O.contourR := rfl

/-- The coefficients of `f(Q)`. -/
def holoZ (A : Matrix ι ι ℂ) (Q : TKernelC ι ι) (f : ℂ → ℂ) (c : ℂ) (R : ℝ) :
    Pt ℤ → Fin 3 → Matrix ι ι ℂ :=
  fun w m i j => (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(c, R), f z * kz0 A (res Q z) w m i j

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory Metric YMFlow Filter Topology
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}
variable {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}

/-- The gradient of a function of the Lie algebra by its values on an orthonormal basis. -/
theorem toDual_symm_eq (φ : Lie N →L[ℝ] ℝ) :
    (InnerProductSpace.toDual ℝ (Lie N)).symm φ = ∑ a, φ (lieBasis N a) • lieBasis N a := by
  conv_lhs => rw [← (lieBasis N).sum_repr' ((InnerProductSpace.toDual ℝ (Lie N)).symm φ)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]

/-- The same, with the field first. -/
theorem measurable_coordGrad_of' {α : Type*} [MeasurableSpace α] {L : ℕ+}
    (G : α → Field (Torus L) (Lie N) → ℝ)
    (hG : Measurable fun p : Field (Torus L) (Lie N) × α => G p.2 p.1) (e : Link (Torus L))
    (hd : ∀ a A, DifferentiableAt ℝ (fun X => G a (A + atLink e X)) 0) :
    Measurable fun p : Field (Torus L) (Lie N) × α => coordGrad (G p.2) p.1 e := by
  have key : (fun p : Field (Torus L) (Lie N) × α => coordGrad (G p.2) p.1 e) = fun p =>
      ∑ a, fderiv ℝ (fun X => G p.2 (p.1 + atLink e X)) 0 (lieBasis N a) • lieBasis N a := by
    funext p; unfold coordGrad; exact toDual_symm_eq _
  rw [key]
  refine Finset.measurable_sum _ fun a _ => Measurable.smul_const ?_ _
  have hc : Tendsto (fun k : ℕ => ‖((k : ℝ) + 1)‖) atTop atTop := by
    refine (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).congr fun k => ?_
    rw [Real.norm_of_nonneg (by positivity)]
  have hlim : ∀ p : Field (Torus L) (Lie N) × α, Tendsto (fun k : ℕ => ((k : ℝ) + 1) •
      (G p.2 (p.1 + atLink e (((k : ℝ) + 1)⁻¹ • lieBasis N a)) - G p.2 p.1)) atTop
      (𝓝 (fderiv ℝ (fun X => G p.2 (p.1 + atLink e X)) 0 (lieBasis N a))) := fun p => by
    have h := (hd p.2 p.1).hasFDerivAt.lim (lieBasis N a) hc
    simp only [zero_add, atLink, Pi.single_zero, add_zero] at h
    exact h
  refine measurable_of_tendsto_metrizable (fun k => ?_) (tendsto_pi_nhds.2 hlim)
  exact ((hG.comp ((measurable_fst.add_const _).prodMk measurable_snd)).sub hG).const_smul
    ((k : ℝ) + 1)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem conjT_sub_smul_one (O : TKernel ι ι) (z : ℂ) :
    conjT (z • TKernelC.one - O.toC) = starRingEnd ℂ z • TKernelC.one - O.toC := by
  funext n y y'; ext i j
  have h1 := congrFun (congrFun (congrFun (congrFun (congrFun (conjT_one (ι := ι)) n) y) y') i) j
  have h2 := congrFun (congrFun (congrFun (congrFun (congrFun (conjT_toC O) n) y) y') i) j
  simp only [conjT, conjK, Matrix.map_apply] at h1 h2 ⊢
  simp only [Pi.sub_apply, Pi.smul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub,
    map_mul, h1, h2]

theorem conj_two_pi_I_inv : starRingEnd ℂ ((2 * Real.pi * Complex.I)⁻¹ : ℂ) = -(2 * Real.pi * Complex.I)⁻¹ := by
  simp only [map_inv₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  rw [mul_neg, inv_neg]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
variable {ι ι' ι'' : Type}

/-- **Fubini** for two circle integrals of a continuous function. -/
theorem circleIntegral_swap {F : ℂ → ℂ → ℂ} {c1 c2 : ℂ} {R1 R2 : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (sphere c1 |R1| ×ˢ sphere c2 |R2|)) :
    (∮ z in C(c1, R1), ∮ w in C(c2, R2), F z w) = ∮ w in C(c2, R2), ∮ z in C(c1, R1), F z w := by
  simp only [circleIntegral, ← intervalIntegral.integral_smul]
  have hc : Continuous fun p : ℝ × ℝ => deriv (circleMap c1 R1) p.1 • deriv (circleMap c2 R2) p.2 •
      F (circleMap c1 R1 p.1) (circleMap c2 R2 p.2) := by
    simp only [deriv_circleMap, smul_eq_mul]
    refine (((continuous_circleMap 0 R1).comp continuous_fst).mul continuous_const).mul
      ((((continuous_circleMap 0 R2).comp continuous_snd).mul continuous_const).mul ?_)
    exact hF.comp_continuous (((continuous_circleMap c1 R1).comp continuous_fst).prodMk
      ((continuous_circleMap c2 R2).comp continuous_snd)) fun p =>
      ⟨circleMap_mem_sphere' _ _ _, circleMap_mem_sphere' _ _ _⟩
  rw [intervalIntegral_intervalIntegral_swap]
  · refine intervalIntegral.integral_congr fun φ _ => intervalIntegral.integral_congr fun θ _ => ?_
    simp only [smul_eq_mul]; ring
  · exact (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

/-- A circle integral of a finite double sum with a constraint. -/
theorem circ_sum_ite {F : Fin 3 → Fin 3 → ℂ → ℂ} {c : ℂ} {R : ℝ} (n : Fin 3)
    (hF : ∀ a b, CircleIntegrable (F a b) c R) :
    (∮ z in C(c, R), ∑ a : Fin 3, ∑ b : Fin 3, if (a : ℕ) + b = n then F a b z else 0) =
      ∑ a : Fin 3, ∑ b : Fin 3, if (a : ℕ) + b = n then ∮ z in C(c, R), F a b z else 0 := by
  have hI : ∀ a b : Fin 3, CircleIntegrable (fun z => if (a : ℕ) + b = n then F a b z else 0) c R := by
    intro a b; split_ifs
    · exact hF a b
    · exact circleIntegrable_const 0 c R
  rw [circleIntegral.integral_fun_sum fun a _ => ?_]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [circleIntegral.integral_fun_sum fun b _ => hI a b]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hn : (a : ℕ) + b = n <;> simp [hn, circleIntegral]
  · have e : (fun z => ∑ b : Fin 3, if (a : ℕ) + b = n then F a b z else 0) =
        ∑ b : Fin 3, fun z => if (a : ℕ) + b = n then F a b z else 0 := by
      funext z; simp only [Finset.sum_apply]
    rw [e]
    exact CircleIntegrable.sum Finset.univ fun b _ => hI a b

/-- The kernel `C(1+|y|)^p e^{-c|y-y'|}` in every entry. -/
def rowB (c C : ℝ) (p : ℕ) : KernelC ι ι' :=
  fun y y' _ _ => ((C * (1 + (pdist y 0 : ℝ)) ^ p * Real.exp (-(c * pdist y y')) : ℝ) : ℂ)

theorem KB_cint {c0 : ℂ} {R c C H : ℝ} {p : ℕ} {h : ℂ → ℂ} {L : ℂ → KernelC ι ι'} (hR : 0 ≤ R) (hc : 0 < c) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hL : ∀ z ∈ sphere c0 R, KBq c C p (L z)) (hh : ∀ z ∈ sphere c0 R, ‖h z‖ ≤ H) :
    KB fun y y' i j => ∮ z in C(c0, R), h z * L z y y' i j := by
  refine ⟨c, 2 * Real.pi * R * (H * C), p, hc, by positivity, fun y y' i j => ?_⟩
  refine (circleIntegral.norm_integral_le_of_norm_le_const
    (C := H * (C * (1 + (pdist y 0 : ℝ)) ^ p * Real.exp (-(c * pdist y y')))) hR fun z hz => ?_).trans
    (le_of_eq (by ring))
  rw [norm_mul]
  exact mul_le_mul (hh z hz) (hL z hz y y' i j) (norm_nonneg _) hH

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
variable {ι ι' ι'' : Type}
variable [Fintype ι'] {c0 : ℂ} {R : ℝ} {c C H : ℝ} {p : ℕ} {h : ℂ → ℂ}

omit [Fintype ι'] in
theorem cmul_entry [Fintype ι'] (X : TKernelC ι ι') (M : TKernelC ι' ι'') (n : Fin 3) (y y'' : Pt ℤ)
    (i : ι) (k : ι'') : M2.cmul X M n y y'' i k =
      ∑ a : Fin 3, ∑ b : Fin 3, if (a : ℕ) + b = n then (X a).comp (M b) y y'' i k else 0 := by
  simp only [M2.cmul, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> rfl

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
variable {ι ι' ι'' : Type}
variable [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {Q : TKernelC ι ι}
  {Qz : Pt ℤ → Fin 3 → Matrix ι ι ℂ} {V : Set ℂ}

/-- `holoQ` as a circle integral with the factor `(2πi)⁻¹` inside. -/
theorem holoQ_eq' (Q : TKernelC ι ι) (f : ℂ → ℂ) (c : ℂ) (R : ℝ) :
    holoQ Q f c R = fun n y y' i j =>
      ∮ z in C(c, R), ((2 * Real.pi * Complex.I)⁻¹ * f z) * res Q z n y y' i j := by
  funext n y y' i j
  simp only [holoQ, mul_assoc, circleIntegral.integral_const_mul]

/-- A bound of a continuous function on a circle. -/
theorem exists_bound_sphere {g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hg : ContinuousOn g (sphere c R)) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ z ∈ sphere c R, ‖g z‖ ≤ H := by
  obtain ⟨H, hH⟩ := (isCompact_sphere c R).exists_bound_of_continuousOn hg
  exact ⟨max H 0, le_max_right _ _, fun z hz => (hH z hz).trans (le_max_left _ _)⟩

/-- Cauchy: `∮ f(z)/(w-z) = 0` for `w` outside the disc. -/
theorem circ_div_zero {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {c w : ℂ}
    {R : ℝ} (hR : 0 ≤ R) (hB : closedBall c R ⊆ U) (hw : R < dist w c) :
    (∮ z in C(c, R), f z * (w - z)⁻¹) = 0 := by
  have hwz : ∀ z ∈ closedBall c R, w - z ≠ 0 := fun z hz e => by
    rw [sub_eq_zero] at e; subst e; rw [mem_closedBall] at hz; linarith
  refine circleIntegral_eq_zero_of_differentiable_on_off_countable hR countable_empty ?_ fun z hz => ?_
  · exact (hf.continuousOn.mono hB).mul ((continuousOn_const.sub continuousOn_id).inv₀ hwz)
  · have hz' : z ∈ closedBall c R := ball_subset_closedBall hz.1
    exact (hf.differentiableAt (hU.mem_nhds (hB hz'))).mul
      (((differentiableAt_const w).sub differentiableAt_id).inv (hwz z hz'))

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem herm_decomp {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    M = (hM.eigenvectorUnitary : Matrix ι ι ℂ) * Matrix.diagonal (fun l => (hM.eigenvalues l : ℂ)) *
      star (hM.eigenvectorUnitary : Matrix ι ι ℂ) := by
  have := hM.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at this
  exact this

theorem inv_herm {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {z : ℂ}
    (hz : ∀ l, z ≠ (hM.eigenvalues l : ℂ)) :
    (z • (1 : Matrix ι ι ℂ) - M)⁻¹ = (hM.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun l => (z - (hM.eigenvalues l : ℂ))⁻¹) *
        star (hM.eigenvectorUnitary : Matrix ι ι ℂ) := by
  set U : Matrix ι ι ℂ := (hM.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU1 : U * star U = 1 := Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.2
  have hU2 : star U * U = 1 := Unitary.star_mul_self_of_mem hM.eigenvectorUnitary.2
  have hd : Matrix.diagonal (fun l => z - (hM.eigenvalues l : ℂ)) =
      z • 1 - Matrix.diagonal (fun l => (hM.eigenvalues l : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  have hz1 : z • (1 : Matrix ι ι ℂ) - M =
      U * Matrix.diagonal (fun l => z - (hM.eigenvalues l : ℂ)) * star U := by
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU1,
      ← herm_decomp hM]
  apply Matrix.inv_eq_right_inv
  rw [hz1]
  calc U * Matrix.diagonal (fun l => z - (hM.eigenvalues l : ℂ)) * star U *
        (U * Matrix.diagonal (fun l => (z - (hM.eigenvalues l : ℂ))⁻¹) * star U) =
      U * (Matrix.diagonal (fun l => z - (hM.eigenvalues l : ℂ)) * (star U * U) *
        Matrix.diagonal (fun l => (z - (hM.eigenvalues l : ℂ))⁻¹)) * star U := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
          show (fun l => (z - (hM.eigenvalues l : ℂ)) * (z - (hM.eigenvalues l : ℂ))⁻¹) = fun _ => 1 from
            funext fun l => mul_inv_cancel₀ (sub_ne_zero.2 (hz l)), Matrix.diagonal_one, Matrix.mul_one, hU1]

/-- `(2πi)⁻¹∮(z - M)⁻¹ dz = 1` for a Hermitian `M` with eigenvalues inside the circle. -/
theorem circ_inv_herm {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {c : ℂ} {R : ℝ}
    (hin : ∀ l, (hM.eigenvalues l : ℂ) ∈ ball c R) (i j : ι) :
    (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(c, R), (z • (1 : Matrix ι ι ℂ) - M)⁻¹ i j) =
      (1 : Matrix ι ι ℂ) i j := by
  have hR : 0 < R := (dist_nonneg).trans_lt (hin i)
  set U : Matrix ι ι ℂ := (hM.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU1 : U * star U = 1 := Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.2
  have e : (∮ z in C(c, R), (z • (1 : Matrix ι ι ℂ) - M)⁻¹ i j) =
      ∮ z in C(c, R), ∑ l, U i l * star U l j * (z - (hM.eigenvalues l : ℂ))⁻¹ := by
    refine circleIntegral.integral_congr hR.le fun z hz => ?_
    have hz' : ∀ l, z ≠ (hM.eigenvalues l : ℂ) := fun l e => by
      have := hin l; rw [← e, mem_ball] at this; rw [mem_sphere] at hz; linarith
    rw [inv_herm hM hz', Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_diagonal]; ring
  rw [e, circleIntegral.integral_fun_sum fun l _ => ?_]
  · simp only [circleIntegral.integral_const_mul, circleIntegral.integral_sub_inv_of_mem_ball (hin _)]
    rw [← hU1, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    field_simp
  · refine (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz e => ?_)).circleIntegrable hR.le
    change z - (hM.eigenvalues l : ℂ) = 0 at e
    rw [sub_eq_zero] at e
    have := hin l; rw [← e, mem_ball] at this; rw [mem_sphere] at hz; linarith

theorem conv_delta {a : Pt ℤ → Matrix ι ι ℂ} (z : Pt ℤ) :
    conv a (fun w => if w = 0 then (1 : Matrix ι ι ℂ) else 0) z = a z := by
  simp only [conv]
  rw [tsum_eq_single z fun u hu => by simp [sub_eq_zero, Ne.symm hu]]
  simp

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A : Matrix ι ι ℂ} {Q : TKernelC ι ι} {Qz : Pt ℤ → Fin 3 → Matrix ι ι ℂ} {V : Set ℂ}

omit [Fintype ι] [DecidableEq ι] in
theorem circ_const {c : ℂ} {R : ℝ} (hR : 0 ≤ R) (a : ℂ) : (∮ _ in C(c, R), a) = 0 :=
  circleIntegral_eq_zero_of_differentiable_on_off_countable hR countable_empty continuousOn_const
    fun _ _ => differentiableAt_const _

omit [Fintype ι] in
theorem eq_one_of_idem [Fintype ι] {E E' : TKernelC ι ι} (h0 : E 0 = idK) (h0' : E' 0 = idK)
    (h : E = M2.cmul E E') : E' = TKernelC.one := by
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  rw [cmul_1, h0, h0', idK_comp, comp_idK] at h1
  have e1 : E' 1 = 0 := by
    have := congrArg (fun X => X - E 1) h1
    simp only [add_sub_cancel_right, sub_self] at this
    exact this.symm
  rw [cmul_2, h0, h0', idK_comp, comp_idK, e1, comp_zero_right, add_zero] at h2
  have e2 : E' 2 = 0 := by
    have := congrArg (fun X => X - E 2) h2
    simp only [add_sub_cancel_right, sub_self] at this
    exact this.symm
  exact YMFlow.Lib.Misc.fin3_ext (by rw [h0', one_0]) (by rw [e1, one_1]) (by rw [e2, one_2])

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {U : Matrix ι ι ℂ} (hU1 : U * star U = 1) (hU2 : star U * U = 1)

include hU2 in
theorem ud_mul (a b : ι → ℂ) :
    U * diagonal a * star U * (U * diagonal b * star U) = U * diagonal (fun l => a l * b l) * star U := by
  calc U * diagonal a * star U * (U * diagonal b * star U)
        = U * (diagonal a * (star U * U) * diagonal b) * star U := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU2, Matrix.mul_one, diagonal_mul_diagonal]

include hU1 hU2 in
theorem ud_inv {d : ι → ℂ} (hd : ∀ l, d l ≠ 0) :
    (U * diagonal d * star U)⁻¹ = U * diagonal (fun l => (d l)⁻¹) * star U := by
  apply Matrix.inv_eq_right_inv
  rw [ud_mul hU2, show (fun l => d l * (d l)⁻¹) = fun _ => 1 from funext fun l => mul_inv_cancel₀ (hd l),
    diagonal_one, Matrix.mul_one, hU1]

include hU1 hU2 in
theorem ud_isUnit {d : ι → ℂ} (hd : ∀ l, d l ≠ 0) : IsUnit (U * diagonal d * star U) := by
  refine (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse (B := U * diagonal
    (fun l => (d l)⁻¹) * star U) ?_)
  rw [ud_mul hU2, show (fun l => d l * (d l)⁻¹) = fun _ => 1 from funext fun l => mul_inv_cancel₀ (hd l),
    diagonal_one, Matrix.mul_one, hU1]

omit [DecidableEq ι] in
theorem quad_eq (X : Matrix ι ι ℂ) (v : ι → ℂ) :
    ∑ i, ∑ j, star (v i) * (X i j * v j) = star v ⬝ᵥ (X *ᵥ v) := by
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]

theorem ud_quad (d : ι → ℂ) (v : ι → ℂ) :
    ∑ i, ∑ j, star (v i) * ((U * diagonal d * star U) i j * v j) =
      ∑ l, star ((star U *ᵥ v) l) * (d l * (star U *ᵥ v) l) := by
  rw [quad_eq, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  have : star v ᵥ* U = star (star U *ᵥ v) := by
    rw [star_mulVec, star_eq_conjTranspose, conjTranspose_conjTranspose]
  rw [this]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply]

include hU1 in
theorem ud_norm (v : ι → ℂ) : ∑ i, star (v i) * v i = ∑ l, star ((star U *ᵥ v) l) * (star U *ᵥ v) l := by
  have h := ud_quad (U := U) (fun _ => 1) v
  rw [diagonal_one, Matrix.mul_one, hU1] at h
  simpa [Matrix.one_apply, Finset.sum_ite_eq] using h

include hU2 in
theorem ud_frob (d : ι → ℂ) :
    (((∑ i, ∑ j, ‖(U * diagonal d * star U) i j‖ ^ 2 : ℝ)) : ℂ) = ∑ l, ((‖d l‖ ^ 2 : ℝ) : ℂ) := by
  set X := U * diagonal d * star U
  have hX : star X = U * diagonal (fun l => star (d l)) * star U := by
    simp only [X, star_mul, Matrix.mul_assoc, star_eq_conjTranspose, diagonal_conjTranspose,
      conjTranspose_conjTranspose]
    rfl
  have e1 : (((∑ i, ∑ j, ‖X i j‖ ^ 2 : ℝ)) : ℂ) = (X * star X).trace := by
    push_cast
    simp only [trace, diag, mul_apply, star_eq_conjTranspose, conjTranspose_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [RCLike.star_def, Complex.mul_conj']
  rw [e1, hX, ud_mul hU2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul, trace_diagonal]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [RCLike.star_def, Complex.mul_conj']
  push_cast; ring

include hU2 in
theorem ud_frob_ge (d : ι → ℝ) (l : ι) :
    |d l| ≤ frobC (U * diagonal (fun l => (d l : ℂ)) * star U) := by
  have h := ud_frob hU2 (fun l => (d l : ℂ))
  have h' : (∑ i, ∑ j, ‖(U * diagonal (fun l => (d l : ℂ)) * star U) i j‖ ^ 2 : ℝ) =
      ∑ l, ‖(d l : ℂ)‖ ^ 2 := by exact_mod_cast h
  unfold frobC
  rw [h', ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have e : d l ^ 2 = ‖(d l : ℂ)‖ ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [e]
  exact Finset.single_le_sum (f := fun l => ‖(d l : ℂ)‖ ^ 2) (fun _ _ => by positivity)
    (Finset.mem_univ l)

include hU1 in
theorem ud_quad_bounds (d : ι → ℝ) {lo hi : ℝ} (hd : ∀ l, lo ≤ d l ∧ d l ≤ hi) (v : ι → ℂ) :
    lo * (∑ i, star (v i) * v i).re ≤
      (∑ i, ∑ j, star (v i) * ((U * diagonal (fun l => (d l : ℂ)) * star U) i j * v j)).re ∧
    (∑ i, ∑ j, star (v i) * ((U * diagonal (fun l => (d l : ℂ)) * star U) i j * v j)).re ≤
      hi * (∑ i, star (v i) * v i).re := by
  rw [ud_quad, ud_norm hU1]
  set w := star U *ᵥ v
  have e1 : ∀ l, star (w l) * ((d l : ℂ) * w l) = ((d l * ‖w l‖ ^ 2 : ℝ) : ℂ) := by
    intro l; rw [Complex.star_def]; push_cast; rw [← Complex.conj_mul']; ring
  have e2 : ∀ l, star (w l) * w l = ((‖w l‖ ^ 2 : ℝ) : ℂ) := by
    intro l; rw [Complex.star_def]; push_cast; rw [← Complex.conj_mul']
  simp only [e1, e2, ← Complex.ofReal_sum, Complex.ofReal_re, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hd l).1 (by positivity),
    Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hd l).2 (by positivity)⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {M : Matrix ι ι ℂ} (hM : M.IsHermitian)

theorem eU1 : (hM.eigenvectorUnitary : Matrix ι ι ℂ) * star (hM.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
  Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.2

theorem eU2 : star (hM.eigenvectorUnitary : Matrix ι ι ℂ) * (hM.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
  Unitary.star_mul_self_of_mem hM.eigenvectorUnitary.2

theorem herm_sub (z : ℂ) : z • (1 : Matrix ι ι ℂ) - M = (hM.eigenvectorUnitary : Matrix ι ι ℂ) *
    diagonal (fun l => z - (hM.eigenvalues l : ℂ)) * star (hM.eigenvectorUnitary : Matrix ι ι ℂ) := by
  have hd : diagonal (fun l => z - (hM.eigenvalues l : ℂ)) =
      z • 1 - diagonal (fun l => (hM.eigenvalues l : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [diagonal_apply_ne _ h, one_apply_ne h]
  rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, eU1 hM,
    ← herm_decomp hM]

theorem herm_isUnit_sub {z : ℂ} (hz : ∀ l, z ≠ (hM.eigenvalues l : ℂ)) : IsUnit (z • (1 : Matrix ι ι ℂ) - M) := by
  rw [herm_sub hM]
  exact ud_isUnit (eU1 hM) (eU2 hM) fun l => sub_ne_zero.2 (hz l)

theorem eig_le_frob (l : ι) : |hM.eigenvalues l| ≤ frobC M := by
  have := ud_frob_ge (eU2 hM) hM.eigenvalues l
  rwa [← herm_decomp hM] at this

theorem inv_eig_le_frob (hp : ∀ l, 0 < hM.eigenvalues l) (l : ι) : (hM.eigenvalues l)⁻¹ ≤ frobC M⁻¹ := by
  have e : M⁻¹ = (hM.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun l => (((hM.eigenvalues l)⁻¹ : ℝ) : ℂ)) * star (hM.eigenvectorUnitary : Matrix ι ι ℂ) := by
    conv_lhs => rw [herm_decomp hM]
    rw [ud_inv (eU1 hM) (eU2 hM) fun l => by exact_mod_cast (hp l).ne']
    push_cast; rfl
  have := ud_frob_ge (eU2 hM) (fun l => (hM.eigenvalues l)⁻¹) l
  rw [← e, abs_of_pos (inv_pos.2 (hp l))] at this
  exact this

theorem herm_quad (v : ι → ℂ) {lo hi : ℝ} (hd : ∀ l, lo ≤ hM.eigenvalues l ∧ hM.eigenvalues l ≤ hi) :
    lo * (∑ i, star (v i) * v i).re ≤ (∑ i, ∑ j, star (v i) * (M i j * v j)).re ∧
    (∑ i, ∑ j, star (v i) * (M i j * v j)).re ≤ hi * (∑ i, star (v i) * v i).re := by
  have := ud_quad_bounds (eU1 hM) hM.eigenvalues hd v
  rwa [← herm_decomp hM] at this

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped Topology
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

/-- **The Leibniz rule** for Taylor coefficients. -/
theorem taylorCoeff_mul {f g : ℝ → ℝ} {n : ℕ} (hf : ContDiffAt ℝ n f 0) (hg : ContDiffAt ℝ n g 0) :
    taylorCoeff n (fun t => f t * g t) =
      ∑ i ∈ Finset.range (n + 1), taylorCoeff i f * taylorCoeff (n - i) g := by
  unfold taylorCoeff
  rw [iteratedDeriv_fun_mul hf hg, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h : (n.factorial : ℝ) = n.choose i * i.factorial * (n - i).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hi').symm
  have h1 : (n.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi').ne'
  have h2 : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos i).ne'
  have h3 : ((n - i).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (n - i)).ne'
  rw [h]
  field_simp

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric Matrix
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem continuous_frobC {F : (Dir → ℝ) → Matrix ι ι ℂ} (hF : ∀ i j, Continuous fun k => F k i j) :
    Continuous fun k => frobC (F k) :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((hF i j).norm.pow 2))

omit [DecidableEq ι] in
theorem bdd_frob {F : (Dir → ℝ) → Matrix ι ι ℂ} (hF : ∀ i j, Continuous fun k => F k i j)
    (hper : ∀ k, ∃ k' ∈ kbox, F k' = F k) : BddAbove (range fun k => frobC (F k)) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.image (continuous_frobC hF)).bddAbove
  refine ⟨B, ?_⟩
  rintro _ ⟨k, rfl⟩
  obtain ⟨k', hk', e⟩ := hper k
  exact hB ⟨k', hk', by simp only [e]⟩

omit [DecidableEq ι] in
theorem frobC_empty [IsEmpty ι] (M : Matrix ι ι ℂ) : frobC M = 0 := by
  simp [frobC]

/-- The good region: the right half plane minus the interval. -/
def goodR (lo hi : ℝ) : Set ℂ := {z | 0 < z.re} ∩ (ofReal '' Icc lo hi)ᶜ

theorem isOpen_goodR (lo hi : ℝ) : IsOpen (goodR lo hi) :=
  (isOpen_lt continuous_const continuous_re).inter
    (isCompact_Icc.image continuous_ofReal).isClosed.isOpen_compl

theorem mem_goodR {lo hi : ℝ} {z : ℂ} : z ∈ goodR lo hi ↔ 0 < z.re ∧ ∀ x ∈ Icc lo hi, (x : ℂ) ≠ z := by
  simp only [goodR, mem_inter_iff, mem_setOf_eq, mem_compl_iff, mem_image, not_exists, not_and]

/-- A circle in the right half plane around the interval. -/
def Around (lo hi : ℝ) (c : ℂ) (R : ℝ) : Prop :=
  0 ≤ R ∧ R < c.re ∧ ∀ x ∈ Icc lo hi, dist (x : ℂ) c < R

end YMFlow.Lib.Misc
