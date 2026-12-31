module

public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Data.Set.Finite.List
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Facts
public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Haar.Haar02
public import YMFlow.Lib.Haar.Haar04
public import YMFlow.Lib.Laplace.Laplace04
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.LatticeSym.LatticeSym04
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc12
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Misc.Misc16
public import YMFlow.Lib.Misc.Misc17
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.Resolvent.Resolvent01
public import YMFlow.Lib.Resolvent.Resolvent05
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.SUChart.SUChart08
public import YMFlow.Lib.Series.Series01

/-!
# YMFlow.Lib.Misc.Misc18

Library subject `Misc`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.Covariant.Part1`
- `YMFlow.M2.Proofs.Covariant.Part2`
- `YMFlow.M2.Proofs.Covariant.RInv`
- `YMFlow.M2.Proofs.Covariant.Resolv`
- `YMFlow.M2.Proofs.Covariant.RAlg`
- `YMFlow.M2.Proofs.Covariant.Jfr`
- `YMFlow.M2.Proofs.Covariant.P45`
- `YMFlow.M2.Proofs.Covariant.Blk`
- `YMFlow.M2.Proofs.Actions.Lin`
- `YMFlow.M2.Proofs.PertStep.Lin`
- `YMFlow.M2.Proofs.PertStep.Tools`
- `YMFlow.M2.Proofs.TreePolyN.Theta`
- `YMFlow.M2.Proofs.HSForm.Proj`
- `YMFlow.M2.Proofs.Image.Basic`
- `YMFlow.M2.Proofs.Output.LapInt`
- `YMFlow.M2.Proofs.CovOps.QDer`
- `YMFlow.M2.Proofs.PertStep.Init`
- `YMFlow.M2.Proofs.Covariant.One`
- `YMFlow.M2.Proofs.Covariant.Holo`
- `YMFlow.M2.Proofs.Covariant.HolU`
- `YMFlow.M2.Proofs.Covariant.Real`
- `YMFlow.M2.Proofs.Covariant.PFam2`
- `YMFlow.M2.Proofs.Covariant.Kernel`
- `YMFlow.M2.Proofs.Covariant.Mag`
- `YMFlow.M2.Proofs.Covariant.Prod`
- `YMFlow.M2.Proofs.Covariant.TAlg`
- `YMFlow.M2.Proofs.Covariant.MagT`
- `YMFlow.M2.Proofs.Covariant.Unif`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' : Type}
variable [Fintype ι] [Fintype ι'] [Fintype ι''] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}
  {adE'' : Matrix ι'' ι'' ℝ}

omit [Fintype ι''] in
/-- Coefficients are unique (11:109). -/
theorem coef_unique {O : TKernel ι ι'} {Oz Pz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ}
    (h : O.IsCovariantWith adE adE' Oz) (h' : O.IsCovariantWith adE adE' Pz) : Oz = Pz := by
  funext z n
  apply cC_injective
  have e1 := congrFun ((cov_toC h).kz_eq z) n
  have e2 := congrFun ((cov_toC h').kz_eq z) n
  exact e1.trans e2.symm

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex MeasureTheory
variable {ι ι' : Type}
variable [Fintype ι] [Fintype ι'] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}

theorem diag_eq {O : TKernel ι ι'} {Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ}
    (h : O.IsCovariantWith adE adE' Oz) (n : Fin 3) (y : Pt ℤ) : O n y y = Oz 0 n := by
  apply cC_injective
  have e := congrFun (covCoeff_eq adE Oz y 0) n
  have hw : YMFlow.Lib.OneStep.wr y 0 = 0 := by simp [YMFlow.Lib.OneStep.wr]
  rw [hw, Complex.ofReal_zero, texp_zero] at e
  have := h.2.2 y 0 n
  rw [add_zero] at this
  rw [this]
  exact e

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc.IsCovC

open YMFlow Complex
variable {ι ι' ι'' : Type}
variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem k0 {A : Matrix ι ι ℂ} {K : TKernelC ι ι} {Kz : Pt ℤ → Fin 3 → Matrix ι ι ℂ}
    (h : IsCovC A A K Kz) (y z : Pt ℤ) : K 0 y (y + z) = Kz z 0 := by
  have := congrFun (h.2.2 y z) 0
  rw [this, texp_0]

end YMFlow.Lib.Misc.IsCovC

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology
variable {ι ι' ι'' : Type}
variable [Fintype ι] [Fintype ι'] {A : Matrix ι ι ℂ} {A' : Matrix ι' ι' ℂ}

theorem isCovC_one [DecidableEq ι] (A : Matrix ι ι ℂ) : IsCovC A A TKernelC.one (oneZ (ι := ι)) := by
  refine ⟨fun w n => ?_, ⟨1, 1, one_pos, zero_le_one, fun w n i j => ?_⟩, fun y w => ?_⟩
  · simp only [oneZ]; split_ifs <;> simp
  · simp only [oneZ]
    split_ifs with h
    · rw [h.1]; simp only [YMFlow.Lib.LatticeSym.pdist_self', CharP.cast_eq_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
      rw [Matrix.one_apply]; split_ifs <;> simp
    · simp only [Matrix.zero_apply, norm_zero]; positivity
  · by_cases hw : w = 0
    · subst hw
      have e : YMFlow.Lib.OneStep.wr y 0 = 0 := by simp [YMFlow.Lib.OneStep.wr]
      refine fin3_ext ?_ ?_ ?_ <;> simp [texp, e, oneZ, TKernelC.one]
    · have hy : ¬ y = y + w := fun h => hw (by
        have := congrArg (fun v => v - y) h; simpa using this.symm)
      refine fin3_ext ?_ ?_ ?_ <;> simp [texp, oneZ, TKernelC.one, hw, hy]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc.IsCovC

open YMFlow Complex Set MeasureTheory Filter Topology
variable {ι ι' ι'' : Type}
variable [Fintype ι] [Fintype ι'] {A : Matrix ι ι ℂ} {A' : Matrix ι' ι' ℂ}

theorem smul {K : TKernelC ι ι'} {Kz : Pt ℤ → Fin 3 → Matrix ι ι' ℂ} (a : ℂ)
    (hK : IsCovC A A' K Kz) : IsCovC A A' (a • K) (a • Kz) := by
  obtain ⟨i1, ⟨c1, C1, hc1, hC1, b1⟩, f1⟩ := hK
  refine ⟨fun z n => ?_, ⟨c1, ‖a‖ * C1, hc1, by positivity, fun z n i j => ?_⟩, fun y z => ?_⟩
  · simp only [Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, i1 z n]
  · simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (b1 z n i j) (norm_nonneg _)
  · rw [Pi.smul_apply, texp_smul, ← f1 y z]; rfl

end YMFlow.Lib.Misc.IsCovC

namespace YMFlow.Lib.Misc.IsCovC

open YMFlow Complex Set MeasureTheory Filter Topology
variable {ι ι' ι'' : Type}
variable [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

omit [DecidableEq ι] in
theorem row0 {Q : TKernelC ι ι} {Qz : Pt ℤ → Fin 3 → Matrix ι ι ℂ} (hQ : IsCovC A A Q Qz) :
    (fun w => Q 0 0 w) = fun w => Qz w 0 := by
  funext w; have := hQ.k0 0 w; rwa [zero_add] at this

end YMFlow.Lib.Misc.IsCovC

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology
variable {ι ι' ι'' : Type}
variable [Fintype ι] [Fintype ι'] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}

theorem cov_smul (r : ℝ) {X : TKernel ι ι'} {Xz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ}
    (hX : X.IsCovariantWith adE adE' Xz) : (r • X).IsCovariantWith adE adE' (fun z n => r • Xz z n) := by
  have h := cov_re ((cov_toC hX).smul (r : ℂ))
  rw [← toC_smul, re_toC] at h
  simpa only [Pi.smul_apply, cre_smul_cC] using h

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology
variable {ι ι' ι'' : Type}

theorem cov_one [Fintype ι] [DecidableEq ι] (adE : Matrix ι ι ℝ) :
    (TKernel.one : TKernel ι ι).IsCovariantWith adE adE oneZr := by
  have h := cov_re (isCovC_one (cC adE) (ι := ι))
  rw [← one_toC, re_toC] at h
  convert h using 1
  funext z n
  rw [← cC_oneZr]; ext i j; simp

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
open scoped ComplexOrder
variable {ι ι' ι'' : Type} [Fintype ι] [Fintype ι'] [Fintype ι'']
  {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ} {adE'' : Matrix ι'' ι'' ℝ}

omit [Fintype ι''] in
theorem isCov_smul (r : ℝ) {X : TKernel ι ι'} (hX : M2.IsCov adE adE' X) : M2.IsCov adE adE' (r • X) :=
  ⟨_, cov_smul r hX.choose_spec⟩

omit [Fintype ι'] [Fintype ι''] in
theorem isCov_one [DecidableEq ι] : M2.IsCov adE adE (TKernel.one : TKernel ι ι) := ⟨_, cov_one adE⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {adE : Matrix ι ι ℝ}

omit [DecidableEq ι] in
theorem pos_smul {O : TKernel ι ι} (hO : M2.IsPosCov adE O) {θ : ℝ} (hθ : 0 < θ) :
    (θ • O).adj = θ • O ∧ ∀ Oz, (θ • O).IsCovariantWith adE adE Oz → ∀ k, (tSymbol Oz 0 k).PosDef := by
  obtain ⟨Oz, hOc, hOa, hOp⟩ := hO
  refine ⟨by rw [adj_smul, hOa], fun Pz hP k => ?_⟩
  rw [coef_unique hP (cov_smul θ hOc), tSymbol_smul]
  exact (hOp k).smul (Complex.zero_lt_real.2 hθ)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric Matrix
open scoped ComplexOrder
variable {ι κ : Type}
variable [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ] {adE : Matrix ι ι ℝ} {adF : Matrix κ κ ℝ}

omit [DecidableEq ι] [DecidableEq κ] in
theorem pos_blk {X : TKernel ι ι} {Y : TKernel κ κ} (hX : M2.IsCov adE adE X) (hY : M2.IsCov adF adF Y)
    (hXp : ∀ Oz, X.IsCovariantWith adE adE Oz → ∀ k, (tSymbol Oz 0 k).PosDef)
    (hYp : ∀ Oz, Y.IsCovariantWith adF adF Oz → ∀ k, (tSymbol Oz 0 k).PosDef) :
    ∀ Oz, (M2.tkSum X Y).IsCovariantWith (M2.adSum adE adF) (M2.adSum adE adF) Oz →
      ∀ k, (tSymbol Oz 0 k).PosDef := by
  intro Oz h k
  rw [coef_unique h (cov_blk hX.choose_spec hY.choose_spec), tSymbol_blk]
  exact posDef_blk (hXp _ hX.choose_spec k) (hYp _ hY.choose_spec k)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The zero family. -/
def zeroLT (hc : 0 < c) : LocalTerms N c (fun _ => 0) where
  c_pos := hc
  a := 0
  dep _ _ _ _ := rfl
  smooth _ _ := contDiffAt_const
  gauge _ _ _ := rfl
  summable j := by
    have e : ∀ X : Finset (Link ℤ), ENNReal.ofReal (Real.exp (c * dOrigin X)) *
        cNorm ((0 : YMFlow.Lib.OneStep.Fam N) X) X j = 0 := fun X => by
      rw [show (0 : YMFlow.Lib.OneStep.Fam N) X = fun _ => 0 from rfl, YMFlow.Lib.OneStep.cNorm_zero, mul_zero]
    simp only [e, tsum_zero, ENNReal.ofReal_zero, le_refl]

/-- A multiple of a family of local terms. -/
def smulLT (W : LocalTerms N c Cj) (r : ℝ) :
    LocalTerms N c (fun j => ‖r‖ * Cj j) where
  c_pos := W.c_pos
  a := r • W.a
  dep X U U' h := by
    show r * W.a X U = r * W.a X U'
    rw [W.dep X U U' h]
  smooth X U := (W.smooth X U).const_smul r
  gauge X g U := by
    show r * W.a X _ = r * W.a X U
    rw [W.gauge X g U]
  summable j := by
    calc ∑' X, ENNReal.ofReal (Real.exp (c * dOrigin X)) * cNorm ((r • W.a) X) X j
        ≤ ∑' X, (‖r‖₊ : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (c * dOrigin X)) * cNorm (W.a X) X j) := by
          refine ENNReal.tsum_le_tsum fun X => ?_
          rw [mul_left_comm]
          gcongr
          exact YMFlow.Lib.OneStep.cNorm_smul_le (W.smooth X) r j
      _ = (‖r‖₊ : ℝ≥0∞) * ∑' X, ENNReal.ofReal (Real.exp (c * dOrigin X)) * cNorm (W.a X) X j :=
          ENNReal.tsum_mul_left
      _ ≤ (‖r‖₊ : ℝ≥0∞) * ENNReal.ofReal (Cj j) := by gcongr; exact W.summable j
      _ = ENNReal.ofReal (‖r‖ * Cj j) := by
          rw [ENNReal.ofReal_mul (norm_nonneg r)]
          congr 1
          exact (ENNReal.ofReal_coe_nnreal).symm.trans (by rfl)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ}

theorem inClass_mono {η η' ν ν' : ℝ} {K : Kern} (h : InClass η ν K) (hη : η' ≤ η) (hη' : 0 < η')
    (hν : ν' ≤ ν) : InClass η' ν' K := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hi : η⁻¹ ≤ η'⁻¹ := inv_anti₀ hη' hη
  refine ⟨h1, h2, ((YMFlow.Lib.OneStep.wnorm_mono (K := K) hν)).trans (h3.trans (ENNReal.ofReal_le_ofReal hi)), fun A => ?_⟩
  obtain ⟨a, b⟩ := h4 A
  have hc := YMFlow.Lib.Resolvent.curlSq_nonneg A
  constructor <;> nlinarith

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

theorem norm_entry_le (M : YMFlow.Lib.SUChart.Mat N) (i j : Fin N) : ‖M i j‖ ≤ ‖M‖ := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  have h1 : ‖M i j‖ ^ 2 ≤ ∑ j', ‖M i j'‖ ^ 2 :=
    Finset.single_le_sum (f := fun j' => ‖M i j'‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ j', ‖M i j'‖ ^ 2 ≤ ∑ i', ∑ j', ‖M i' j'‖ ^ 2 :=
    Finset.single_le_sum (f := fun i' => ∑ j', ‖M i' j'‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have := Real.abs_le_sqrt (h1.trans h2)
  rwa [abs_of_nonneg (norm_nonneg _)] at this

/-- A real linear functional of the matrices is bounded by its values on the matrix units. -/
theorem abs_lin_le (f : YMFlow.Lib.SUChart.Mat N →ₗ[ℝ] ℝ) (M : YMFlow.Lib.SUChart.Mat N) :
    |f M| ≤ (∑ i, ∑ j, (|f (Matrix.single i j 1)| + |f (Matrix.single i j Complex.I)|)) * ‖M‖ := by
  have hs : ∀ i j, Matrix.single i j (M i j) =
      (M i j).re • Matrix.single i j (1 : ℂ) + (M i j).im • Matrix.single i j Complex.I := by
    intro i j
    rw [Matrix.smul_single, Matrix.smul_single, ← Matrix.single_add]
    congr 1
    simp [Complex.real_smul, Complex.re_add_im]
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum, hs, map_add, map_smul, smul_eq_mul]
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hre : |(M i j).re| ≤ ‖M‖ := (Complex.abs_re_le_norm _).trans (norm_entry_le M i j)
  have him : |(M i j).im| ≤ ‖M‖ := (Complex.abs_im_le_norm _).trans (norm_entry_le M i j)
  calc |(M i j).re * f (Matrix.single i j 1) + (M i j).im * f (Matrix.single i j Complex.I)|
      ≤ |(M i j).re| * |f (Matrix.single i j 1)| + |(M i j).im| * |f (Matrix.single i j Complex.I)| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    _ ≤ ‖M‖ * |f (Matrix.single i j 1)| + ‖M‖ * |f (Matrix.single i j Complex.I)| :=
        add_le_add (mul_le_mul_of_nonneg_right hre (abs_nonneg _))
          (mul_le_mul_of_nonneg_right him (abs_nonneg _))
    _ = (|f (Matrix.single i j 1)| + |f (Matrix.single i j Complex.I)|) * ‖M‖ := by ring

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {ν : Measure (ι → SU N)} [IsFiniteMeasure ν]

omit [DecidableEq ι] in
theorem exists_proj {f : (ι → SU N) → ℝ} (hf : MemLp f 2 ν) (m : ℕ) :
    ∃ p ∈ YMFlow.Lib.Haar.Vm ι N m,
      ContinuousMap.toLp (E := ℝ) 2 ν ℝ p = (YMFlow.Lib.Haar.Wm ν m).starProjection (hf.toLp f) := by
  have h : (YMFlow.Lib.Haar.Wm ν m).starProjection (hf.toLp f) ∈ YMFlow.Lib.Haar.Wm ν m := by
    rw [Submodule.starProjection_apply]; exact Submodule.coe_mem _
  obtain ⟨p, hp, e⟩ := Submodule.mem_map.1 h
  exact ⟨p, hp, e⟩

/-- A continuous representative in `V_m` of the projection of `f` onto `W_m`. -/
def proj {f : (ι → SU N) → ℝ} (hf : MemLp f 2 ν) (m : ℕ) : C(ι → SU N, ℝ) :=
  (exists_proj hf m).choose

omit [DecidableEq ι] in
theorem proj_mem {f : (ι → SU N) → ℝ} (hf : MemLp f 2 ν) (m : ℕ) : proj hf m ∈ YMFlow.Lib.Haar.Vm ι N m :=
  (exists_proj hf m).choose_spec.1

omit [DecidableEq ι] in
theorem proj_toLp {f : (ι → SU N) → ℝ} (hf : MemLp f 2 ν) (m : ℕ) :
    ContinuousMap.toLp (E := ℝ) 2 ν ℝ (proj hf m) = (YMFlow.Lib.Haar.Wm ν m).starProjection (hf.toLp f) :=
  (exists_proj hf m).choose_spec.2

omit [DecidableEq ι] in
theorem integral_proj {f : (ι → SU N) → ℝ} (hf : MemLp f 2 ν) {m : ℕ} {ψ : C(ι → SU N, ℝ)}
    (hψ : ψ ∈ YMFlow.Lib.Haar.Vm ι N m) : ∫ U, f U * ψ U ∂ν = ∫ U, proj hf m U * ψ U ∂ν := by
  have hw : ContinuousMap.toLp (E := ℝ) 2 ν ℝ ψ ∈ YMFlow.Lib.Haar.Wm ν m := ⟨ψ, hψ, rfl⟩
  have h0 := Submodule.starProjection_inner_eq_zero (K := YMFlow.Lib.Haar.Wm ν m) (hf.toLp f) _ hw
  rw [inner_sub_left, sub_eq_zero, ← proj_toLp hf m, inner_toLp_cont, inner_cont_cont] at h0
  exact h0

omit [DecidableEq ι] in
theorem tendsto_proj {f : (ι → SU N) → ℝ} (hf : MemLp f 2 ν) :
    Tendsto (fun m => ∫ U, (f U - proj hf m U) ^ 2 ∂ν) atTop (𝓝 0) := by
  simp_rw [integral_sub_sq hf, proj_toLp]
  have h := Submodule.starProjection_tendsto_self (YMFlow.Lib.Haar.Wm ν) (YMFlow.Lib.Haar.Wm_mono ν) (hf.toLp f) (YMFlow.Lib.Haar.dense_Wm ν)
  have h3 := (tendsto_iff_norm_sub_tendsto_zero.1 h).pow 2
  rw [zero_pow two_ne_zero] at h3
  refine h3.congr fun m => ?_
  rw [norm_sub_rev]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {N : ℕ}

theorem magA_commute (X : Lie N) (s a s' a' : ℝ) (e e' : Link ℤ) :
    Commute (magA X s a e) (magA X s' a' e') := by
  unfold magA
  split_ifs
  · exact YMFlow.Lib.SUChart.expSU_commute X _ _
  · exact Commute.one_right _
  · exact Commute.one_left _
  · exact Commute.one_left _

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

/-- The coordinate `⟪u_α, skewPart M⟫` as a linear functional of the matrix. -/
def Lco (α : LieIdx N) : YMFlow.Lib.SUChart.Mat N →ₗ[ℝ] ℝ where
  toFun M := inner ℝ (lieBasis N α) (skewPart M)
  map_add' M M' := by simp only [YMFlow.Lib.SUChart.skewPart_add, inner_add_right]
  map_smul' r M := by simp only [YMFlow.Lib.SUChart.skewPart_smul, inner_smul_right, smul_eq_mul, RingHom.id_apply]

theorem Lco_apply (α : LieIdx N) (M : YMFlow.Lib.SUChart.Mat N) : Lco α M = inner ℝ (lieBasis N α) (skewPart M) := rfl

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The structure constants of the bracket term. -/
def kk (a b : HS.VecIdx ι N) (A : LieIdx N) : ℝ := ⟪YMFlow.Lib.Haar.bs N A, YMFlow.Lib.SUChart.br_HSForm (YMFlow.Lib.Haar.bs N a.2) (YMFlow.Lib.Haar.bs N b.2)⟫

omit [Fintype ι] in
theorem ite_lbp_sum (x : ι → Lie N) (a b : HS.VecIdx ι N) :
    (if a.1 = b.1 then lieBracketPair (x a.1) (lieBasis N a.2) (lieBasis N b.2) else 0) =
      if a.1 = b.1 then ∑ A, kk a b A * YMFlow.Lib.Haar.cmp x (a.1, A) else 0 := by
  split_ifs
  · rw [YMFlow.Lib.Haar.lieBracketPair_eq]
    conv_lhs => rw [← YMFlow.Lib.Haar.recon_link x a.1]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [real_inner_smul_left, mul_comm]
    rfl
  · rfl

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory Set Metric
open scoped Matrix.Norms.Frobenius
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The integrand in the free coordinates is measurable when it is continuous in the exponential
coordinates (first half of LaplaceAsymp's `integral_regionV_chart`). -/
theorem aesm_free (K : Construction N ε) (Lc : ℕ+) (H : HaarChart N) {ε' : ℝ} (hε : 0 ≤ ε')
    (hr : 2 * ε' < H.r) (hlog : ∀ V : SU N, absSU V ≤ ε' → ∃ X : Lie N, ‖X‖ ≤ 2 * ε' ∧ expSU X = V)
    (F : Field (Torus (K.fineSide Lc)) (SU N) → ℝ)
    (hcont : ContinuousOn (fun A : Field (Torus (K.fineSide Lc)) (Lie N) => F (expField A))
      {A | ∀ e, ‖A e‖ ≤ 2 * ε'}) :
    AEStronglyMeasurable ({x : FreeT K.b (K.fineSide Lc) → SU N | ∀ f, absSU (x f) ≤ ε'}.indicator
      fun x => F (YMFlow.Lib.Resolvent.treeExt K.b (K.fineSide Lc) x)) (Measure.pi fun _ => haarSU N) := by
  set Fr := FreeT K.b (K.fineSide Lc)
  set R' : Set (Fr → SU N) := {x | ∀ f, absSU (x f) ≤ ε'} with hR'
  have hR'c : IsClosed R' := by
    have : R' = ⋂ f, (fun x : Fr → SU N => absSU (x f)) ⁻¹' Iic ε' := by ext x; simp [hR']
    rw [this]
    exact isClosed_iInter fun f => isClosed_Iic.preimage (continuous_absSU.comp (continuous_apply f))
  obtain ⟨Lg, hLc, hLg⟩ := YMFlow.Lib.Laplace.continuousOn_logT H (b := K.b) (L := K.fineSide Lc) hε hr hlog
  have hFc : ContinuousOn (fun x => F (YMFlow.Lib.Resolvent.treeExt K.b (K.fineSide Lc) x)) R' := by
    have h1 : ContinuousOn ((fun A => F (expField A)) ∘ Lg) R' :=
      hcont.comp hLc fun x hx => (hLg x hx).1
    refine h1.congr fun x hx => ?_
    simp only [Function.comp_apply, (hLg x hx).2]
  exact (aestronglyMeasurable_indicator_iff hR'c.measurableSet).2
    (hFc.aestronglyMeasurable hR'c.measurableSet)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ} {ε : ℝ}

theorem expMul_zero_smul (A : Field ℤ (Lie N)) (U : Field ℤ (SU N)) : expMul ((0 : ℝ) • A) U = U := by
  funext l; simp [expMul, YMFlow.Lib.SUChart.expSU_zero']

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {N : ℕ} {ε : ℝ}

theorem finDiff_exp (B : Link ℤ →₀ Lie N) (s : ℝ) :
    FinDiff 1 (expField (s • (B : Link ℤ → Lie N))) := by
  refine (B.support.finite_toSet).subset fun e he => ?_
  by_contra hB
  rw [Finset.mem_coe, Finsupp.notMem_support_iff] at hB
  apply he
  simp [expField, hB, YMFlow.Lib.SUChart.expSU_zero']

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {N : ℕ}

theorem hol_magA (X : Lie N) (s a : ℝ) (p : Plaq ℤ) :
    YMFlow.hol (magA X s a) p = 1 ∨ YMFlow.hol (magA X s a) p = expSU (s • X) := by
  obtain ⟨x, ⟨⟨i, j⟩, hij⟩⟩ := p
  simp only at hij
  simp only [YMFlow.hol, magA]
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp [YMFlow.unit, YMFlow.Lib.SUChart.expSU_inv, YMFlow.Lib.SUChart.expSU_mul_smul, YMFlow.Lib.SUChart.expSU_zero']
  right; congr 2; ring

theorem hol_magA_le (hN : 0 < N) (X : Lie N) (s a δ : ℝ) (hδ : 0 ≤ δ)
    (hs : absSU (expSU (s • X)) ≤ δ) (p : Plaq ℤ) : absSU (YMFlow.hol (magA X s a) p) ≤ δ := by
  rcases hol_magA X s a p with h | h <;> rw [h]
  · rw [YMFlow.Lib.SUChart.absSU_one' hN]; exact hδ
  · exact hs

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

theorem Lco_mat (α : LieIdx N) (X : Lie N) : Lco α X.mat = inner ℝ (lieBasis N α) X := by
  rw [Lco_apply, YMFlow.Lib.SUChart.skewPart_mat]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem icoef_one (z : Pt ℤ) :
    icoef (fun _ => (1 : Matrix ι ι ℂ)) z = if z = 0 then 1 else 0 := by
  ext i j
  simp only [icoef, inv_one]
  rw [MeasureTheory.integral_const_mul, YMFlow.Lib.SUChart.integral_star_wave]
  by_cases hz : z = 0
  · simp only [hz, if_true]
    have : (((2 * Real.pi) ^ 4 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero 4 (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    rw [Complex.ofReal_inv]; field_simp
  · simp [hz]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' : Type}

theorem sum_abs_le (z : Pt ℤ) : ∑ j, |(z j : ℝ)| ≤ 4 * (pdist z 0 : ℝ) := by
  calc ∑ j, |(z j : ℝ)| ≤ ∑ _j : Dir, (pdist z 0 : ℝ) := Finset.sum_le_sum fun j _ => YMFlow.Lib.LatticeSym.abs_le_pdist z j
    _ = 4 * (pdist z 0 : ℝ) := by simp

theorem norm_nz_le (z : Pt ℤ) : ‖nz z‖ ≤ 4 * (pdist z 0 : ℝ) := by
  have h1 : ‖nz z‖ ≤ ∑ j, |(z j : ℝ)| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [nz_apply, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    exact norm_le_pi_norm v j
  exact h1.trans (sum_abs_le z)

theorem re_nz_le (z : Pt ℤ) (k : Dir → ℂ) {s : ℝ} (hs : 0 ≤ s) (hk : ∀ j, |(k j).im| ≤ s) :
    (nz z k).re ≤ 4 * s * (pdist z 0 : ℝ) := by
  rw [nz_apply, Complex.re_sum]
  calc ∑ j, (((z j : ℝ) : ℂ) * I * k j).re ≤ ∑ j, |(z j : ℝ)| * s := by
        refine Finset.sum_le_sum fun j _ => ?_
        have e : (((z j : ℝ) : ℂ) * I * k j).re = -((z j : ℝ) * (k j).im) := by
          simp [Complex.mul_re, Complex.mul_im]
        rw [e]
        refine (neg_le_abs _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hk j) (abs_nonneg _)
    _ = s * ∑ j, |(z j : ℝ)| := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    _ ≤ s * (4 * (pdist z 0 : ℝ)) := mul_le_mul_of_nonneg_left (sum_abs_le z) hs
    _ = _ := by ring

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory
variable {ι : Type}

theorem norm_term_strip {c C : ℝ} (hc : 0 < c) {x : ℂ} {w : Pt ℤ}
    (hx : ‖x‖ ≤ C * Real.exp (-(c * pdist w 0))) {k : Dir → ℂ} (hk : k ∈ stripS (c / 8)) :
    ‖x * Complex.exp (nz w k)‖ ≤ C * Real.exp (-(c / 2 * pdist w 0)) := by
  rw [norm_mul, Complex.norm_exp]
  have e1 := re_nz_le w k (s := c / 8) (by positivity) fun j => (hk j).le
  have hC : 0 ≤ C := by
    have h0 := (norm_nonneg x).trans hx
    by_contra h
    have : C * Real.exp (-(c * pdist w 0)) < 0 := mul_neg_of_neg_of_pos (not_le.1 h) (Real.exp_pos _)
    linarith
  calc ‖x‖ * Real.exp (nz w k).re ≤ (C * Real.exp (-(c * pdist w 0))) *
        Real.exp (4 * (c / 8) * pdist w 0) := by gcongr
    _ = C * Real.exp (-(c * pdist w 0) + 4 * (c / 8) * pdist w 0) := by rw [Real.exp_add]; ring
    _ ≤ C * Real.exp (-(c / 2 * pdist w 0)) := by
        gcongr
        have : (0 : ℝ) ≤ pdist w 0 := by positivity
        nlinarith

/-- Joint continuity of `(p, w) ↦ hol (a p) w` on the strip. -/
theorem hol_contOn {P : Type} [TopologicalSpace P] {a : P → Pt ℤ → Matrix ι ι ℂ} {c C : ℝ}
    (hc : 0 < c) (hb : ∀ p w i j, ‖a p w i j‖ ≤ C * Real.exp (-(c * pdist w 0)))
    (hca : ∀ w i j, Continuous fun p => a p w i j) (i j : ι) :
    ContinuousOn (fun q : P × (Dir → ℂ) => hol (a q.1) q.2 i j) (univ ×ˢ stripS (c / 8)) := by
  simp only [hol]
  refine continuousOn_tsum (u := fun w => C * Real.exp (-(c / 2 * pdist w 0))) (fun w => ?_)
    ((YMFlow.Lib.Series.summable_exp_pt (a := c / 2) (by positivity)).mul_left C) fun w q hq => ?_
  · exact (((hca w i j).comp continuous_fst).mul
      (Complex.continuous_exp.comp ((nz w).continuous.comp continuous_snd))).continuousOn
  · exact norm_term_strip hc (hb q.1 w i j) hq.2

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {ι ι' ι'' κ : Type}
variable [Fintype ι] [Fintype ι'] [Fintype ι'']

theorem isCovC_adj {A : Matrix ι ι ℂ} {A' : Matrix ι' ι' ℂ} (hA : A.transpose = -A)
    (hA' : A'.transpose = -A') {K : TKernelC ι ι'} {Kz : Pt ℤ → Fin 3 → Matrix ι ι' ℂ}
    (h : IsCovC A A' K Kz) : IsCovC A' A (adjC K) (fun z n => (Kz (-z) n).transpose) := by
  obtain ⟨h1, ⟨c, C, hc, hC, hb⟩, h3⟩ := h
  refine ⟨fun z n => ?_, ⟨c, C, hc, hC, fun z n i j => ?_⟩, fun y z => ?_⟩
  · have := congrArg Matrix.transpose (h1 (-z) n)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hA, hA', Matrix.mul_neg, Matrix.neg_mul] at this
    exact (neg_injective this).symm
  · simpa [YMFlow.Lib.Series.pdist_neg] using hb (-z) n j i
  · have e := h3 (y + z) (-z)
    rw [show y + z + -z = y by abel] at e
    have e2 : (fun n => adjC K n y (y + z)) = fun n => (K n (y + z) y).transpose := rfl
    rw [e2, show (fun n => (K n (y + z) y).transpose) = fun n => ((fun m => K m (y + z) y) n).transpose
      from rfl, e, texp_transpose _ hA hA' _ (h1 (-z))]
    congr 2
    simp only [YMFlow.Lib.OneStep.wr, Pi.add_apply, Pi.neg_apply, Int.cast_add, Int.cast_neg]
    push_cast; ring

/-- Adjoints of real covariant `t`-kernels (11:151). -/
theorem cov_adj_real {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ} (hA : adE.transpose = -adE)
    (hA' : adE'.transpose = -adE') {O : TKernel ι ι'} {Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ}
    (h : O.IsCovariantWith adE adE' Oz) :
    O.adj.IsCovariantWith adE' adE (fun z n => (Oz (-z) n).transpose) := by
  have hcA : (cC adE).transpose = -cC adE := by
    rw [← Matrix.transpose_map, hA]; ext i j; simp
  have hcA' : (cC adE').transpose = -cC adE' := by
    rw [← Matrix.transpose_map, hA']; ext i j; simp
  have := cov_re (isCovC_adj hcA hcA' (cov_toC h))
  rw [← toC_adj, re_toC] at this
  convert this using 2
  funext z n
  ext i
  simp

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' : Type}
variable [Fintype ι] [Fintype ι'] [Fintype ι''] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}
  {adE'' : Matrix ι'' ι'' ℝ}

theorem adj_symbol {O : TKernel ι ι'} {Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ}
    {Pz : Pt ℤ → Fin 3 → Matrix ι' ι ℝ} (hA : adE.transpose = -adE) (hA' : adE'.transpose = -adE')
    (h : O.IsCovariantWith adE adE' Oz) (hP : O.adj.IsCovariantWith adE' adE Pz) (n : Fin 3)
    (k : Dir → ℝ) : tSymbol Pz n k = (tSymbol Oz n k).conjTranspose := by
  rw [← coef_unique (cov_adj_real hA hA' h) hP]
  ext i j
  simp only [tSymbol, Matrix.conjTranspose_apply, Matrix.transpose_apply, Complex.star_def,
    Complex.conj_tsum, map_mul, Complex.conj_ofReal]
  rw [← (Equiv.neg (Pt ℤ)).tsum_eq]
  refine tsum_congr fun z => ?_
  simp [YMFlow.Lib.SUChart.ewave_neg]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
variable {ι ι' ι'' : Type} [Fintype ι] [Fintype ι'] [Fintype ι'']
variable {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ} {adE'' : Matrix ι'' ι'' ℝ} {S : Set ℝ}
  {A A' : ℝ → TKernel ι ι'} {B B' : ℝ → TKernel ι' ι''}
  {Az Az' : ℝ → Pt ℤ → Fin 3 → Matrix ι ι' ℝ} {Bz Bz' : ℝ → Pt ℤ → Fin 3 → Matrix ι' ι'' ℝ}

omit [Fintype ι''] in
/-- **Adjoints of families.** -/
theorem family_adj (hA : adE.transpose = -adE) (hA' : adE'.transpose = -adE')
    (h : M2.IsCovDiffFamilyLoc adE adE' A A' S) :
    M2.IsCovDiffFamilyLoc adE' adE (fun θ => (A θ).adj) (fun θ => (A' θ).adj) S := by
  obtain ⟨Az, Az', hc, hb, hd⟩ := h
  refine ⟨fun θ z n => (Az θ (-z) n).transpose, fun θ z n => (Az' θ (-z) n).transpose,
    fun θ hθ => ⟨cov_adj_real hA hA' (hc θ hθ).1, cov_adj_real hA hA' (hc θ hθ).2⟩, fun θ0 hθ0 => ?_,
    fun θ hθ n y y' i j => hd θ hθ n y' y j i⟩
  obtain ⟨ρ, c, C, hρ, hc', hb'⟩ := hb θ0 hθ0
  exact ⟨ρ, c, C, hρ, hc', fun θ hθ h z n i j => by simpa [YMFlow.Lib.Series.pdist_neg] using hb' θ hθ h (-z) n j i⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
open scoped ComplexOrder
variable {ι ι' ι'' : Type} [Fintype ι] [Fintype ι'] [Fintype ι'']
  {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ} {adE'' : Matrix ι'' ι'' ℝ}

omit [Fintype ι''] in
theorem isCov_adj (hA : adE.transpose = -adE) (hA' : adE'.transpose = -adE') {X : TKernel ι ι'}
    (hX : M2.IsCov adE adE' X) : M2.IsCov adE' adE X.adj :=
  ⟨_, cov_adj_real hA hA' hX.choose_spec⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc.KB

open YMFlow
variable {ι ι' ι'' κ : Type}

/-- Two kernel bounds with a common rate. -/
theorem common {K : KernelC ι ι'} {L : KernelC ι'' κ} (hK : KB K) (hL : KB L) :
    ∃ m C1 C2 : ℝ, ∃ p1 p2 : ℕ, 0 < m ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧
      (∀ y y' i j, ‖K y y' i j‖ ≤ C1 * (1 + (pdist y 0 : ℝ)) ^ p1 * Real.exp (-(m * pdist y y'))) ∧
      (∀ y y' i j, ‖L y y' i j‖ ≤ C2 * (1 + (pdist y 0 : ℝ)) ^ p2 * Real.exp (-(m * pdist y y'))) := by
  obtain ⟨c1, C1, p1, hc1, hC1, h1⟩ := hK
  obtain ⟨c2, C2, p2, hc2, hC2, h2⟩ := hL
  refine ⟨min c1 c2, C1, C2, p1, p2, lt_min hc1 hc2, hC1, hC2, fun y y' i j => ?_, fun y y' i j => ?_⟩
  · exact (h1 y y' i j).trans (mul_le_mul_of_nonneg_left
      (exp_mono (min_le_left _ _) (YMFlow.Lib.Series.pdist_nonneg' _ _)) (by positivity))
  · exact (h2 y y' i j).trans (mul_le_mul_of_nonneg_left
      (exp_mono (min_le_right _ _) (YMFlow.Lib.Series.pdist_nonneg' _ _)) (by positivity))

end YMFlow.Lib.Misc.KB

namespace YMFlow.Lib.Misc

open YMFlow
variable {ι ι' ι'' κ : Type}

theorem norm_wr_le (y z : Pt ℤ) :
    1 + ‖(YMFlow.Lib.OneStep.wr y z : ℂ)‖ ≤ (1 + (pdist y 0 : ℝ)) * (1 + (pdist z 0 : ℝ)) ^ 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, YMFlow.Lib.OneStep.wr, abs_mul]
  have h0 := YMFlow.Lib.LatticeSym.abs_le_pdist y 0
  have h1 := YMFlow.Lib.LatticeSym.abs_le_pdist z 0
  have h2 := YMFlow.Lib.LatticeSym.abs_le_pdist z 1
  have hy : (0 : ℝ) ≤ pdist y 0 := YMFlow.Lib.Series.pdist_nonneg' _ _
  have hz : (0 : ℝ) ≤ pdist z 0 := YMFlow.Lib.Series.pdist_nonneg' _ _
  have : |(y 0 : ℝ) + (z 0 : ℝ) / 2| ≤ pdist y 0 + pdist z 0 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_div]; norm_num; linarith
  have h3 : |(y 0 : ℝ) + (z 0 : ℝ) / 2| * |(z 1 : ℝ)| ≤ (pdist y 0 + pdist z 0) * pdist z 0 :=
    mul_le_mul this h2 (abs_nonneg _) (by positivity)
  nlinarith [mul_nonneg hy hz, mul_nonneg (mul_nonneg hy hz) hz]

theorem norm_half_le (z : Pt ℤ) : 1 + ‖(-(hz2 z : ℂ))‖ ≤ (1 + (pdist z 0 : ℝ)) ^ 2 := by
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, hz2, abs_div, abs_mul]
  have h1 := YMFlow.Lib.LatticeSym.abs_le_pdist z 0
  have h2 := YMFlow.Lib.LatticeSym.abs_le_pdist z 1
  have hz : (0 : ℝ) ≤ pdist z 0 := YMFlow.Lib.Series.pdist_nonneg' _ _
  have : |(z 0 : ℝ)| * |(z 1 : ℝ)| ≤ pdist z 0 * pdist z 0 :=
    mul_le_mul h1 h2 (abs_nonneg _) hz
  norm_num
  nlinarith

theorem KB_add {K L : KernelC ι ι'} (hK : KB K) (hL : KB L) : KB (K + L) := by
  obtain ⟨m, C1, C2, p1, p2, hm, hC1, hC2, h1, h2⟩ := hK.common hL
  refine ⟨m, C1 + C2, p1 + p2, hm, by positivity, fun y y' i j => ?_⟩
  have hX : (1 : ℝ) ≤ 1 + pdist y 0 := by have := YMFlow.Lib.Series.pdist_nonneg' y 0; linarith
  have e1 : (1 + (pdist y 0 : ℝ)) ^ p1 ≤ (1 + pdist y 0) ^ (p1 + p2) := pow_le_pow_right₀ hX (by omega)
  have e2 : (1 + (pdist y 0 : ℝ)) ^ p2 ≤ (1 + pdist y 0) ^ (p1 + p2) := pow_le_pow_right₀ hX (by omega)
  simp only [Pi.add_apply, Matrix.add_apply]
  calc ‖K y y' i j + L y y' i j‖ ≤ ‖K y y' i j‖ + ‖L y y' i j‖ := norm_add_le _ _
    _ ≤ C1 * (1 + (pdist y 0 : ℝ)) ^ p1 * Real.exp (-(m * pdist y y')) +
        C2 * (1 + (pdist y 0 : ℝ)) ^ p2 * Real.exp (-(m * pdist y y')) := add_le_add (h1 _ _ _ _) (h2 _ _ _ _)
    _ ≤ C1 * (1 + (pdist y 0 : ℝ)) ^ (p1 + p2) * Real.exp (-(m * pdist y y')) +
        C2 * (1 + (pdist y 0 : ℝ)) ^ (p1 + p2) * Real.exp (-(m * pdist y y')) := by gcongr
    _ = _ := by ring

theorem KB_sub {K L : KernelC ι ι'} (hK : KB K) (hL : KB L) : KB (K - L) := by
  rw [sub_eq_add_neg]; exact KB_add hK (KB_neg hL)

theorem isKernelC_of_KB {K : KernelC ι ι'} (h : KB K) : M2.IsKernelC K := by
  obtain ⟨c, C, p, hc, hC, hb⟩ := h
  refine ⟨c, C + p + 1, hc, fun y y' i j => ?_⟩
  have hB : (1 : ℝ) ≤ 1 + pdist y 0 + pdist y' 0 := by
    have := YMFlow.Lib.Series.pdist_nonneg' y 0; have := YMFlow.Lib.Series.pdist_nonneg' y' 0; linarith
  have e1 : (1 + (pdist y 0 : ℝ)) ^ p ≤ (1 + (pdist y 0 : ℝ) + pdist y' 0) ^ (C + p + 1) := by
    calc (1 + (pdist y 0 : ℝ)) ^ p ≤ (1 + (pdist y 0 : ℝ) + pdist y' 0) ^ p := by
          refine pow_le_pow_left₀ (by positivity) ?_ p
          have := YMFlow.Lib.Series.pdist_nonneg' y' 0; linarith
      _ = (1 + (pdist y 0 : ℝ) + pdist y' 0) ^ (p : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hB (by linarith)
  calc ‖K y y' i j‖ ≤ C * (1 + (pdist y 0 : ℝ)) ^ p * Real.exp (-(c * pdist y y')) := hb y y' i j
    _ ≤ (C + p + 1) * (1 + (pdist y 0 : ℝ) + pdist y' 0) ^ (C + p + 1) * Real.exp (-(c * pdist y y')) := by
        have hCC : C ≤ C + p + 1 := by linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
        exact mul_le_mul (mul_le_mul hCC e1 (by positivity) (by positivity)) le_rfl (by positivity)
          (by positivity)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' κ : Type}
variable [Fintype ι']

omit [Fintype ι'] in
theorem KBt_sub {K K' : TKernelC ι ι'} (hK : KBt K) (hK' : KBt K') : KBt (K - K') :=
  fun n => KB_sub (hK n) (hK' n)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc.KBt

open YMFlow Complex
variable {ι ι' ι'' : Type}

theorem uniform {K : TKernelC ι ι'} (hK : KBt K) : ∃ c C : ℝ, ∃ p : ℕ, 0 < c ∧ 0 ≤ C ∧
    ∀ n y y' i j, ‖K n y y' i j‖ ≤ C * (1 + (pdist y 0 : ℝ)) ^ p * Real.exp (-(c * pdist y y')) := by
  obtain ⟨c0, C0, p0, hc0, hC0, h0⟩ := hK 0
  obtain ⟨c1, C1, p1, hc1, hC1, h1⟩ := hK 1
  obtain ⟨c2, C2, p2, hc2, hC2, h2⟩ := hK 2
  refine ⟨min c0 (min c1 c2), C0 + C1 + C2, p0 + p1 + p2, lt_min hc0 (lt_min hc1 hc2), by positivity,
    fun n y y' i j => ?_⟩
  have hX : (1 : ℝ) ≤ 1 + pdist y 0 := by have := YMFlow.Lib.Series.pdist_nonneg' y 0; linarith
  have hd := YMFlow.Lib.Series.pdist_nonneg' y y'
  match n with
  | 0 =>
    refine (h0 y y' i j).trans ?_
    gcongr
    · linarith
    · omega
    · exact min_le_left _ _
  | 1 =>
    refine (h1 y y' i j).trans ?_
    gcongr
    · linarith
    · omega
    · exact (min_le_right _ _).trans (min_le_left _ _)
  | 2 =>
    refine (h2 y y' i j).trans ?_
    gcongr
    · linarith
    · omega
    · exact (min_le_right _ _).trans (min_le_right _ _)

end YMFlow.Lib.Misc.KBt

namespace YMFlow.Lib.Misc

open YMFlow Filter Topology
variable {ι ι' ι'' : Type}

theorem one_add_pdist_ge (y : Pt ℤ) : (1 : ℝ) ≤ 1 + (pdist y 0 : ℝ) := by
  have := YMFlow.Lib.Series.pdist_nonneg' y 0; linarith

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc.KBq

open YMFlow Filter Topology
variable {ι ι' ι'' : Type}

theorem mono {c c' C C' : ℝ} {p p' : ℕ} {K : KernelC ι ι'} (h : KBq c C p K) (hC0 : 0 ≤ C)
    (hc : c' ≤ c) (hC : C ≤ C') (hp : p ≤ p') : KBq c' C' p' K := by
  intro y y' i j
  have h1 : (1 + (pdist y 0 : ℝ)) ^ p ≤ (1 + (pdist y 0 : ℝ)) ^ p' :=
    pow_le_pow_right₀ (one_add_pdist_ge y) hp
  have h2 := exp_mono hc (YMFlow.Lib.Series.pdist_nonneg' y y')
  refine (h y y' i j).trans ?_
  have : (0 : ℝ) ≤ (1 + (pdist y 0 : ℝ)) ^ p := by positivity
  have : 0 ≤ C' := hC0.trans hC
  calc C * (1 + (pdist y 0 : ℝ)) ^ p * Real.exp (-(c * pdist y y'))
      ≤ C' * (1 + (pdist y 0 : ℝ)) ^ p' * Real.exp (-(c' * pdist y y')) := by gcongr

end YMFlow.Lib.Misc.KBq

namespace YMFlow.Lib.Misc.KBqt

open YMFlow Filter Topology
variable {ι ι' ι'' : Type}

theorem mono {c c' C C' : ℝ} {p p' : ℕ} {K : TKernelC ι ι'} (h : KBqt c C p K) (hC0 : 0 ≤ C)
    (hc : c' ≤ c) (hC : C ≤ C') (hp : p ≤ p') : KBqt c' C' p' K := fun n => (h n).mono hC0 hc hC hp

end YMFlow.Lib.Misc.KBqt

namespace YMFlow.Lib.Misc.KBt

open YMFlow Filter Topology
variable {ι ι' ι'' : Type}

theorem kbqt {K : TKernelC ι ι'} (h : KBt K) : ∃ c C : ℝ, ∃ p : ℕ, 0 < c ∧ 0 ≤ C ∧ KBqt c C p K := by
  obtain ⟨c0, C0, p0, hc0, hC0, h0⟩ := (h 0).kbq
  obtain ⟨c1, C1, p1, hc1, hC1, h1⟩ := (h 1).kbq
  obtain ⟨c2, C2, p2, hc2, hC2, h2⟩ := (h 2).kbq
  refine ⟨min c0 (min c1 c2), C0 + C1 + C2, p0 + p1 + p2, lt_min hc0 (lt_min hc1 hc2), by positivity,
    fun n => ?_⟩
  fin_cases n
  · exact h0.mono hC0 (min_le_left _ _) (by linarith) (by omega)
  · exact h1.mono hC1 ((min_le_right _ _).trans (min_le_left _ _)) (by linarith) (by omega)
  · exact h2.mono hC2 ((min_le_right _ _).trans (min_le_right _ _)) (by linarith) (by omega)

end YMFlow.Lib.Misc.KBt
