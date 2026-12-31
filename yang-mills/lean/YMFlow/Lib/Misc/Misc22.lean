module

public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import YMFlow.M1.Statements.Facts
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Misc.Misc12
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Misc.Misc16
public import YMFlow.Lib.Misc.Misc17
public import YMFlow.Lib.Misc.Misc18
public import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.Series.Series01

/-!
# YMFlow.Lib.Misc.Misc22

Library subject `Misc`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.Covariant.Resolv`
- `YMFlow.M2.Proofs.Covariant.Swap`
- `YMFlow.M2.Proofs.Covariant.TrE2`
- `YMFlow.M2.Proofs.Covariant.RAlg`
- `YMFlow.M2.Proofs.Covariant.Jfr`
- `YMFlow.M2.Proofs.Covariant.P4b`
- `YMFlow.M2.Proofs.Covariant.TrR`
- `YMFlow.M2.Proofs.Covariant.Mag`
- `YMFlow.M2.Proofs.Covariant.Real`
- `YMFlow.M2.Proofs.Covariant.TrE`
- `YMFlow.M2.Proofs.Covariant.PFam`
- `YMFlow.M2.Proofs.Covariant.PFam2`
- `YMFlow.M2.Proofs.Covariant.HolU`
- `YMFlow.M2.Proofs.Covariant.Unif`
- `YMFlow.M2.Proofs.Covariant.ResolvU`
- `YMFlow.M2.Proofs.Covariant.Kernel`
- `YMFlow.M2.Proofs.Covariant.Prod`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc.IsCovC

open YMFlow Complex Set MeasureTheory Filter Topology
variable {ι ι' ι'' : Type}
variable [Fintype ι] [Fintype ι'] {A : Matrix ι ι ℂ} {A' : Matrix ι' ι' ℂ}

theorem sub {K L : TKernelC ι ι'} {Kz Lz : Pt ℤ → Fin 3 → Matrix ι ι' ℂ}
    (hK : IsCovC A A' K Kz) (hL : IsCovC A A' L Lz) : IsCovC A A' (K - L) (Kz - Lz) := by
  obtain ⟨i1, ⟨c1, C1, hc1, hC1, b1⟩, f1⟩ := hK
  obtain ⟨i2, ⟨c2, C2, hc2, hC2, b2⟩, f2⟩ := hL
  refine ⟨fun z n => ?_, ⟨min c1 c2, C1 + C2, lt_min hc1 hc2, by positivity, fun z n i j => ?_⟩,
    fun y z => ?_⟩
  · simp only [Pi.sub_apply, Matrix.mul_sub, Matrix.sub_mul, i1 z n, i2 z n]
  · simp only [Pi.sub_apply, Matrix.sub_apply]
    refine (norm_sub_le _ _).trans ?_
    have e1 := (b1 z n i j).trans (mul_le_mul_of_nonneg_left
      (exp_mono (min_le_left c1 c2) (YMFlow.Lib.Series.pdist_nonneg' z 0)) hC1)
    have e2 := (b2 z n i j).trans (mul_le_mul_of_nonneg_left
      (exp_mono (min_le_right c1 c2) (YMFlow.Lib.Series.pdist_nonneg' z 0)) hC2)
    linarith
  · rw [Pi.sub_apply, texp_sub, ← f1 y z, ← f2 y z]; rfl

end YMFlow.Lib.Misc.IsCovC

namespace YMFlow.Lib.Misc.IsCovC

open YMFlow Complex Set MeasureTheory Filter Topology
variable {ι ι' ι'' : Type}
variable [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

theorem res {Q : TKernelC ι ι} {Qz : Pt ℤ → Fin 3 → Matrix ι ι ℂ} (hQ : IsCovC A A Q Qz) (z : ℂ) :
    IsCovC A A (z • TKernelC.one - Q) (z • oneZ - Qz) :=
  ((isCovC_one A).smul z).sub hQ

end YMFlow.Lib.Misc.IsCovC

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
variable {ι ι' ι'' : Type}

theorem norm_rowB {c C : ℝ} {p : ℕ} (hC : 0 ≤ C) (y y' : Pt ℤ) (i : ι) (j : ι') :
    ‖(rowB c C p : KernelC ι ι') y y' i j‖ = C * (1 + (pdist y 0 : ℝ)) ^ p * Real.exp (-(c * pdist y y')) := by
  have : 0 ≤ (1 + (pdist y 0 : ℝ)) := by have := YMFlow.Lib.Series.pdist_nonneg' y 0; linarith
  simp only [rowB, Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg (by positivity)

theorem KB_rowB {c C : ℝ} {p : ℕ} (hc : 0 < c) (hC : 0 ≤ C) : KB (rowB c C p : KernelC ι ι') :=
  ⟨c, C, p, hc, hC, fun y y' i j => (norm_rowB hC y y' i j).le⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc.KBqt

open YMFlow Complex Set MeasureTheory Filter Topology Metric
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {J : Set ℝ} {θ0 : ℝ}
  {Q : ℝ → TKernelC ι ι} {Qz : ℝ → Pt ℤ → Fin 3 → Matrix ι ι ℂ} {Q' : TKernelC ι ι} {V : Set ℂ}
  {c0 C0 : ℝ} {p0 : ℕ} {c : ℂ} {R : ℝ} {f : ℂ → ℂ}

omit [Fintype ι] [DecidableEq ι] in
theorem le_at {ι' : Type} {c C : ℝ} {p : ℕ} {K : TKernelC ι ι'} (h : KBqt c C p K) (hc : 0 ≤ c)
    (hC : 0 ≤ C) (n : Fin 3) (y y' : Pt ℤ) (i : ι) (j : ι') :
    ‖K n y y' i j‖ ≤ C * (1 + (pdist y 0 : ℝ)) ^ p := by
  refine (h n y y' i j).trans ?_
  have h1 : Real.exp (-(c * pdist y y')) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := YMFlow.Lib.Series.pdist_nonneg' y y'; nlinarith)
  have h2 : 0 ≤ C * (1 + (pdist y 0 : ℝ)) ^ p := by have := YMFlow.Lib.Series.pdist_nonneg' y 0; positivity
  calc C * (1 + (pdist y 0 : ℝ)) ^ p * Real.exp (-(c * pdist y y')) ≤ C * (1 + (pdist y 0 : ℝ)) ^ p * 1 :=
        mul_le_mul_of_nonneg_left h1 h2
    _ = _ := mul_one _

end YMFlow.Lib.Misc.KBqt

namespace YMFlow.Lib.Misc.IsCovC

open YMFlow Complex Set Filter Topology
variable {ι ι' ι'' : Type}
variable [Fintype ι] [Fintype ι'] {A : Matrix ι ι ℂ} {A' : Matrix ι' ι' ℂ}

theorem add {K L : TKernelC ι ι'} {Kz Lz : Pt ℤ → Fin 3 → Matrix ι ι' ℂ}
    (hK : IsCovC A A' K Kz) (hL : IsCovC A A' L Lz) : IsCovC A A' (K + L) (Kz + Lz) := by
  have h := hK.sub ((hL.smul (-1)))
  simp only [neg_smul, one_smul, sub_neg_eq_add] at h
  exact h

end YMFlow.Lib.Misc.IsCovC

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology
variable {ι ι' ι'' : Type}
variable [Fintype ι']

omit [Fintype ι'] in
theorem KBt_add {K K' : TKernelC ι ι'} (hK : KBt K) (hK' : KBt K') : KBt (K + K') :=
  fun n => KB_add (hK n) (hK' n)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology
variable {ι ι' ι'' : Type}
variable [Fintype ι] [Fintype ι'] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}

theorem cov_add {X Y : TKernel ι ι'} {Xz Yz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ}
    (hX : X.IsCovariantWith adE adE' Xz) (hY : Y.IsCovariantWith adE adE' Yz) :
    (X + Y).IsCovariantWith adE adE' (fun z n => Xz z n + Yz z n) := by
  have h := cov_re ((cov_toC hX).add (cov_toC hY))
  rw [← toC_add, re_toC] at h
  simpa only [Pi.add_apply, cre_add_cC] using h

theorem cov_sub {X Y : TKernel ι ι'} {Xz Yz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ}
    (hX : X.IsCovariantWith adE adE' Xz) (hY : Y.IsCovariantWith adE adE' Yz) :
    (X - Y).IsCovariantWith adE adE' (fun z n => Xz z n - Yz z n) := by
  have h := cov_re ((cov_toC hX).sub (cov_toC hY))
  rw [← toC_sub, re_toC] at h
  simpa only [Pi.sub_apply, cre_sub_cC] using h

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
open scoped ComplexOrder
variable {ι ι' ι'' : Type} [Fintype ι] [Fintype ι'] [Fintype ι'']
  {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ} {adE'' : Matrix ι'' ι'' ℝ}

omit [Fintype ι''] in
theorem isCov_add {X Y : TKernel ι ι'} (hX : M2.IsCov adE adE' X) (hY : M2.IsCov adE adE' Y) :
    M2.IsCov adE adE' (X + Y) :=
  ⟨_, cov_add hX.choose_spec hY.choose_spec⟩

omit [Fintype ι''] in
theorem isCov_sub {X Y : TKernel ι ι'} (hX : M2.IsCov adE adE' X) (hY : M2.IsCov adE adE' Y) :
    M2.IsCov adE adE' (X - Y) :=
  ⟨_, cov_sub hX.choose_spec hY.choose_spec⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
open scoped ComplexOrder

/-- **Affine families** `𝒳 + ϑ𝒴` on a compact interval. -/
theorem affine_family {ι ι' : Type} [Fintype ι] [Fintype ι'] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}
    {X Y : TKernel ι ι'} (hX : M2.IsCov adE adE' X) (hY : M2.IsCov adE adE' Y) (a b : ℝ) :
    M2.IsCovDiffFamily adE adE' (fun θ => X + θ • Y) (fun _ => Y) (Icc a b) := by
  obtain ⟨Xz, hXc⟩ := hX
  obtain ⟨Yz, hYc⟩ := hY
  obtain ⟨c1, C1, hc1, hb1⟩ := hXc.2.1
  obtain ⟨c2, C2, hc2, hb2⟩ := hYc.2.1
  set M := max |a| |b|
  set c := min c1 c2
  set D := max C1 0 + (M + 1) * max C2 0
  have hM : 0 ≤ M := (abs_nonneg a).trans (le_max_left _ _)
  have w1 : ∀ z n i j, |Xz z n i j| ≤ max C1 0 * Real.exp (-(c * pdist z 0)) := fun z n i j =>
    bound_mono (hb1 z n i j) (le_max_left _ _) (min_le_left _ _) (by positivity) (le_max_right _ _)
  have w2 : ∀ z n i j, |Yz z n i j| ≤ max C2 0 * Real.exp (-(c * pdist z 0)) := fun z n i j =>
    bound_mono (hb2 z n i j) (le_max_left _ _) (min_le_right _ _) (by positivity) (le_max_right _ _)
  refine ⟨fun θ z n => Xz z n + θ • Yz z n, fun _ => Yz, c, D, lt_min hc1 hc2,
    fun θ _ => ⟨cov_add hXc (cov_smul θ hYc), hYc⟩, fun θ hθ z n i j => ⟨?_, ?_⟩,
    fun θ _ n y y' i j => ?_⟩
  · have hθ' : |θ| ≤ M := abs_le_max_abs_abs hθ.1 hθ.2
    have e1 := w1 z n i j
    have e2 := w2 z n i j
    have hE := Real.exp_pos (-(c * pdist z 0))
    have hC2 := le_max_right C2 0
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    calc |Xz z n i j + θ * Yz z n i j| ≤ |Xz z n i j| + |θ| * |Yz z n i j| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ max C1 0 * Real.exp (-(c * pdist z 0)) + M * (max C2 0 * Real.exp (-(c * pdist z 0))) := by
          gcongr
      _ ≤ D * Real.exp (-(c * pdist z 0)) := by
          simp only [D]; nlinarith [mul_nonneg hC2 hE.le]
  · have hE := Real.exp_pos (-(c * pdist z 0))
    have hC1 := le_max_right C1 0
    have hC2 := le_max_right C2 0
    refine (w2 z n i j).trans ?_
    simp only [D]; nlinarith [mul_nonneg hC2 hE.le, mul_nonneg hC1 hE.le, mul_nonneg hM (mul_nonneg hC2 hE.le)]
  · have h := (((hasDerivAt_id θ).mul_const (Y n y y' i j)).const_add (X n y y' i j)).hasDerivWithinAt
      (s := Icc a b)
    simpa using h

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The constant of `kbqt_of_cov` for real kernels. -/
def cst (adE : Matrix ι ι ℝ) (c C : ℝ) : ℝ := (1 + mb (cC adE)) ^ 2 * C * YMFlow.Lib.Series.powA 4 c

omit [DecidableEq ι] in
theorem cst_nonneg (adE : Matrix ι ι ℝ) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) : 0 ≤ cst adE c C := by
  unfold cst; have := YMFlow.Lib.Series.powA_nonneg 4 hc; positivity

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {ι ι' ι'' κ : Type}

/-- `(1+|x|)²(1+|z|)⁴ e^{-c|z|}`-type bounds give exponential decay. -/
theorem decay_of_poly {c : ℝ} (hc : 0 < c) (q : ℕ) (z : Pt ℤ) :
    (1 + (pdist z 0 : ℝ)) ^ q * Real.exp (-(c * pdist z 0)) ≤
      YMFlow.Lib.Series.powA q c * Real.exp (-(c / 2 * pdist z 0)) :=
  YMFlow.Lib.Series.pow_exp_le q hc (YMFlow.Lib.Series.pdist_nonneg' _ _)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc.IsCovC

open YMFlow
variable {ι ι' ι'' κ : Type}
variable [Fintype ι] [Fintype ι'] {A : Matrix ι ι ℂ} {A' : Matrix ι' ι' ℂ}

theorem kbt {K : TKernelC ι ι'} {Kz : Pt ℤ → Fin 3 → Matrix ι ι' ℂ}
    (h : IsCovC A A' K Kz) : KBt K := by
  intro n
  obtain ⟨c, C, hc, hC, hb⟩ := h.2.1
  refine ⟨c / 2, (1 + mb A) ^ 2 * C * YMFlow.Lib.Series.powA 4 c, 2, by positivity,
    by have := mb_nonneg A; have := YMFlow.Lib.Series.powA_nonneg 4 hc; positivity, fun y y' i j => ?_⟩
  rw [h.kernel_eq]
  set z := y' - y
  have hz : pdist y y' = pdist z 0 := YMFlow.Lib.Series.pdist_eq_sub y y'
  have hX : (0 : ℝ) ≤ 1 + pdist y 0 := by positivity
  have e1 := texp_entry_le (YMFlow.Lib.OneStep.wr y z : ℂ) A (Kz z) (by positivity) (fun m k l => hb z m k l) n i j
  have e2 : (1 + ‖(YMFlow.Lib.OneStep.wr y z : ℂ)‖) ^ 2 ≤ (1 + (pdist y 0 : ℝ)) ^ 2 * (1 + (pdist z 0 : ℝ)) ^ 4 := by
    have h1 := norm_wr_le y z
    calc (1 + ‖(YMFlow.Lib.OneStep.wr y z : ℂ)‖) ^ 2 ≤ ((1 + (pdist y 0 : ℝ)) * (1 + (pdist z 0 : ℝ)) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = _ := by ring
  have e3 := decay_of_poly hc 4 z
  rw [hz]
  calc ‖texp (YMFlow.Lib.OneStep.wr y z : ℂ) A (Kz z) n i j‖
      ≤ (1 + ‖(YMFlow.Lib.OneStep.wr y z : ℂ)‖) ^ 2 * (1 + mb A) ^ 2 * (C * Real.exp (-(c * pdist z 0))) := e1
    _ ≤ ((1 + (pdist y 0 : ℝ)) ^ 2 * (1 + (pdist z 0 : ℝ)) ^ 4) * (1 + mb A) ^ 2 *
        (C * Real.exp (-(c * pdist z 0))) := by
        have := mb_nonneg A; gcongr
    _ = (1 + mb A) ^ 2 * C * (1 + (pdist y 0 : ℝ)) ^ 2 *
        ((1 + (pdist z 0 : ℝ)) ^ 4 * Real.exp (-(c * pdist z 0))) := by ring
    _ ≤ (1 + mb A) ^ 2 * C * (1 + (pdist y 0 : ℝ)) ^ 2 *
        (YMFlow.Lib.Series.powA 4 c * Real.exp (-(c / 2 * pdist z 0))) := by
        have := mb_nonneg A; gcongr
    _ = _ := by ring

end YMFlow.Lib.Misc.IsCovC

namespace YMFlow.Lib.Misc

open YMFlow
variable {ι ι' ι'' κ : Type}
variable [Fintype ι] [Fintype ι'] {A : Matrix ι ι ℂ} {A' : Matrix ι' ι' ℂ}

/-- Magnetically invariant intertwining kernels with kernel bounds are covariant. -/
theorem isCovC_of_mag {K : TKernelC ι ι'} (hK : KBt K) (hI : Intw A A' K) (hM : MagInv A K) :
    IsCovC A A' K (kz0 A K) := by
  refine ⟨fun z n => texp_intw _ A A' _ (fun m => hI m 0 z) n, ?_, fun y z => ?_⟩
  · choose c C p hc hC hb using hK
    let c0 : ℝ := min (c 0) (min (c 1) (c 2))
    let C0 : ℝ := ∑ k, C k
    have hc0 : 0 < c0 := lt_min (hc 0) (lt_min (hc 1) (hc 2))
    have hC0 : 0 ≤ C0 := Finset.sum_nonneg fun k _ => hC k
    have hcm : ∀ m, c0 ≤ c m := by
      intro m; fin_cases m
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    have hCm : ∀ m, C m ≤ C0 := fun m =>
      Finset.single_le_sum (f := C) (fun k _ => hC k) (Finset.mem_univ m)
    have hrow : ∀ z m k l, ‖K m 0 z k l‖ ≤ C0 * Real.exp (-(c0 * pdist z 0)) := by
      intro z m k l
      refine (hb m 0 z k l).trans ?_
      rw [show pdist (0 : Pt ℤ) 0 = 0 from YMFlow.Lib.LatticeSym.pdist_self' 0, Nat.cast_zero, add_zero, one_pow, mul_one,
        YMFlow.Lib.LatticeSym.pdist_comm']
      exact mul_le_mul (hCm m) (exp_mono (hcm m) (YMFlow.Lib.Series.pdist_nonneg' _ _)) (by positivity) hC0
    refine ⟨c0 / 2, (1 + mb A) ^ 2 * C0 * YMFlow.Lib.Series.powA 4 c0, by positivity,
      by have := mb_nonneg A; have := YMFlow.Lib.Series.powA_nonneg 4 hc0; positivity, fun z n i j => ?_⟩
    have e1 := texp_entry_le (-(hz2 z : ℂ)) A (fun m => K m 0 z) (by positivity)
      (fun m k l => hrow z m k l) n i j
    have e2 : (1 + ‖(-(hz2 z : ℂ))‖) ^ 2 ≤ (1 + (pdist z 0 : ℝ)) ^ 4 := by
      have h2 := norm_half_le z
      calc _ ≤ ((1 + (pdist z 0 : ℝ)) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
        _ = _ := by ring
    have e3 := decay_of_poly hc0 4 z
    calc ‖kz0 A K z n i j‖ ≤ (1 + ‖(-(hz2 z : ℂ))‖) ^ 2 * (1 + mb A) ^ 2 *
          (C0 * Real.exp (-(c0 * pdist z 0))) := e1
      _ ≤ (1 + (pdist z 0 : ℝ)) ^ 4 * (1 + mb A) ^ 2 * (C0 * Real.exp (-(c0 * pdist z 0))) := by
          have := mb_nonneg A; gcongr
      _ = (1 + mb A) ^ 2 * C0 * ((1 + (pdist z 0 : ℝ)) ^ 4 * Real.exp (-(c0 * pdist z 0))) := by ring
      _ ≤ (1 + mb A) ^ 2 * C0 * (YMFlow.Lib.Series.powA 4 c0 * Real.exp (-(c0 / 2 * pdist z 0))) := by
          have := mb_nonneg A; gcongr
      _ = _ := by ring
  · have := hM y 0 z
    simp only [zero_add] at this
    rw [add_comm y z, this]
    unfold kz0
    rw [texp_texp]
    congr 1
    simp only [mr, YMFlow.Lib.OneStep.wr, hz2, Pi.zero_apply, Int.cast_zero, sub_zero]; push_cast; ring

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {ι ι' ι'' κ : Type}
variable [Fintype ι] [Fintype ι'] [Fintype ι'']

theorem kbt_of_cov {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ} {O : TKernel ι ι'}
    {Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ} (h : O.IsCovariantWith adE adE' Oz) : KBt O.toC :=
  (cov_toC h).kbt

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
variable {ι ι' ι'' : Type}

/-- Quantitative bound of a covariant `t`-kernel by the bound of its coefficients. -/
theorem kbqt_of_cov [Fintype ι] [Fintype ι'] {A : Matrix ι ι ℂ} {A' : Matrix ι' ι' ℂ} {K : TKernelC ι ι'}
    {Kz : Pt ℤ → Fin 3 → Matrix ι ι' ℂ} (h : IsCovC A A' K Kz) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hb : ∀ z m k l, ‖Kz z m k l‖ ≤ C * Real.exp (-(c * pdist z 0))) :
    KBqt (c / 2) ((1 + mb A) ^ 2 * C * YMFlow.Lib.Series.powA 4 c) 2 K := by
  intro n y y' i j
  rw [h.kernel_eq]
  set z := y' - y
  have hz : pdist y y' = pdist z 0 := YMFlow.Lib.Series.pdist_eq_sub y y'
  have e1 := texp_entry_le (YMFlow.Lib.OneStep.wr y z : ℂ) A (Kz z) (by positivity) (fun m k l => hb z m k l) n i j
  have e2 : (1 + ‖(YMFlow.Lib.OneStep.wr y z : ℂ)‖) ^ 2 ≤ (1 + (pdist y 0 : ℝ)) ^ 2 * (1 + (pdist z 0 : ℝ)) ^ 4 := by
    have h1 := norm_wr_le y z
    calc (1 + ‖(YMFlow.Lib.OneStep.wr y z : ℂ)‖) ^ 2 ≤ ((1 + (pdist y 0 : ℝ)) * (1 + (pdist z 0 : ℝ)) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = _ := by ring
  have e3 := decay_of_poly hc 4 z
  rw [hz]
  calc ‖texp (YMFlow.Lib.OneStep.wr y z : ℂ) A (Kz z) n i j‖
      ≤ (1 + ‖(YMFlow.Lib.OneStep.wr y z : ℂ)‖) ^ 2 * (1 + mb A) ^ 2 * (C * Real.exp (-(c * pdist z 0))) := e1
    _ ≤ ((1 + (pdist y 0 : ℝ)) ^ 2 * (1 + (pdist z 0 : ℝ)) ^ 4) * (1 + mb A) ^ 2 *
        (C * Real.exp (-(c * pdist z 0))) := by
        have := mb_nonneg A; gcongr
    _ = (1 + mb A) ^ 2 * C * (1 + (pdist y 0 : ℝ)) ^ 2 *
        ((1 + (pdist z 0 : ℝ)) ^ 4 * Real.exp (-(c * pdist z 0))) := by ring
    _ ≤ (1 + mb A) ^ 2 * C * (1 + (pdist y 0 : ℝ)) ^ 2 *
        (YMFlow.Lib.Series.powA 4 c * Real.exp (-(c / 2 * pdist z 0))) := by
        have := mb_nonneg A; gcongr
    _ = _ := by ring

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem kbqt_real {adE : Matrix ι ι ℝ} {O : TKernel ι ι} {Oz : Pt ℤ → Fin 3 → Matrix ι ι ℝ}
    (h : O.IsCovariantWith adE adE Oz) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hb : ∀ z n i j, |Oz z n i j| ≤ C * Real.exp (-(c * pdist z 0))) :
    KBqt (c / 2) (cst adE c C) 2 O.toC :=
  kbqt_of_cov (cov_toC h) hc hC fun z m k l => by
    simpa only [Matrix.map_apply, norm_real, Real.norm_eq_abs] using hb z m k l

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {adE : Matrix ι ι ℝ} {O O' : ℝ → TKernel ι ι} {Oz Oz' : ℝ → Pt ℤ → Fin 3 → Matrix ι ι ℝ}
  {a b θ0 c C : ℝ}

omit [DecidableEq ι] in
theorem dq_bound (hθ : θ0 ∈ Icc a b) (hc : 0 < c) (hC : 0 ≤ C)
    (hcov' : ∀ s ∈ Icc a b, (O' s).IsCovariantWith adE adE (Oz' s))
    (hb' : ∀ s ∈ Icc a b, ∀ z n i j, |Oz' s z n i j| ≤ C * Real.exp (-(c * pdist z 0)))
    (hd : ∀ s ∈ Icc a b, ∀ n y y' i j,
      HasDerivWithinAt (fun s => O s n y y' i j) (O' s n y y' i j) (Icc a b) s)
    {s : ℝ} (hs : s ∈ Icc a b) (hne : s ≠ θ0) :
    KBqt (c / 2) (cst adE c C) 2 (dq (fun s => (O s).toC) θ0 s) := by
  intro n y y' i j
  set M := cst adE c C * (1 + (pdist y 0 : ℝ)) ^ 2 * Real.exp (-(c / 2 * pdist y y'))
  have hM : ∀ t ∈ Icc a b, ‖O' t n y y' i j‖ ≤ M := fun t ht => by
    have := kbqt_real (hcov' t ht) hc hC (hb' t ht) n y y' i j
    rwa [toC_apply, norm_real] at this
  have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => hd t ht n y y' i j) hM hθ hs
  have hpos : 0 < ‖s - θ0‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have e : dq (fun s => (O s).toC) θ0 s n y y' i j =
      (((s - θ0)⁻¹ * (O s n y y' i j - O θ0 n y y' i j) : ℝ) : ℂ) := by
    simp only [dq, Pi.smul_apply, Pi.sub_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, toC_apply]
    push_cast; ring
  rw [e, norm_real, norm_mul, norm_inv]
  calc ‖s - θ0‖⁻¹ * ‖O s n y y' i j - O θ0 n y y' i j‖ ≤ ‖s - θ0‖⁻¹ * (M * ‖s - θ0‖) := by gcongr
    _ = M := by field_simp

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
variable {ι ι' ι'' : Type}

theorem kz0_bound [Fintype ι] {A : Matrix ι ι ℂ} {K : TKernelC ι ι'} {c C : ℝ} {p : ℕ} (hc : 0 < c)
    (hC : 0 ≤ C) (hK : KBqt c C p K) (z : Pt ℤ) (n : Fin 3) (i : ι) (j : ι') :
    ‖kz0 A K z n i j‖ ≤ (1 + mb A) ^ 2 * C * YMFlow.Lib.Series.powA 4 c * Real.exp (-(c / 2 * pdist z 0)) := by
  have hB : ∀ m k l, ‖(fun n => K n 0 z) m k l‖ ≤ C * Real.exp (-(c * pdist z 0)) := fun m k l => by
    have := hK m 0 z k l
    simpa [YMFlow.Lib.LatticeSym.pdist_self', YMFlow.Lib.LatticeSym.pdist_comm'] using this
  have e1 := texp_entry_le (-(hz2 z : ℂ)) A (fun n => K n 0 z) (by positivity) hB n i j
  have e2 : 1 + ‖(-(hz2 z : ℂ))‖ ≤ (1 + (pdist z 0 : ℝ)) ^ 2 := by
    have h := norm_wr_le 0 z
    have e : YMFlow.Lib.OneStep.wr 0 z = hz2 z := by simp only [YMFlow.Lib.OneStep.wr, hz2, Pi.zero_apply, Int.cast_zero, zero_add]; ring
    rw [norm_neg, ← e]; simpa [YMFlow.Lib.LatticeSym.pdist_self'] using h
  have e3 := decay_of_poly hc 4 z
  have hA := mb_nonneg A
  calc ‖kz0 A K z n i j‖ ≤ (1 + ‖-(hz2 z : ℂ)‖) ^ 2 * (1 + mb A) ^ 2 * (C * Real.exp (-(c * pdist z 0))) :=
        e1
    _ ≤ ((1 + (pdist z 0 : ℝ)) ^ 2) ^ 2 * (1 + mb A) ^ 2 * (C * Real.exp (-(c * pdist z 0))) := by
        gcongr
    _ = (1 + mb A) ^ 2 * C * ((1 + (pdist z 0 : ℝ)) ^ 4 * Real.exp (-(c * pdist z 0))) := by ring
    _ ≤ (1 + mb A) ^ 2 * C * (YMFlow.Lib.Series.powA 4 c * Real.exp (-(c / 2 * pdist z 0))) := by gcongr
    _ = _ := by ring

theorem cov_kz0 [Fintype ι] [Fintype ι'] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ} {P : TKernel ι ι'}
    {Pz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ} (h : P.IsCovariantWith adE adE' Pz) :
    P.IsCovariantWith adE adE' (fun z n => cre (kz0 (cC adE) P.toC z n)) := by
  have hc := cov_toC h
  have h2 := cov_re (isCovC_of_mag hc.kbt hc.intw hc.magInv)
  rwa [re_toC] at h2

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
variable {ι ι' ι'' : Type} [Fintype ι] [Fintype ι'] [Fintype ι'']

theorem kbqt_realR {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ} {O : TKernel ι ι'}
    {Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ} (h : O.IsCovariantWith adE adE' Oz) {c C : ℝ} (hc : 0 < c)
    (hC : 0 ≤ C) (hb : ∀ z n i j, |Oz z n i j| ≤ C * Real.exp (-(c * pdist z 0))) :
    KBqt (c / 2) ((1 + mb (cC adE)) ^ 2 * C * YMFlow.Lib.Series.powA 4 c) 2 O.toC :=
  kbqt_of_cov (cov_toC h) hc hC fun z m k l => by
    simpa only [Matrix.map_apply, norm_real, Real.norm_eq_abs] using hb z m k l

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
variable {ι ι' ι'' : Type} [Fintype ι] [Fintype ι'] [Fintype ι'']
variable {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ} {adE'' : Matrix ι'' ι'' ℝ} {S : Set ℝ}
  {A A' : ℝ → TKernel ι ι'} {B B' : ℝ → TKernel ι' ι''}
  {Az Az' : ℝ → Pt ℤ → Fin 3 → Matrix ι ι' ℝ} {Bz Bz' : ℝ → Pt ℤ → Fin 3 → Matrix ι' ι'' ℝ}

omit [Fintype ι''] in
theorem loc_bound1 {θ0 ρ c C : ℝ} (hc : 0 < c)
    (hAc : ∀ θ ∈ S, (A θ).IsCovariantWith adE adE' (Az θ) ∧ (A' θ).IsCovariantWith adE adE' (Az' θ))
    (hb : ∀ θ ∈ S, |θ - θ0| < ρ → ∀ z n i j, |Az θ z n i j| ≤ C * Real.exp (-(c * pdist z 0)) ∧
      |Az' θ z n i j| ≤ C * Real.exp (-(c * pdist z 0))) :
    ∀ t ∈ S, |t - θ0| < ρ → KBqt (c / 2) ((1 + mb (cC adE)) ^ 2 * max C 0 * YMFlow.Lib.Series.powA 4 c) 2 (A t).toC ∧
      KBqt (c / 2) ((1 + mb (cC adE)) ^ 2 * max C 0 * YMFlow.Lib.Series.powA 4 c) 2 (A' t).toC := fun t ht h =>
  ⟨kbqt_realR (hAc t ht).1 hc (le_max_right _ _) fun z n i j =>
      bound_mono (hb t ht h z n i j).1 (le_max_left _ _) le_rfl (by positivity) (le_max_right _ _),
    kbqt_realR (hAc t ht).2 hc (le_max_right _ _) fun z n i j =>
      bound_mono (hb t ht h z n i j).2 (le_max_left _ _) le_rfl (by positivity) (le_max_right _ _)⟩

theorem loc_bounds {θ0 : ℝ}
    (hAc : ∀ θ ∈ S, (A θ).IsCovariantWith adE adE' (Az θ) ∧ (A' θ).IsCovariantWith adE adE' (Az' θ))
    (hBc : ∀ θ ∈ S, (B θ).IsCovariantWith adE' adE'' (Bz θ) ∧ (B' θ).IsCovariantWith adE' adE'' (Bz' θ))
    (hAb : ∃ ρ c C : ℝ, 0 < ρ ∧ 0 < c ∧ ∀ θ ∈ S, |θ - θ0| < ρ → ∀ z n i j,
      |Az θ z n i j| ≤ C * Real.exp (-(c * pdist z 0)) ∧ |Az' θ z n i j| ≤ C * Real.exp (-(c * pdist z 0)))
    (hBb : ∃ ρ c C : ℝ, 0 < ρ ∧ 0 < c ∧ ∀ θ ∈ S, |θ - θ0| < ρ → ∀ z n i j,
      |Bz θ z n i j| ≤ C * Real.exp (-(c * pdist z 0)) ∧ |Bz' θ z n i j| ≤ C * Real.exp (-(c * pdist z 0))) :
    ∃ ρ c K : ℝ, 0 < ρ ∧ 0 < c ∧ 0 ≤ K ∧ ∀ t ∈ S, |t - θ0| < ρ →
      KBqt c K 2 (A t).toC ∧ KBqt c K 2 (A' t).toC ∧ KBqt c K 2 (B t).toC ∧ KBqt c K 2 (B' t).toC := by
  obtain ⟨ρ1, c1, C1, hρ1, hc1, hb1⟩ := hAb
  obtain ⟨ρ2, c2, C2, hρ2, hc2, hb2⟩ := hBb
  set c := min c1 c2
  set C := max (max C1 C2) 0
  have hc : 0 < c := lt_min hc1 hc2
  have hC : 0 ≤ C := le_max_right _ _
  have w : ∀ {x C' c' d : ℝ}, |x| ≤ C' * Real.exp (-(c' * d)) → C' ≤ C → c ≤ c' → 0 ≤ d →
      |x| ≤ C * Real.exp (-(c * d)) := fun h h1 h2 hd => bound_mono h h1 h2 hd hC
  have hA := loc_bound1 (θ0 := θ0) (ρ := min ρ1 ρ2) hc hAc (C := C) fun θ hθ h z n i j =>
    ⟨w (hb1 θ hθ (h.trans_le (min_le_left _ _)) z n i j).1 ((le_max_left _ _).trans (le_max_left _ _)) (min_le_left _ _) (by positivity),
      w (hb1 θ hθ (h.trans_le (min_le_left _ _)) z n i j).2 ((le_max_left _ _).trans (le_max_left _ _)) (min_le_left _ _) (by positivity)⟩
  have hB := loc_bound1 (θ0 := θ0) (ρ := min ρ1 ρ2) hc hBc (C := C) fun θ hθ h z n i j =>
    ⟨w (hb2 θ hθ (h.trans_le (min_le_right _ _)) z n i j).1 ((le_max_right _ _).trans (le_max_left _ _)) (min_le_right _ _) (by positivity),
      w (hb2 θ hθ (h.trans_le (min_le_right _ _)) z n i j).2 ((le_max_right _ _).trans (le_max_left _ _)) (min_le_right _ _) (by positivity)⟩
  set K1 := (1 + mb (cC adE)) ^ 2 * max C 0 * YMFlow.Lib.Series.powA 4 c
  set K2 := (1 + mb (cC adE')) ^ 2 * max C 0 * YMFlow.Lib.Series.powA 4 c
  have hK1 : 0 ≤ K1 := by have := YMFlow.Lib.Series.powA_nonneg 4 hc; have := le_max_right C 0; positivity
  have hK2 : 0 ≤ K2 := by have := YMFlow.Lib.Series.powA_nonneg 4 hc; have := le_max_right C 0; positivity
  refine ⟨min ρ1 ρ2, c / 2, max K1 K2, lt_min hρ1 hρ2, half_pos hc, hK1.trans (le_max_left _ _),
    fun t ht h => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact (hA t ht h).1.mono hK1 le_rfl (le_max_left _ _) le_rfl
  · exact (hA t ht h).2.mono hK1 le_rfl (le_max_left _ _) le_rfl
  · exact (hB t ht h).1.mono hK2 le_rfl (le_max_right _ _) le_rfl
  · exact (hB t ht h).2.mono hK2 le_rfl (le_max_right _ _) le_rfl

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
open scoped ComplexOrder
variable {ι ι' ι'' : Type} [Fintype ι] [Fintype ι'] [Fintype ι'']
  {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ} {adE'' : Matrix ι'' ι'' ℝ}

omit [Fintype ι''] in
theorem isCov_kbt {X : TKernel ι ι'} (h : M2.IsCov adE adE' X) : KBt X.toC :=
  kbt_of_cov h.choose_spec

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory
variable {ι : Type}

/-- `hol a` is holomorphic on the strip `|Im w| < c/8`. -/
theorem hol_strip {a : Pt ℤ → Matrix ι ι ℂ} {c C : ℝ} (hc : 0 < c)
    (hb : ∀ w i j, ‖a w i j‖ ≤ C * Real.exp (-(c * pdist w 0))) (i j : ι) :
    DifferentiableOn ℂ (fun k => hol a k i j) (stripS (c / 8)) := by
  intro k hk
  have hu := (YMFlow.Lib.Series.summable_pow_exp (c := c / 2) (by positivity) 1).mul_left (4 * C)
  have hD := hasFDerivAt_tsum_of_isPreconnected hu (isOpen_stripS _) (YMFlow.Lib.Misc.convex_strip _).isPreconnected
    (f := fun z k => a z i j * Complex.exp (nz z k))
    (f' := fun z k => a z i j • (Complex.exp (nz z k) • nz z))
    (fun z k _ => ((nz z).hasFDerivAt.cexp).const_mul (a z i j))
    (fun z k hk => ?_) (zero_mem_stripS (by positivity)) ?_ hk
  · exact hD.differentiableAt.differentiableWithinAt
  · have hd : (0 : ℝ) ≤ pdist z 0 := by positivity
    have e0 := norm_term_strip hc (hb z i j) hk
    rw [norm_mul] at e0
    rw [norm_smul, norm_smul]
    have e2 := norm_nz_le z
    have hC0 : 0 ≤ C * Real.exp (-(c / 2 * pdist z 0)) :=
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans e0
    calc ‖a z i j‖ * (‖Complex.exp (nz z k)‖ * ‖nz z‖)
        = (‖a z i j‖ * ‖Complex.exp (nz z k)‖) * ‖nz z‖ := by ring
      _ ≤ (C * Real.exp (-(c / 2 * pdist z 0))) * (4 * pdist z 0) := by gcongr
      _ ≤ 4 * C * ((1 + (pdist z 0 : ℝ)) ^ 1 * Real.exp (-(c / 2 * pdist z 0))) := by
          nlinarith [Real.exp_pos (-(c / 2 * pdist z 0))]
  · simp only [map_zero, Complex.exp_zero, mul_one]
    refine Summable.of_norm_bounded ((YMFlow.Lib.Series.summable_exp_pt (a := c) hc).mul_left C) fun w => hb w i j

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Filter Topology
variable {ι ι' ι'' : Type}

/-- The constant of a composition. -/
def compC (n : ℕ) (c C1 C2 : ℝ) (p2 : ℕ) : ℝ := n * (C1 * C2 * YMFlow.Lib.Series.sumS p2 (c / 2))

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

/-- The constant of the bound of `TKernelC.inv`. -/
def invC (n : ℕ) (c C0 C : ℝ) (p : ℕ) : ℝ :=
  C0 + compC n (c / 2) C0 (compC n c C C0 0) p +
    compC n (c / 8) C0 (compC n (c / 4) C (compC n (c / 2) C0 (compC n c C C0 0) p) p) (p + p)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Filter Topology
variable {ι ι' ι'' : Type}

theorem compC_nonneg (n : ℕ) (c : ℝ) {C1 C2 : ℝ} (p2 : ℕ) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) :
    0 ≤ compC n c C1 C2 p2 := by
  unfold compC; have := YMFlow.Lib.Series.sumS_nonneg p2 (c / 2); positivity

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

theorem invC_nonneg (n : ℕ) (c : ℝ) {C0 C : ℝ} (hC0 : 0 ≤ C0) (hC : 0 ≤ C) (p : ℕ) :
    0 ≤ invC n c C0 C p := by
  have hD0 := compC_nonneg n c 0 hC hC0
  have hD1 := compC_nonneg n (c / 2) p hC0 hD0
  have hD2 := compC_nonneg n (c / 4) p hC hD1
  have hD3 := compC_nonneg n (c / 8) (p + p) hC0 hD2
  unfold invC; linarith

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {ι ι' ι'' κ : Type}

/-- The bound of one term of a composition. -/
theorem term_le {C1 C2 m : ℝ} {p1 p2 : ℕ} (hm : 0 < m) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) {a b : ℂ}
    {y u y'' : Pt ℤ}
    (ha : ‖a‖ ≤ C1 * (1 + (pdist y 0 : ℝ)) ^ p1 * Real.exp (-(m * pdist y u)))
    (hb : ‖b‖ ≤ C2 * (1 + (pdist u 0 : ℝ)) ^ p2 * Real.exp (-(m * pdist u y''))) :
    ‖a * b‖ ≤ C1 * C2 * (1 + (pdist y 0 : ℝ)) ^ (p1 + p2) * Real.exp (-(m / 2 * pdist y y'')) *
      ((1 + (pdist y u : ℝ)) ^ p2 * Real.exp (-(m / 2 * pdist y u))) := by
  rw [norm_mul]
  have hX : (0 : ℝ) ≤ 1 + pdist y 0 := by positivity
  have hu : (1 + (pdist u 0 : ℝ)) ^ p2 ≤ (1 + pdist y 0) ^ p2 * (1 + pdist y u) ^ p2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (YMFlow.Lib.Series.one_add_le_mul y u) _
  have he := YMFlow.Lib.Series.conv_le hm y u y''
  calc ‖a‖ * ‖b‖ ≤ (C1 * (1 + (pdist y 0 : ℝ)) ^ p1 * Real.exp (-(m * pdist y u))) *
        (C2 * (1 + (pdist u 0 : ℝ)) ^ p2 * Real.exp (-(m * pdist u y''))) :=
        mul_le_mul ha hb (norm_nonneg _) (by positivity)
    _ ≤ (C1 * (1 + (pdist y 0 : ℝ)) ^ p1 * Real.exp (-(m * pdist y u))) *
        (C2 * ((1 + pdist y 0) ^ p2 * (1 + pdist y u) ^ p2) * Real.exp (-(m * pdist u y''))) := by
        gcongr
    _ = C1 * C2 * (1 + (pdist y 0 : ℝ)) ^ (p1 + p2) * (1 + (pdist y u : ℝ)) ^ p2 *
        (Real.exp (-(m * pdist y u)) * Real.exp (-(m * pdist u y''))) := by ring
    _ ≤ C1 * C2 * (1 + (pdist y 0 : ℝ)) ^ (p1 + p2) * (1 + (pdist y u : ℝ)) ^ p2 *
        (Real.exp (-(m / 2 * pdist y y'')) * Real.exp (-(m / 2 * pdist y u))) := by gcongr
    _ = _ := by ring

theorem comp_summable_norm {K : KernelC ι ι'} {L : KernelC ι' ι''} (hK : KB K) (hL : KB L)
    (y y'' : Pt ℤ) (i : ι) (j : ι') (k : ι'') :
    Summable fun u => ‖K y u i j * L u y'' j k‖ := by
  obtain ⟨m, C1, C2, p1, p2, hm, hC1, hC2, h1, h2⟩ := hK.common hL
  refine Summable.of_nonneg_of_le (fun u => norm_nonneg _)
    (fun u => term_le hm hC1 hC2 (h1 y u i j) (h2 u y'' j k))
    ((YMFlow.Lib.Series.summable_row (by positivity) p2 y).mul_left _)

theorem comp_summable {K : KernelC ι ι'} {L : KernelC ι' ι''} (hK : KB K) (hL : KB L)
    (y y'' : Pt ℤ) (i : ι) (j : ι') (k : ι'') :
    Summable fun u => K y u i j * L u y'' j k :=
  (comp_summable_norm hK hL y y'' i j k).of_norm

theorem comp_summable_mat [Fintype ι'] {K : KernelC ι ι'} {L : KernelC ι' ι''} (hK : KB K)
    (hL : KB L) (y y'' : Pt ℤ) : Summable fun u => K y u * L u y'' := by
  refine Pi.summable.2 fun i => Pi.summable.2 fun k => ?_
  simp only [Matrix.mul_apply]
  exact summable_sum fun j _ => comp_summable hK hL y y'' i j k

theorem comp_apply [Fintype ι'] {K : KernelC ι ι'} {L : KernelC ι' ι''} (hK : KB K) (hL : KB L)
    (y y'' : Pt ℤ) (i : ι) (k : ι'') :
    K.comp L y y'' i k = ∑' u, ∑ j, K y u i j * L u y'' j k := by
  unfold KernelC.comp
  rw [mat_tsum_apply (comp_summable_mat hK hL y y'')]
  rfl

theorem KB_comp [Fintype ι'] {K : KernelC ι ι'} {L : KernelC ι' ι''} (hK : KB K) (hL : KB L) :
    KB (K.comp L) := by
  obtain ⟨m, C1, C2, p1, p2, hm, hC1, hC2, h1, h2⟩ := hK.common hL
  refine ⟨m / 2, Fintype.card ι' * (C1 * C2 * YMFlow.Lib.Series.sumS p2 (m / 2)), p1 + p2, by positivity,
    by have := YMFlow.Lib.Series.sumS_nonneg p2 (m / 2); positivity, fun y y'' i k => ?_⟩
  rw [comp_apply hK hL]
  have hb : ∀ j u, ‖K y u i j * L u y'' j k‖ ≤ C1 * C2 * (1 + (pdist y 0 : ℝ)) ^ (p1 + p2) *
      Real.exp (-(m / 2 * pdist y y'')) *
      ((1 + (pdist y u : ℝ)) ^ p2 * Real.exp (-(m / 2 * pdist y u))) :=
    fun j u => term_le hm hC1 hC2 (h1 y u i j) (h2 u y'' j k)
  have hrow := YMFlow.Lib.Series.summable_row (c := m / 2) (by positivity) p2 y
  have hj : ∀ j : ι', Summable fun u => K y u i j * L u y'' j k :=
    fun j => comp_summable hK hL y y'' i j k
  have e : ∑' u, ∑ j, K y u i j * L u y'' j k = ∑ j, ∑' u, K y u i j * L u y'' j k :=
    Summable.tsum_finsetSum fun j _ => hj j
  rw [e]
  calc ‖∑ j, ∑' u, K y u i j * L u y'' j k‖ ≤ ∑ j : ι', ‖∑' u, K y u i j * L u y'' j k‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j : ι', C1 * C2 * (1 + (pdist y 0 : ℝ)) ^ (p1 + p2) *
        Real.exp (-(m / 2 * pdist y y'')) * YMFlow.Lib.Series.sumS p2 (m / 2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine (norm_tsum_le_tsum_norm (comp_summable_norm hK hL y y'' i j k)).trans ?_
        rw [← YMFlow.Lib.Series.tsum_row p2 (m / 2) y, ← tsum_mul_left]
        exact Summable.tsum_le_tsum (fun u => hb j u) (comp_summable_norm hK hL y y'' i j k)
          (hrow.mul_left _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem one_add_le_mul2 (y u v : Pt ℤ) :
    1 + (pdist v 0 : ℝ) ≤ (1 + pdist y 0) * (1 + pdist y u) * (1 + pdist u v) := by
  have h1 := YMFlow.Lib.Series.one_add_le_mul u v
  have h2 := YMFlow.Lib.Series.one_add_le_mul y u
  have : (0 : ℝ) ≤ 1 + pdist u v := by positivity
  nlinarith

theorem comp_assoc [Fintype ι'] [Fintype ι''] {K : KernelC ι ι'} {L : KernelC ι' ι''}
    {M : KernelC ι'' κ} (hK : KB K) (hL : KB L) (hM : KB M) :
    (K.comp L).comp M = K.comp (L.comp M) := by
  funext y w
  ext i l
  rw [comp_apply (KB_comp hK hL) hM, comp_apply hK (KB_comp hL hM)]
  simp_rw [comp_apply hK hL, comp_apply hL hM]
  simp_rw [← tsum_mul_right, Finset.sum_mul, ← tsum_mul_left, Finset.mul_sum, mul_assoc]
  refine tsum_sum_comm (F := fun u j v k => K y u i j * (L u v j k * M v w k l)) ?_
  obtain ⟨m, C1, C2, p1, p2, hm, hC1, hC2, h1, h2⟩ := hK.common hL
  obtain ⟨c3, C3, p3, hc3, hC3, h3⟩ := hM
  set X : ℝ := 1 + pdist y 0
  have hX : 0 ≤ X := by positivity
  let G : Pt ℤ × Pt ℤ → ℝ := fun p => C1 * C2 * C3 * X ^ (p1 + p2 + p3) *
    (((1 + (pdist y p.1 : ℝ)) ^ (p2 + p3) * Real.exp (-(m * pdist y p.1))) *
      ((1 + (pdist (p.2 - p.1) 0 : ℝ)) ^ p3 * Real.exp (-(m * pdist (p.2 - p.1) 0))))
  have hG : Summable G := by
    refine Summable.mul_left _ ?_
    have hs := summable_pair (YMFlow.Lib.Series.summable_row hm (p2 + p3) y) (YMFlow.Lib.Series.summable_pow_exp hm p3)
      (fun _ => by positivity) (fun _ => by positivity)
    exact hs
  refine Summable.of_norm_bounded (summable_4 hG (fun p => by positivity)) (fun x => ?_)
  obtain ⟨⟨u, j⟩, ⟨v, k⟩⟩ := x
  simp only [G, norm_mul]
  have e1 := h1 y u i j
  have e2 := h2 u v j k
  have e3 := h3 v w k l
  have f3 : Real.exp (-(c3 * pdist v w)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have := YMFlow.Lib.Series.pdist_nonneg' v w; nlinarith
  have q2 : (1 + (pdist u 0 : ℝ)) ^ p2 ≤ X ^ p2 * (1 + pdist y u) ^ p2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (YMFlow.Lib.Series.one_add_le_mul y u) _
  have q3 : (1 + (pdist v 0 : ℝ)) ^ p3 ≤ X ^ p3 * (1 + pdist y u) ^ p3 * (1 + pdist u v) ^ p3 := by
    rw [← mul_pow, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) (one_add_le_mul2 y u v) _
  rw [← YMFlow.Lib.Series.pdist_eq_sub u v]
  have b1 : ‖K y u i j‖ ≤ C1 * X ^ p1 * Real.exp (-(m * pdist y u)) := e1
  have b2 : ‖L u v j k‖ ≤ C2 * (X ^ p2 * (1 + pdist y u) ^ p2) * Real.exp (-(m * pdist u v)) :=
    e2.trans (by gcongr)
  have b3 : ‖M v w k l‖ ≤ C3 * (X ^ p3 * (1 + pdist y u) ^ p3 * (1 + pdist u v) ^ p3) := by
    refine e3.trans ?_
    calc C3 * (1 + (pdist v 0 : ℝ)) ^ p3 * Real.exp (-(c3 * pdist v w))
        ≤ C3 * (1 + (pdist v 0 : ℝ)) ^ p3 * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; gcongr
  calc ‖K y u i j‖ * (‖L u v j k‖ * ‖M v w k l‖)
      ≤ (C1 * X ^ p1 * Real.exp (-(m * pdist y u))) *
        ((C2 * (X ^ p2 * (1 + pdist y u) ^ p2) * Real.exp (-(m * pdist u v))) *
          (C3 * (X ^ p3 * (1 + pdist y u) ^ p3 * (1 + pdist u v) ^ p3))) := by
        gcongr
    _ = _ := by ring

theorem summable_tprod [Fintype ι'] {K : TKernelC ι ι'} {L : TKernelC ι' ι''} (hK : KBt K) (hL : KBt L)
    (y y'' : Pt ℤ) (n : Fin 3) :
    Summable fun u => tprod (fun m => K m y u) (fun m => L m u y'') n := by
  have h := fun a b => comp_summable_mat (hK a) (hL b) y y''
  fin_cases n
  · exact h 0 0
  · exact (h 0 1).add (h 1 0)
  · exact ((h 0 2).add (h 1 1)).add (h 2 0)

theorem cmul_apply [Fintype ι'] {K : TKernelC ι ι'} {L : TKernelC ι' ι''} (hK : KBt K) (hL : KBt L)
    (n : Fin 3) (y y'' : Pt ℤ) :
    M2.cmul K L n y y'' = ∑' u, tprod (fun m => K m y u) (fun m => L m u y'') n := by
  have e : ∀ u, tprod (fun m => K m y u) (fun m => L m u y'') n =
      ∑ a : Fin 3, ∑ b : Fin 3, if (a : ℕ) + b = n then K a y u * L b u y'' else 0 := by
    intro u; rw [← tprod_eq]
  simp_rw [e]
  rw [tsum_ite3 (fun a b : Fin 3 => (a : ℕ) + b = n) (fun a b u => K a y u * L b u y'')
    (fun a b => comp_summable_mat (hK a) (hL b) y y'')]
  rfl

theorem KBt_cmul [Fintype ι'] {K : TKernelC ι ι'} {L : TKernelC ι' ι''} (hK : KBt K) (hL : KBt L) :
    KBt (M2.cmul K L) := by
  intro n
  have e : M2.cmul K L n = ∑ a : Fin 3, ∑ b : Fin 3,
      if (a : ℕ) + b = n then (K a).comp (L b) else 0 := by
    funext y y''
    simp only [M2.cmul, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> rfl
  rw [e]
  have hs : ∀ (s : Finset (Fin 3)) (F : Fin 3 → KernelC ι ι''), (∀ a, KB (F a)) → KB (∑ a ∈ s, F a) := by
    intro s F hF
    induction s using Finset.induction_on with
    | empty => simpa using KB_zero
    | insert a s ha ih => rw [Finset.sum_insert ha]; exact KB_add (hF a) ih
  refine hs _ _ fun a => hs _ _ fun b => ?_
  split_ifs
  · exact KB_comp (hK a) (hL b)
  · exact KB_zero

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {ι ι' ι'' κ : Type}
variable [Fintype ι] [Fintype ι'] [Fintype ι''] {A : Matrix ι ι ℂ} {A' : Matrix ι' ι' ℂ}
  {A'' : Matrix ι'' ι'' ℂ}

theorem intw_cmul {K : TKernelC ι ι'} {L : TKernelC ι' ι''} (hK : KBt K) (hL : KBt L)
    (hIK : Intw A A' K) (hIL : Intw A' A'' L) : Intw A A'' (M2.cmul K L) := by
  intro n y y''
  rw [cmul_apply hK hL, mul_tsum A (summable_tprod hK hL y y'' n),
    tsum_mul A'' (summable_tprod hK hL y y'' n)]
  refine tsum_congr fun u => ?_
  have h1 : ∀ a b, A * (K a y u * L b u y'') = K a y u * L b u y'' * A'' := by
    intro a b
    rw [← Matrix.mul_assoc, hIK, Matrix.mul_assoc, hIL, Matrix.mul_assoc]
  fin_cases n
  · exact h1 0 0
  · show A * tprod _ _ 1 = tprod _ _ 1 * A''
    simp only [tprod_1, Matrix.mul_add, Matrix.add_mul, h1]
  · show A * tprod _ _ 2 = tprod _ _ 2 * A''
    simp only [tprod_2, Matrix.mul_add, Matrix.add_mul, h1]

omit [Fintype ι''] in
theorem magInv_cmul {K : TKernelC ι ι'} {L : TKernelC ι' ι''} (hK : KBt K) (hL : KBt L)
    (hIK : Intw A A' K) (hMK : MagInv A K) (hML : MagInv A' L) : MagInv A (M2.cmul K L) := by
  intro a y y''
  funext n
  rw [cmul_apply hK hL, ← (Equiv.addRight a).tsum_eq]
  simp only [Equiv.coe_addRight]
  have e1 : ∀ v, tprod (fun m => K m (y + a) (v + a)) (fun m => L m (v + a) (y'' + a)) n =
      texp (mr a y y'' : ℂ) A (tprod (fun m => K m y v) (fun m => L m v y'')) n :=
    fun v => congrFun (term_mag hIK hMK hML a y v y'') n
  simp_rw [e1]
  rw [texp_tsum _ A _ (fun m => summable_tprod hK hL y y'' m)]
  congr 1
  funext m
  rw [cmul_apply hK hL]

theorem isCovC_cmul {K : TKernelC ι ι'} {L : TKernelC ι' ι''} {Kz : Pt ℤ → Fin 3 → Matrix ι ι' ℂ}
    {Lz : Pt ℤ → Fin 3 → Matrix ι' ι'' ℂ} (hK : IsCovC A A' K Kz) (hL : IsCovC A' A'' L Lz) :
    IsCovC A A'' (M2.cmul K L) (kz0 A (M2.cmul K L)) :=
  isCovC_of_mag (KBt_cmul hK.kbt hL.kbt) (intw_cmul hK.kbt hL.kbt hK.intw hL.intw)
    (magInv_cmul hK.kbt hL.kbt hK.intw hK.magInv hL.magInv)

/-- The coefficients of a product (11:151). -/
theorem kz0_cmul {K : TKernelC ι ι'} {L : TKernelC ι' ι''} {Kz : Pt ℤ → Fin 3 → Matrix ι ι' ℂ}
    {Lz : Pt ℤ → Fin 3 → Matrix ι' ι'' ℂ} (hK : IsCovC A A' K Kz) (hL : IsCovC A' A'' L Lz)
    (z : Pt ℤ) (n : Fin 3) :
    kz0 A (M2.cmul K L) z n = ∑' u, texp (sr u (z - u) : ℂ) A (tprod (Kz u) (Lz (z - u))) n := by
  unfold kz0
  have e : (fun m => M2.cmul K L m 0 z) = fun m => ∑' u, tprod (fun m => K m 0 u) (fun m => L m u z) m := by
    funext m; exact cmul_apply hK.kbt hL.kbt m 0 z
  rw [e, ← texp_tsum _ A _ (fun m => summable_tprod hK.kbt hL.kbt 0 z m)]
  refine tsum_congr fun u => ?_
  rw [term_cov hK hL, texp_texp, sub_zero]
  congr 2
  simp only [sr, YMFlow.Lib.OneStep.wr, hz2, Pi.sub_apply, Pi.zero_apply, Int.cast_sub, Int.cast_zero]
  push_cast; ring

/-- The diagonal of a product (11:153: at `z = 0` the exponentials cancel). -/
theorem cmul_diag {K : TKernelC ι ι'} {L : TKernelC ι' ι''} {Kz : Pt ℤ → Fin 3 → Matrix ι ι' ℂ}
    {Lz : Pt ℤ → Fin 3 → Matrix ι' ι'' ℂ} (hK : IsCovC A A' K Kz) (hL : IsCovC A' A'' L Lz)
    (n : Fin 3) : M2.cmul K L n 0 0 = ∑' u, tprod (Kz u) (Lz (-u)) n := by
  rw [cmul_apply hK.kbt hL.kbt]
  refine tsum_congr fun u => ?_
  rw [term_cov hK hL, sub_zero, zero_sub]
  have e : YMFlow.Lib.OneStep.wr 0 u + YMFlow.Lib.OneStep.wr u (-u) = 0 := by
    simp only [YMFlow.Lib.OneStep.wr, Pi.neg_apply, Pi.zero_apply, Int.cast_neg, Int.cast_zero]; ring
  rw [e, Complex.ofReal_zero, texp_zero]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {ι ι' ι'' κ : Type}

theorem toC_comp [Fintype ι'] {K : KernelM ι ι'} {L : KernelM ι' ι''} (hK : KB K.toC) (hL : KB L.toC) :
    (K.comp L).toC = (K.toC).comp (L.toC) := by
  funext y y''
  ext i k
  have hs : Summable fun u => K y u * L u y'' := by
    refine summable_of_cC ?_
    have := comp_summable_mat hK hL y y''
    simpa [cC_mul, KernelM.toC] using this
  rw [comp_apply hK hL]
  simp only [KernelM.toC, KernelM.comp, Matrix.map_apply]
  rw [mat_tsum_apply_real hs, Complex.ofReal_tsum]
  refine tsum_congr fun u => ?_
  simp [Matrix.mul_apply]

theorem toC_mul [Fintype ι'] {O : TKernel ι ι'} {O' : TKernel ι' ι''} (hO : KBt O.toC) (hO' : KBt O'.toC) :
    (O.mul O').toC = M2.cmul O.toC O'.toC := by
  funext n y y''
  simp only [TKernel.toC, TKernel.mul, M2.cmul, KernelM.toC]
  ext i k
  simp only [Matrix.map_apply, Matrix.sum_apply]
  push_cast
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · have := congrFun (congrFun (toC_comp (hO a) (hO' b)) y) y''
    have := congrFun (congrFun this i) k
    simpa [KernelM.toC] using this
  · simp

end YMFlow.Lib.Misc
