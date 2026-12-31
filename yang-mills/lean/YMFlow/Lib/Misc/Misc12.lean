module

public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.Data.Set.Finite.List
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Laws
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Gaussian.Gaussian05
public import YMFlow.Lib.Haar.Haar02
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc13

/-!
# YMFlow.Lib.Misc.Misc12

Library subject `Misc`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.Covariant.Prod`
- `YMFlow.M2.Proofs.FieldDensity.Gauge`
- `YMFlow.M2.Proofs.ThirdStep.Dom`
- `YMFlow.M2.Proofs.Actions.Lin`
- `YMFlow.M2.Proofs.Covariant.Real`
- `YMFlow.M2.Proofs.HSForm.Conv`
- `YMFlow.M2.Proofs.ScalingAll.Part4`
- `YMFlow.M2.Proofs.Covariant.Symbol`
- `YMFlow.M2.Proofs.KmAll.Rate`
- `YMFlow.M2.Proofs.Covariant.Moyal`
- `YMFlow.M2.Proofs.Covariant.Smooth`
- `YMFlow.M2.Proofs.GraphsTorus.Compare`
- `YMFlow.M2.Proofs.HSForm.Lap`
- `YMFlow.M2.Proofs.Smoothing.Assemble`
- `YMFlow.M2.Proofs.TreePolyN.Norm`
- `YMFlow.M2.Proofs.Covariant.Holo`
- `YMFlow.M2.Proofs.GraphsTorus.Inputs`
- `YMFlow.M2.Proofs.Laplace.Est`
- `YMFlow.M2.Proofs.ScalingAll.FormPull`
- `YMFlow.M2.Proofs.Vertices.Y0`
- `YMFlow.M2.Proofs.Covariant.Part0`
- `YMFlow.M2.Proofs.GraphsTorus.Final`
- `YMFlow.M2.Proofs.HSForm.Proj`
- `YMFlow.M2.Proofs.PertStep.Lin`
- `YMFlow.M2.Proofs.ThirdGauge.Growth`
- `YMFlow.M2.Proofs.Covariant.Decay`
- `YMFlow.M2.Proofs.Covariant.Part2`
- `YMFlow.M2.Proofs.FormalZ.Bound2`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open YMFlow
variable {ι ι' ι'' κ : Type}

theorem tsum_ite3 {α : Type} {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [T2Space X] (p : Fin 3 → Fin 3 → Prop) [∀ a b, Decidable (p a b)] (f : Fin 3 → Fin 3 → α → X)
    (hf : ∀ a b, Summable (f a b)) :
    ∑' u, ∑ a, ∑ b, (if p a b then f a b u else 0) = ∑ a, ∑ b, if p a b then ∑' u, f a b u else 0 := by
  have hs : ∀ a b, Summable fun u => if p a b then f a b u else 0 := by
    intro a b; split_ifs
    · exact hf a b
    · exact summable_zero
  rw [Summable.tsum_finsetSum fun a _ => summable_sum fun b _ => hs a b]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Summable.tsum_finsetSum fun b _ => hs a b]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rfl
  · exact tsum_zero

theorem KB_zero : KB (0 : KernelC ι ι') :=
  ⟨1, 0, 0, one_pos, le_rfl, fun y y' i j => by simp⟩

theorem KB_smul {K : KernelC ι ι'} (c : ℂ) (hK : KB K) : KB (c • K) := by
  obtain ⟨m, C, p, hm, hC, h⟩ := hK
  refine ⟨m, ‖c‖ * C, p, hm, by positivity, fun y y' i j => ?_⟩
  simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, norm_mul]
  calc ‖c‖ * ‖K y y' i j‖ ≤ ‖c‖ * (C * (1 + (pdist y 0 : ℝ)) ^ p * Real.exp (-(m * pdist y y'))) :=
        mul_le_mul_of_nonneg_left (h y y' i j) (norm_nonneg _)
    _ = _ := by ring

theorem KB_neg {K : KernelC ι ι'} (hK : KB K) : KB (-K) := by
  have := KB_smul (-1) hK
  simpa using this

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {ι ι' ι'' κ : Type}
variable [Fintype ι] [Fintype ι'] [Fintype ι''] {A : Matrix ι ι ℂ} {A' : Matrix ι' ι' ℂ}
  {A'' : Matrix ι'' ι'' ℂ}

omit [Fintype ι''] in
theorem term_mag {K : TKernelC ι ι'} {L : TKernelC ι' ι''} (hIK : Intw A A' K) (hMK : MagInv A K)
    (hML : MagInv A' L) (a y v y'' : Pt ℤ) :
    tprod (fun m => K m (y + a) (v + a)) (fun m => L m (v + a) (y'' + a)) =
      texp (mr a y y'' : ℂ) A (tprod (fun m => K m y v) (fun m => L m v y'')) := by
  rw [hMK a y v, hML a v y'', tprod_texp_left,
    tprod_texp_right _ A A' _ (fun m => (hIK m y v).symm), texp_texp]
  congr 1
  simp only [mr]; push_cast; ring

/-- The exponent `s(z,z') = (z₀z'₁ - z₁z'₀)/2`. -/
def sr (z z' : Pt ℤ) : ℝ := ((z 0 : ℝ) * (z' 1 : ℝ) - (z 1 : ℝ) * (z' 0 : ℝ)) / 2

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Filter Topology
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

/-- The restriction of a field to the links of `T`. -/
def rT (T : Finset (Link ℤ)) (v : Field ℤ (Lie N)) : T → Lie N := fun y => v y

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}

/-- A realization of `Z_m` with the variances at most `CF`. -/
def Setup {ε : ℝ} (K : Construction N ε) (CF : ℝ) : Prop :=
  ∀ m : ℕ, ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P : Measure Ω₀) (Z : Ω₀ → Field ℤ (Lie N)),
    IsProbabilityMeasure P ∧ IsCentredGaussianField P Z (scalarCov (Gseq K.params m)) ∧
    (∀ (f : Link ℤ) (a : LieIdx N), scalarCov (Gseq K.params m) (f, a) (f, a) ≤ CF)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}
variable {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
  {Z : Ω₀ → Field ℤ (Lie N)} {Γ : Kern} {β : ℝ} (R : WeaklyLocal N β) {c C : ℝ}

/-- `E[X] ≤ E[X²]^{1/2}` on a probability space. -/
theorem lintegral_le_sqrt {g : Ω₀ → ℝ≥0∞} (hg : AEMeasurable g P) :
    ∫⁻ ω, g ω ∂P ≤ (∫⁻ ω, g ω ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two hg
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simpa [ENNReal.rpow_two] using h

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- A smaller rate and larger constants. -/
def lowerLT (W : LocalTerms N c Cj) {c' : ℝ} (Cj' : ℕ → ℝ) (hc' : 0 < c') (hle : c' ≤ c)
    (h : ∀ j, Cj j ≤ Cj' j) : LocalTerms N c' Cj' where
  c_pos := hc'
  a := W.a
  dep := W.dep
  smooth := W.smooth
  gauge := W.gauge
  summable j := by
    refine le_trans ?_ ((W.summable j).trans (ENNReal.ofReal_le_ofReal (h j)))
    exact ENNReal.tsum_le_tsum fun X => by gcongr

theorem isSymm_sub {l : ℕ} {F G : Form N l} (hF : F.IsSymm) (hG : G.IsSymm) : (F - G).IsSymm :=
  fun σ es X => by
    simp only [Pi.sub_apply, sub_apply, hF σ es X, hG σ es X]

theorem transInv_sub {l : ℕ} {F G : Form N l} (hF : F.TransInv) (hG : G.TransInv) :
    (F - G).TransInv := fun x es => by
  simp only [Pi.sub_apply, hF x es, hG x es]

theorem symInv_sub {l : ℕ} {F G : Form N l} (hF : F.SymInv) (hG : G.SymInv) : (F - G).SymInv :=
  fun σ => by
    have e : Form.pull σ (F - G) = Form.pull σ F - Form.pull σ G := by
      funext es
      simp only [Form.pull, Pi.sub_apply, smul_sub]
    rw [e, hF σ, hG σ]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {ι ι' ι'' κ : Type}

theorem norm_toC (K : KernelM ι ι') (y y' : Pt ℤ) (i : ι) (j : ι') :
    ‖K.toC y y' i j‖ = |K y y' i j| := by
  simp [KernelM.toC, Complex.norm_real]

theorem isKernel_iff (K : KernelM ι ι') : K.IsKernel ↔ M2.IsKernelC K.toC := by
  unfold KernelM.IsKernel M2.IsKernelC
  simp only [norm_toC]

theorem mat_tsum_apply_real {α : Type} {f : α → Matrix ι ι' ℝ} (hf : Summable f) (i : ι) (j : ι') :
    (∑' a, f a) i j = ∑' a, f a i j := by
  have hf' : Summable fun a => (f a : ι → ι' → ℝ) := hf
  have e1 : (∑' a, f a) i = ∑' a, (f a : ι → ι' → ℝ) i := tsum_apply hf'
  rw [e1, tsum_apply (Pi.summable.1 hf' i)]

theorem summable_of_cC {α : Type} {f : α → Matrix ι ι' ℝ} (h : Summable fun a => cC (f a)) :
    Summable f := by
  refine Pi.summable.2 fun i => Pi.summable.2 fun j => ?_
  have h1 : Summable fun a => (cC (f a) : ι → ι' → ℂ) := h
  have h2 := Pi.summable.1 (Pi.summable.1 h1 i) j
  exact Complex.summable_ofReal.1 (by simpa using h2)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {ι ι' ι'' κ : Type}
variable [Fintype ι] [Fintype ι'] [Fintype ι'']

omit [Fintype ι] in
theorem cC_mul_right (M : Matrix ι ι' ℂ) (A : Matrix ι' ι' ℝ) : cre (M * cC A) = cre M * A := by
  ext i j; simp [Matrix.mul_apply, Complex.re_sum]

omit [Fintype ι] in
theorem cim_mul_right (M : Matrix ι ι' ℂ) (A : Matrix ι' ι' ℝ) : cim (M * cC A) = cim M * A := by
  ext i j; simp [Matrix.mul_apply, Complex.im_sum]

omit [Fintype ι] [Fintype ι'] in
theorem cC_injective : Function.Injective (cC : Matrix ι ι' ℝ → Matrix ι ι' ℂ) := by
  intro M N h; ext i j
  have := congrFun (congrFun h i) j
  simpa using this

omit [Fintype ι] [Fintype ι'] in
theorem re_toC (O : TKernel ι ι') : O.toC.re = O := by
  funext n y y'; ext i j; simp [TKernelC.re, TKernel.toC, KernelM.toC]

/-- The adjoint `K*(y,y') = K(y',y)ᵀ` of a complex `t`-kernel (transpose, not conjugate). -/
def adjC (K : TKernelC ι ι') : TKernelC ι' ι := fun n y y' => (K n y' y).transpose

omit [Fintype ι] [Fintype ι'] in
theorem toC_adj (O : TKernel ι ι') : O.adj.toC = adjC O.toC := by
  funext n y y'; ext i j; simp [TKernel.adj, adjC, TKernel.toC, KernelM.toC]

theorem texp_transpose (x : ℂ) {A : Matrix ι ι ℂ} {A' : Matrix ι' ι' ℂ} (hA : A.transpose = -A)
    (hA' : A'.transpose = -A') (P : Fin 3 → Matrix ι ι' ℂ) (hP : ∀ m, A * P m = P m * A') :
    (fun n => (texp x A P n).transpose) = texp (-x) A' (fun m => (P m).transpose) := by
  have h1 : ∀ m, (P m).transpose * A = A' * (P m).transpose := by
    intro m
    have := congrArg Matrix.transpose (hP m)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hA, hA', Matrix.mul_neg, Matrix.neg_mul] at this
    exact neg_injective this
  have h2 : ∀ m, (A * P m).transpose = -(A' * (P m).transpose) := by
    intro m; rw [Matrix.transpose_mul, hA, Matrix.mul_neg, h1]
  have h3 : ∀ m, (A * (A * P m)).transpose = A' * (A' * (P m).transpose) := by
    intro m
    rw [Matrix.transpose_mul, hA, h2, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc, h1]
  refine fin3_ext ?_ ?_ ?_ <;>
    simp only [texp_0, texp_1, texp_2, Matrix.transpose_add, Matrix.transpose_smul, h2, h3] <;> module

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped Matrix.Norms.Frobenius Topology ENNReal
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι]

theorem tendsto_integral_L2 {E : Type*} [NormedAddCommGroup E] (μ : Measure (ι → SU N))
    [IsProbabilityMeasure μ] (T : (ι → SU N) → E → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hlin : ∀ U x y, T U x - T U y = T U (x - y)) (hbd : ∀ U x, |T U x| ≤ C * ‖x‖)
    (hTc : Continuous (fun p : (ι → SU N) × E => T p.1 p.2))
    {fs : ℕ → (ι → SU N) → E} {f : (ι → SU N) → E} (hfs : ∀ n, AEStronglyMeasurable (fs n) μ)
    (hf : MemLp f 2 μ) (h : Tendsto (fun n => eLpNorm (fs n - f) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ U, T U (fs n U) ∂μ) atTop (𝓝 (∫ U, T U (f U) ∂μ)) := by
  have hTm : ∀ {g : (ι → SU N) → E}, AEStronglyMeasurable g μ →
      AEStronglyMeasurable (fun U => T U (g U)) μ := fun hg =>
    hTc.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk hg)
  have hint : ∀ {g : (ι → SU N) → E}, MemLp g 2 μ → Integrable (fun U => T U (g U)) μ := by
    intro g hg
    have hg1 : Integrable g μ := hg.integrable one_le_two
    refine Integrable.mono' (hg1.norm.const_mul C) (hTm hg.1) (Eventually.of_forall fun U => ?_)
    simpa [Real.norm_eq_abs] using hbd U (g U)
  have hev : ∀ᶠ n in atTop, eLpNorm (fs n - f) 2 μ < ⊤ :=
    h.eventually (gt_mem_nhds (by simp))
  refine tendsto_integral_of_L1 _ (hTm hf.1) ?_ ?_
  · filter_upwards [hev] with n hn
    have hm : MemLp (fs n - f) 2 μ := ⟨(hfs n).sub hf.1, hn⟩
    have : fs n = (fs n - f) + f := by abel
    rw [this]
    exact hint (hm.add hf)
  · have hb : ∀ n, ∫⁻ U, ‖T U (fs n U) - T U (f U)‖ₑ ∂μ ≤
        ENNReal.ofReal C * eLpNorm (fs n - f) 2 μ := by
      intro n
      calc ∫⁻ U, ‖T U (fs n U) - T U (f U)‖ₑ ∂μ ≤ ∫⁻ U, ENNReal.ofReal C * ‖(fs n - f) U‖ₑ ∂μ := by
            refine lintegral_mono fun U => ?_
            rw [hlin, Pi.sub_apply, ← ofReal_norm, ← ofReal_norm,
              ← ENNReal.ofReal_mul hC]
            exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hbd U _)
        _ = ENNReal.ofReal C * eLpNorm (fs n - f) 1 μ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, eLpNorm_one_eq_lintegral_enorm]
        _ ≤ ENNReal.ofReal C * eLpNorm (fs n - f) 2 μ := by
            gcongr
            exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two ((hfs n).sub hf.1)
    have h0 : Tendsto (fun n => ENNReal.ofReal C * eLpNorm (fs n - f) 2 μ) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) h (Or.inr ENNReal.ofReal_ne_top)
      rwa [mul_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ => zero_le) hb

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal
open YMFlow
attribute [local instance] YMFlow.Lib.Resolvent.normSMulCML

/-- `Π_t (if t = s then X else Y) = X Y^{l-1}`. -/
theorem prod_ite_slot {l : ℕ} (s : Fin l) (X Y : ℝ≥0∞) :
    ∏ t, (if t = s then X else Y) = X * Y ^ (l - 1) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s), if_pos rfl]
  congr 1
  rw [Finset.prod_congr rfl (fun t ht => if_neg (Finset.ne_of_mem_erase ht)), Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' κ : Type}

/-- The weighted sequence `z_j a_z`. -/
def wt (j : Dir) (a : Pt ℤ → Matrix ι ι' ℂ) : Pt ℤ → Matrix ι ι' ℂ := fun z => ((z j : ℝ) : ℂ) • a z

/-- The convolution `Σ_u a_u b_{z-u}`. -/
def conv [Fintype ι'] (a : Pt ℤ → Matrix ι ι' ℂ) (b : Pt ℤ → Matrix ι' ι'' ℂ) : Pt ℤ → Matrix ι ι'' ℂ :=
  fun z => ∑' u, a u * b (z - u)

/-- The reindexing `(z,u) ↦ (u, z-u)`. -/
def eShear : Pt ℤ × Pt ℤ ≃ Pt ℤ × Pt ℤ :=
  (Equiv.prodComm _ _).trans ((Equiv.refl _).prodShear fun u => Equiv.subRight u)

theorem eShear_apply (z u : Pt ℤ) : eShear (z, u) = (u, z - u) := rfl

theorem kdot_shift (k : Dir → ℝ) (j : Dir) (s : ℝ) (z : Pt ℤ) :
    kdot (k + s • Pi.single j 1) z = kdot k z + s * (z j : ℝ) := by
  unfold kdot
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem ewave_shift (k : Dir → ℝ) (j : Dir) (s : ℝ) (z : Pt ℤ) :
    ewave (k + s • Pi.single j 1) z = ewave k z * Complex.exp (((s * (z j : ℝ) : ℝ) : ℂ) * I) := by
  unfold ewave
  rw [kdot_shift, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem hasDerivAt_wave (k : Dir → ℝ) (j : Dir) (z : Pt ℤ) (c : ℂ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => c * ewave (k + s • Pi.single j 1) z)
      (c * ewave (k + s • Pi.single j 1) z * (((z j : ℝ) : ℂ) * I)) s := by
  have e : (fun s : ℝ => c * ewave (k + s • Pi.single j 1) z) =
      fun s => c * ewave k z * Complex.exp (((s * (z j : ℝ) : ℝ) : ℂ) * I) := by
    funext s; rw [ewave_shift]; ring
  have h1 : HasDerivAt (fun s : ℝ => (((s * (z j : ℝ) : ℝ) : ℂ) * I)) (((z j : ℝ) : ℂ) * I) s := by
    have := ((hasDerivAt_id s).mul_const (z j : ℝ)).ofReal_comp
    simpa using this.mul_const I
  have h2 := (h1.cexp).const_mul (c * ewave k z)
  rw [e, ewave_shift]
  exact h2.congr_deriv (by ring)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder ENNReal

theorem transInv_sub_KmAll {X Y : Kern} (hX : X.TransInv) (hY : Y.TransInv) : (X - Y).TransInv :=
  fun v e e' => by simp only [Pi.sub_apply, hX v e e', hY v e e']

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' : Type}

theorem wt_smul (j : Dir) (c : ℂ) (a : Pt ℤ → Matrix ι ι' ℂ) : wt j (c • a) = c • wt j a := by
  funext z; simp only [wt, Pi.smul_apply, smul_smul, mul_comm]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' : Type}
variable [Fintype ι] [Fintype ι'] {A : Matrix ι ι ℂ}

theorem expand0 (P : Fin 3 → Matrix ι ι' ℂ) (Q : Fin 3 → Matrix ι' ι'' ℂ) (u v : Pt ℤ) :
    texp (sr u v : ℂ) A (tprod P Q) 0 = (1 : ℂ) • (P 0 * Q 0) := by
  rw [one_smul]; rfl

theorem expand1 (P : Fin 3 → Matrix ι ι' ℂ) (Q : Fin 3 → Matrix ι' ι'' ℂ) (u v : Pt ℤ) :
    texp (sr u v : ℂ) A (tprod P Q) 1 = (1 : ℂ) • (P 0 * Q 1) + ((1 : ℂ) • (P 1 * Q 0) +
      ((1 / 2 : ℂ) • ((A * (((u 0 : ℝ) : ℂ) • P 0)) * (((v 1 : ℝ) : ℂ) • Q 0)) +
        (-(1 / 2) : ℂ) • ((A * (((u 1 : ℝ) : ℂ) • P 0)) * (((v 0 : ℝ) : ℂ) • Q 0)))) := by
  rw [texp_1, tprod_0, tprod_1]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, sr]
  push_cast
  module

theorem expand2 (P : Fin 3 → Matrix ι ι' ℂ) (Q : Fin 3 → Matrix ι' ι'' ℂ) (u v : Pt ℤ) :
    texp (sr u v : ℂ) A (tprod P Q) 2 = (1 : ℂ) • (P 0 * Q 2) + ((1 : ℂ) • (P 1 * Q 1) +
      ((1 : ℂ) • (P 2 * Q 0) +
      ((1 / 2 : ℂ) • ((A * (((u 0 : ℝ) : ℂ) • P 0)) * (((v 1 : ℝ) : ℂ) • Q 1)) +
      ((-(1 / 2) : ℂ) • ((A * (((u 1 : ℝ) : ℂ) • P 0)) * (((v 0 : ℝ) : ℂ) • Q 1)) +
      ((1 / 2 : ℂ) • ((A * (((u 0 : ℝ) : ℂ) • P 1)) * (((v 1 : ℝ) : ℂ) • Q 0)) +
      ((-(1 / 2) : ℂ) • ((A * (((u 1 : ℝ) : ℂ) • P 1)) * (((v 0 : ℝ) : ℂ) • Q 0)) +
      ((1 / 8 : ℂ) • ((A * (A * (((u 0 : ℝ) : ℂ) • ((u 0 : ℝ) : ℂ) • P 0))) *
          (((v 1 : ℝ) : ℂ) • ((v 1 : ℝ) : ℂ) • Q 0)) +
      ((1 / 8 : ℂ) • ((A * (A * (((u 1 : ℝ) : ℂ) • ((u 1 : ℝ) : ℂ) • P 0))) *
          (((v 0 : ℝ) : ℂ) • ((v 0 : ℝ) : ℂ) • Q 0)) +
      (-(1 / 4) : ℂ) • ((A * (A * (((u 1 : ℝ) : ℂ) • ((u 0 : ℝ) : ℂ) • P 0))) *
          (((v 1 : ℝ) : ℂ) • ((v 0 : ℝ) : ℂ) • Q 0)))))))))) := by
  rw [texp_2, tprod_0, tprod_1, tprod_2]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, Matrix.mul_add, sr]
  push_cast
  module

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' : Type}

/-- The coordinate `k ↦ k_j` as a complex-valued linear map. -/
def projC (j : Dir) : (Dir → ℝ) →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)

/-- The derivative of the exponent `k ↦ i k·z`. -/
def mz (z : Pt ℤ) : (Dir → ℝ) →L[ℝ] ℂ := ∑ j, (((z j : ℝ) : ℂ) * I) • projC j

theorem mz_apply (z : Pt ℤ) (x : Dir → ℝ) : mz z x = (kdot x z : ℂ) * I := by
  simp only [mz, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, projC, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, smul_eq_mul, kdot]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem norm_mz_le (z : Pt ℤ) : ‖mz z‖ ≤ ∑ j, |(z j : ℝ)| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [mz_apply, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, kdot,
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, mul_comm]
  gcongr
  exact (Real.norm_eq_abs (v j)).symm.le.trans (norm_le_pi_norm v j)

theorem hasFDerivAt_ewave (x : Dir → ℝ) (z : Pt ℤ) :
    HasFDerivAt (fun x => ewave x z) (ewave x z • mz z) x := by
  have e : (fun x => ewave x z) = fun x => Complex.exp (mz z x) := by
    funext x; rw [mz_apply]; rfl
  rw [e]
  exact ((mz z).hasFDerivAt (x := x)).cexp.congr_fderiv (by rw [mz_apply]; rfl)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}
variable {c₀ C₀ r g gE m : ℝ} {Γ J : Link ℤ → Link ℤ → ℝ} {ΓT : Link (Torus Lf) → Link (Torus Lf) → ℝ}
  {JT : Link (Torus Lf) → Link (Torus Lc) → ℝ}

theorem abs_le_of_enorm_le {x β : ℝ} (hβ : 0 ≤ β) (h : ‖x‖ₑ ≤ ENNReal.ofReal β) : |x| ≤ β := by
  rw [Real.enorm_eq_ofReal_abs] at h
  exact (ENNReal.ofReal_le_ofReal_iff hβ).1 h

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {ν : Measure (ι → SU N)} [IsFiniteMeasure ν]

omit [DecidableEq ι] in
theorem inner_toLp_cont {f : (ι → SU N) → ℝ} (hf : MemLp f 2 ν) (p : C(ι → SU N, ℝ)) :
    ⟪hf.toLp f, ContinuousMap.toLp (E := ℝ) 2 ν ℝ p⟫ = ∫ U, f U * p U ∂ν := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (μ := ν) p]
    with U h1 h2
  simp only [h1, RCLike.inner_apply, conj_trivial]
  rw [h2, mul_comm]

omit [Fintype ι] [DecidableEq ι] [IsFiniteMeasure ν] in
theorem norm_sq_toLp {f : (ι → SU N) → ℝ} (hf : MemLp f 2 ν) :
    ‖hf.toLp f‖ ^ 2 = ∫ U, f U ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with U h1
  simp only [h1, RCLike.inner_apply, conj_trivial]
  ring

omit [DecidableEq ι] in
theorem norm_sq_toLp_cont (p : C(ι → SU N, ℝ)) :
    ‖ContinuousMap.toLp (E := ℝ) 2 ν ℝ p‖ ^ 2 = ∫ U, p U ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (μ := ν) p] with U h1
  simp only [RCLike.inner_apply, conj_trivial]
  rw [h1]
  ring

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}

theorem coefRowNorm_mono {l' : ℕ} (d : (Fin (l' + 1) → Link ℤ) → (Fin (l' + 1) → Lie N) → ℝ)
    (e : Link ℤ) {D D' : ℝ} (h : D ≤ D') : YMFlow.M2.coefRowNorm d e D ≤ YMFlow.M2.coefRowNorm d e D' :=
  ENNReal.tsum_le_tsum fun _ => mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (Nat.cast_nonneg _)) h)) _

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Finset
open scoped ENNReal Matrix.Norms.Frobenius
variable {N : ℕ}

theorem toForm_basis {m : ℕ} (K : CKern (Link ℤ) N m) (es : Fin m → Link ℤ) (α : Fin m → LieIdx N) :
    CKern.toForm K es (fun i => lieBasis N (α i)) = K (fun i => (es i, α i)) := by
  classical
  simp only [CKern.toForm, _root_.sum_apply, _root_.smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, innerSL_apply_apply, OrthonormalBasis.inner_eq_ite,
    smul_eq_mul]
  rw [Finset.sum_eq_single α]
  · simp
  · intro β _ hβ
    obtain ⟨i, hi⟩ : ∃ i, β i ≠ α i := by
      by_contra hc
      push Not at hc
      exact hβ (funext hc)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ α) h

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' : Type}

/-- The exponent `k ↦ i k·z` on complex momenta. -/
def nz (z : Pt ℤ) : (Dir → ℂ) →L[ℂ] ℂ := ∑ j, (((z j : ℝ) : ℂ) * I) • ContinuousLinearMap.proj j

theorem nz_apply (z : Pt ℤ) (k : Dir → ℂ) : nz z k = ∑ j, ((z j : ℝ) : ℂ) * I * k j := by
  simp only [nz, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]

theorem nz_realK (z : Pt ℤ) (x : Dir → ℝ) : nz z (realK x) = (kdot x z : ℂ) * I := by
  rw [nz_apply, kdot]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [realK]
  ring

theorem zero_mem_stripS {s : ℝ} (hs : 0 < s) : (0 : Dir → ℂ) ∈ stripS s := fun α => by simpa using hs

theorem realK_ewave (x : Dir → ℝ) (z : Pt ℤ) : Complex.exp (nz z (realK x)) = ewave x z := by
  rw [nz_realK]; rfl

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ}

theorem coordZ_toForm {m : ℕ} (F : CKern (Link ℤ) N m) : Form.coordZ (CKern.toForm F) = F := by
  funext s
  exact toForm_basis F (fun i => (s i).1) (fun i => (s i).2)

theorem norm_toForm_le {m : ℕ} (F : CKern (Link ℤ) N m) (es : Fin m → Link ℤ) :
    ‖CKern.toForm F es‖ ≤ ∑ α : Fin m → LieIdx N, |F (fun i => (es i, α i))| := by
  unfold CKern.toForm
  refine le_trans (norm_sum_le (E := ContinuousMultilinearMap ℝ (fun _ : Fin m => Lie N) ℝ) _ _)
    (Finset.sum_le_sum fun α _ => ?_)
  refine (norm_smul_le (α := ℝ) (β := ContinuousMultilinearMap ℝ (fun _ : Fin m => Lie N) ℝ) _ _).trans ?_
  rw [Real.norm_eq_abs]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (le_of_eq ?_)
  simp only [innerSL_apply_norm, OrthonormalBasis.norm_eq_one, Finset.prod_const_one, mul_one]
  exact ContinuousMultilinearMap.norm_mkPiAlgebra

theorem toForm_sub {m : ℕ} (F G : CKern (Link ℤ) N m) (es : Fin m → Link ℤ) :
    CKern.toForm F es - CKern.toForm G es = CKern.toForm (fun s => F s - G s) es := by
  unfold CKern.toForm
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  exact (sub_smul _ _ _).symm

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory Set
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The algebra of the coercivity bound. -/
theorem coer_alg {c₁ C σ S δ : ℝ} (hc₁ : 0 < c₁) (hδ : 0 < δ) (hS : δ ^ 2 ≤ S) (hσ : 0 ≤ σ)
    (hσb : |C| * σ ≤ c₁ * δ / 2) : c₁ * δ ^ 2 / 2 ≤ c₁ * S - C * σ * Real.sqrt S := by
  have hS0 : 0 ≤ S := le_trans (by positivity) hS
  have hsq : δ ≤ Real.sqrt S := Real.le_sqrt_of_sq_le hS
  have hss : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0
  have h1 : C * σ * Real.sqrt S ≤ |C| * σ * Real.sqrt S :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hσ) (Real.sqrt_nonneg S)
  have h2 : |C| * σ * Real.sqrt S ≤ c₁ * δ / 2 * Real.sqrt S :=
    mul_le_mul_of_nonneg_right hσb (Real.sqrt_nonneg S)
  have h3 : c₁ * δ / 2 * Real.sqrt S ≤ c₁ / 2 * S := by
    have := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg S)
    have hc : 0 ≤ c₁ / 2 := by positivity
    calc c₁ * δ / 2 * Real.sqrt S = c₁ / 2 * (δ * Real.sqrt S) := by ring
      _ ≤ c₁ / 2 * (Real.sqrt S * Real.sqrt S) := mul_le_mul_of_nonneg_left this hc
      _ = c₁ / 2 * S := by rw [hss]
  nlinarith

/-- `β^{-1/2} r ≤ σ₀` for large `β`. -/
theorem exists_beta_s {σ₀ : ℝ} (r : ℝ) (hσ₀ : 0 < σ₀) :
    ∃ β₁ : ℝ, 0 < β₁ ∧ ∀ β : ℝ, β₁ ≤ β → β ^ (-(1 : ℝ) / 2) * r ≤ σ₀ := by
  refine ⟨(r / σ₀) ^ 2 + 1, by positivity, fun β hβ => ?_⟩
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hs : β ^ (-(1 : ℝ) / 2) = (Real.sqrt β)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hβ0.le, neg_div]
  have hsq : r / σ₀ ≤ Real.sqrt β := Real.le_sqrt_of_sq_le (by linarith)
  have hpos : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ0
  rw [hs, inv_mul_le_iff₀ hpos]
  rw [div_le_iff₀ hσ₀] at hsq
  linarith

/-- The terms `Σ_{h ≥ 1} β^{1-h} W_h` are bounded for `β ≥ 1`. -/
theorem abs_wsum_le {q : ℕ} (w : Fin (q + 1) → ℝ) {β : ℝ} (hβ : 1 ≤ β) (Mh : Fin (q + 1) → ℝ)
    (hM : ∀ h, |w h| ≤ Mh h) :
    |∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ)), β ^ ((1 : ℝ) - h) * w h| ≤
      ∑ h, Mh h := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hM0 : ∀ h, 0 ≤ Mh h := fun h => (abs_nonneg _).trans (hM h)
  refine (Finset.sum_le_sum fun h hh => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun h _ _ => hM0 h)
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast (Finset.mem_filter.1 hh).2
  have hb : |β ^ ((1 : ℝ) - h)| ≤ 1 := by
    rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hβ (by linarith)
  rw [abs_mul]
  calc |β ^ ((1 : ℝ) - h)| * |w h| ≤ 1 * Mh h :=
        mul_le_mul hb (hM h) (abs_nonneg _) zero_le_one
    _ = Mh h := one_mul _

theorem exp_upper {β Φ S a M : ℝ} (hβ : 0 ≤ β) (hΦ : a ≤ Φ) (hS : |S| ≤ M) :
    Real.exp (-(β * Φ) - S) ≤ Real.exp (-(β * a) + M) := by
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left hΦ hβ
  have := neg_abs_le S
  linarith

theorem exp_lower {β Φ S a M : ℝ} (hβ : 0 ≤ β) (hΦ : Φ ≤ a) (hS : |S| ≤ M) :
    Real.exp (-(β * a) - M) ≤ Real.exp (-(β * Φ) - S) := by
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left hΦ hβ
  have := le_abs_self S
  linarith

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
attribute [local instance] YMFlow.Lib.Resolvent.normSMulCML
variable {N : ℕ}

theorem fin2_eta {α : Type} (es : Fin 2 → α) : es = ![es 0, es 1] := by
  funext i; fin_cases i <;> rfl

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow YMFlow.M2 Matrix
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {Lc Lf : ℕ+}

theorem parseval (X Y : Lie N) :
    ∑ α, inner ℝ (lieBasis N α) X * inner ℝ (lieBasis N α) Y = inner ℝ X Y := by
  rw [← (lieBasis N).sum_inner_mul_inner X Y]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [real_inner_comm X]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' κ : Type}
variable [Fintype ι']

theorem cmul_0 (K : TKernelC ι ι') (L : TKernelC ι' ι'') : M2.cmul K L 0 = (K 0).comp (L 0) := by
  funext y y''; simp [M2.cmul, Fin.sum_univ_three]

theorem cmul_1 (K : TKernelC ι ι') (L : TKernelC ι' ι'') :
    M2.cmul K L 1 = (K 0).comp (L 1) + (K 1).comp (L 0) := by
  funext y y''; simp [M2.cmul, Fin.sum_univ_three]

theorem cmul_2 (K : TKernelC ι ι') (L : TKernelC ι' ι'') :
    M2.cmul K L 2 = (K 0).comp (L 2) + (K 1).comp (L 1) + (K 2).comp (L 0) := by
  funext y y''; simp [M2.cmul, Fin.sum_univ_three]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' κ : Type}

theorem toC_injective : Function.Injective (TKernel.toC : TKernel ι ι' → TKernelC ι ι') := by
  intro O O' h
  funext n y y'
  exact cC_injective (congrFun (congrFun (congrFun h n) y) y')

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ} {ε : ℝ}

/-- The bound of the line norm of `Γ` at the rate `ρ`. -/
def mc (c₁ C₁ ρ : ℝ) : ℝ := 4 * C₁ * YMFlow.Lib.Misc.Sp (c₁ - ρ)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {ν : Measure (ι → SU N)} [IsFiniteMeasure ν]

omit [DecidableEq ι] in
theorem inner_cont_cont (p q : C(ι → SU N, ℝ)) :
    ⟪ContinuousMap.toLp (E := ℝ) 2 ν ℝ p, ContinuousMap.toLp (E := ℝ) 2 ν ℝ q⟫ =
      ∫ U, p U * q U ∂ν := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (μ := ν) p,
    ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (μ := ν) q] with U h1 h2
  simp only [RCLike.inner_apply, conj_trivial]
  rw [h1, h2, mul_comm]

omit [DecidableEq ι] in
theorem integral_sub_sq {f : (ι → SU N) → ℝ} (hf : MemLp f 2 ν) (p : C(ι → SU N, ℝ)) :
    ∫ U, (f U - p U) ^ 2 ∂ν = ‖hf.toLp f - ContinuousMap.toLp (E := ℝ) 2 ν ℝ p‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sq_toLp, inner_toLp_cont, norm_sq_toLp_cont]
  have hp2 : MemLp (p : (ι → SU N) → ℝ) 2 ν := YMFlow.Lib.Haar.memLp_of_continuous p.continuous ν 2
  have I1 : Integrable (fun U => f U ^ 2) ν := (memLp_two_iff_integrable_sq hf.1).1 hf
  have I2 : Integrable (fun U => 2 * (f U * p U)) ν := (YMFlow.Lib.Haar.integrable_mul_L2 hf hp2).const_mul 2
  have I3 : Integrable (fun U => p U ^ 2) ν := (memLp_two_iff_integrable_sq hp2.1).1 hp2
  have I4 : Integrable (fun U => f U ^ 2 - 2 * (f U * p U)) ν := I1.sub I2
  have e : ∀ U, (f U - p U) ^ 2 = f U ^ 2 - 2 * (f U * p U) + p U ^ 2 := fun U => by ring
  simp_rw [e]
  rw [integral_add I4 I3, integral_sub I1 I2, integral_const_mul]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The same local terms with nonnegative constants. -/
def posLT (W : LocalTerms N c Cj) : LocalTerms N c (fun j => max (Cj j) 0) :=
  lowerLT W _ W.c_pos le_rfl fun _ => le_max_left _ _

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem log_rpow_mono {β x y : ℝ} (hβ : 3 ≤ β) (h : x ≤ y) : Real.log β ^ x ≤ Real.log β ^ y :=
  Real.rpow_le_rpow_of_exponent_le (YMFlow.Lib.Gaussian.one_le_log hβ) h

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}

theorem setup {ε : ℝ} {K : Construction N ε} (hU : _root_.YMFlow.Uniform.Stmt N ε K)
    (hC : _root_.YMFlow.Covariance.Stmt N ε K) : ∃ CF : ℝ, Setup K CF := by
  obtain ⟨c, CU, -, -, hm⟩ := hU
  obtain ⟨_, _, hR⟩ := hC
  refine ⟨CU, fun m => ?_⟩
  obtain ⟨Ω₀, mΩ, P, Z, hP, hfam⟩ := (hR m 1).1
  refine ⟨Ω₀, mΩ, P, Z 0, hP, hfam.2 0, fun f a => ?_⟩
  simp only [scalarCov, if_true]
  refine (le_abs_self _).trans (((hm m).1 f f).trans ?_)
  rw [YMFlow.Lib.Misc.ldist_self']
  simp

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex MeasureTheory

/-- The exponent `-i k·z` as a holomorphic function. -/
def negWave (z : Pt ℤ) (w : Dir → ℂ) : ℂ := Complex.exp (-(∑ α, w α * ((z α : ℝ) : ℂ)) * I)

theorem negWave_realK (z : Pt ℤ) (k : Dir → ℝ) : negWave z (realK k) = star (ewave k z) := by
  unfold negWave ewave
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, kdot, realK]
  push_cast
  ring

theorem differentiable_negWave (z : Pt ℤ) : Differentiable ℂ (negWave z) := by
  unfold negWave
  fun_prop

theorem norm_negWave (z : Pt ℤ) (k a : Dir → ℝ) :
    ‖negWave z (fun α => (k α : ℂ) + (a α : ℂ) * I)‖ = Real.exp (∑ α, a α * (z α : ℝ)) := by
  unfold negWave
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.re_sum, Complex.im_sum, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_im]
  simp

theorem negWave_periodic (z : Pt ℤ) (w : Dir → ℂ) (i : Dir) :
    negWave z (w + Pi.single i (2 * Real.pi : ℂ)) = negWave z w := by
  unfold negWave
  have e : (∑ α, (w + Pi.single i (2 * (Real.pi : ℂ)) : Dir → ℂ) α * ((z α : ℝ) : ℂ)) =
      (∑ α, w α * ((z α : ℝ) : ℂ)) + (z i : ℂ) * (2 * Real.pi) := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro b _ hb; simp [hb]
    · simp
  rw [e, show (-((∑ α, w α * ((z α : ℝ) : ℂ)) + (z i : ℂ) * (2 * Real.pi)) * I) =
    -(∑ α, w α * ((z α : ℝ) : ℂ)) * I + ((-(z i) : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem pdist_le_sum (z : Pt ℤ) : (pdist z 0 : ℝ) ≤ ∑ α, |(z α : ℝ)| := by
  have h : pdist z 0 ≤ ∑ α, (z α).natAbs := by
    rw [YMFlow.Lib.LatticeSym.pdist_le_iff]
    intro k
    simp only [Pi.zero_apply, sub_zero]
    exact Finset.single_le_sum (f := fun α => (z α).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)
  calc (pdist z 0 : ℝ) ≤ ((∑ α, (z α).natAbs : ℕ) : ℝ) := by exact_mod_cast h
    _ = ∑ α, |(z α : ℝ)| := by
        push_cast
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Nat.cast_natAbs, Int.cast_abs]

theorem sum_sign_le (z : Pt ℤ) {s : ℝ} (hs : 0 ≤ s) :
    ∑ α, (if 0 ≤ z α then -s else s) * (z α : ℝ) ≤ -(s * pdist z 0) := by
  have e : ∀ α, (if 0 ≤ z α then -s else s) * (z α : ℝ) = -(s * |(z α : ℝ)|) := by
    intro α
    split_ifs with h
    · rw [abs_of_nonneg (by exact_mod_cast h)]; ring
    · rw [abs_of_neg (by exact_mod_cast (not_le.1 h))]; ring
  simp_rw [e]
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (pdist_le_sum z) hs

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex MeasureTheory
variable {ι ι' : Type}

theorem trace_cC [Fintype ι] (M : Matrix ι ι ℝ) : ((M.trace : ℝ) : ℂ) = (cC M).trace := by
  simp [Matrix.trace]

theorem cast_inv_mul (x : ℂ) :
    ((((2 * Real.pi) ^ 4)⁻¹ : ℝ) : ℂ) * ((((2 * Real.pi) ^ 4 : ℝ) : ℂ) * x) = x := by
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity), Complex.ofReal_one, one_mul]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ} {ε : ℝ}

/-- The decay of `Γ[K_m]` and `J[K_m]` with one pair of constants for all `m`. -/
theorem decay_Km (K : Construction N ε) (hKm : YMFlow.M2.KmAll.Stmt N ε K) (hFl : _root_.YMFlow.Fluctuation.Stmt N ε K) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ m : ℕ,
      (∀ e e', |(Kseq K.params m).gamma K.params e e'| ≤ C * Real.exp (-(c * ldist e e'))) ∧
      ∀ e f, |(Kseq K.params m).jmap K.params e f| ≤ C * Real.exp (-(c * pdist e.1 (coarseZ K.params.b f.1))) := by
  obtain ⟨-, -, c₀, ν₀, C₀, hc₀, hc₀1, hν₀, -, hB, -⟩ := hKm
  obtain ⟨cF, CF, hcF, hF⟩ := hFl c₀ ν₀ hc₀ hc₀1 hν₀
  refine ⟨cF, max CF 0, hcF, le_max_right _ _, fun m => ?_⟩
  have hI := (hF _ (hB m 0).1.2.1).1
  have hmono : ∀ x : ℝ, CF * Real.exp x ≤ max CF 0 * Real.exp x := fun x =>
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  exact ⟨fun e e' => (hI.2.2.2.1 e e').trans (hmono _), fun e f => (hI.2.2.2.2.1 e f).trans (hmono _)⟩

end YMFlow.Lib.Misc
