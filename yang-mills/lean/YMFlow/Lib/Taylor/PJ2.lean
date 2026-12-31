module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Topology.Algebra.Module.Multilinear.Topology
public import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.Poly.Poly01
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.Taylor.PJ1
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Cstar
public import YMFlow.M1.Defs.Forms
public import YMFlow.M1.Defs.Fourier
public import YMFlow.M1.Defs.Gauge
public import YMFlow.M1.Defs.GaussPoly
public import YMFlow.M1.Defs.Nodes
public import YMFlow.M1.Statements.Covariance
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Statements.Local

/-!
# YMFlow.Lib.Taylor.PJ2

For the M1/M2 lemmas, moved unchanged except for the namespace, `private` and the names of
library lemmas, from:
- `YMFlow.M1.Proofs.LocalFn.Compare`: `rest`, `Cw2`, `Cw4`, `formGaussExp_two_proj`, `formGaussExp_four_proj`, `compare_two`, `abs_prod_sub_le`, `compare_four`
- `YMFlow.M1.Proofs.LocalFn.Entries`: `qf`, `pz`, `pz_orth`, `sum_GP_eq_qf`, `quad_two`, `abs_le_of_psd`, `GP_symm`, `GP_diag`, `sum_GP_sub`, `entries_of_forms`
- `YMFlow.M1.Proofs.LocalFn.Var`: `fld`, `fld_mem`, `fld_not_mem`, `tsum_fld_mul`, `gauss_var`, `cov_psd_of_field`, `isTestField_fld`, `sum_sx`, `fourierPair_fld`, `var_identity`, `covMulti_psd`
- `YMFlow.M1.Proofs.LocalFn.JBound`: `wl1`, `wl1_pos`, `ell`, `ell_apply`, `norm_ell`, `F1`, `F1_zero`, `norm_F1_le`, `norm_smul_ell`, `sum_piFinset_one`, `gJ`, `pullJ_F1`, …
- `YMFlow.M1.Proofs.LocalFn.Unif`: `abs_projM_le`, `kern_symm_of_psd`, `wl1_col_le`, `sum_abs_col_le`, `qf_eq_sum`, `act_fld`, `entries_uniform`
- `YMFlow.M1.Proofs.LocalFn.Step4`: `Cw2_nonneg`, `Cw4_nonneg`, `step4_form`
-/

@[expose] public section

section

noncomputable section

namespace YMFlow.Lib.Taylor

open YMFlow MeasureTheory ProbabilityTheory

variable {N : ℕ} {X : Finset (Link ℤ)}

/-- The restriction of a kernel to `X`. -/
def rest (Γ : Kern) : X → X → ℝ := fun e e' => Γ e.1 e'.1

/-- The constant of the comparison of order two. -/
def Cw2 (F : Form N 2) : ℝ := ∑ e0 : X, ∑ e1 : X, |W2 F e0 e1|

/-- The constant of the comparison of order four. -/
def Cw4 (F : Form N 4) : ℝ := ∑ e0 : X, ∑ e1 : X, ∑ e2 : X, ∑ e3 : X,
  (|Wa F e0 e1 e2 e3| + |Wb F e0 e1 e2 e3| + |Wc F e0 e1 e2 e3|)

theorem formGaussExp_two_proj (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) (F : Form N 2)
    (hF : F.VanishesOnGrad) (hX : ∀ es : Fin 2 → Link ℤ, (∃ i, es i ∉ X) → F es = 0) (Γ : Kern)
    (hG : ∀ (l : ℕ) (es : Fin l → Link ℤ), (Matrix.of fun i j : Fin l => Γ (es i) (es j)).PosSemidef) :
    formGaussExp F 0 Γ = ∑ e0 : X, ∑ e1 : X, GP (rest (X := X) Γ) e0 e1 * W2 F e0 e1 := by
  rw [formGaussExp_two hM F hX Γ hG]
  obtain ⟨h0, h1⟩ := W2_slots F hF hX
  exact contract2 (rest Γ) (W2 F) h0 h1

theorem formGaussExp_four_proj (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) (F : Form N 4)
    (hF : F.VanishesOnGrad) (hX : ∀ es : Fin 4 → Link ℤ, (∃ i, es i ∉ X) → F es = 0) (Γ : Kern)
    (hG : ∀ (l : ℕ) (es : Fin l → Link ℤ), (Matrix.of fun i j : Fin l => Γ (es i) (es j)).PosSemidef) :
    formGaussExp F 0 Γ = ∑ e0 : X, ∑ e1 : X, ∑ e2 : X, ∑ e3 : X,
      (GP (rest (X := X) Γ) e0 e1 * GP (rest Γ) e2 e3 * Wa F e0 e1 e2 e3 +
        GP (rest Γ) e0 e2 * GP (rest Γ) e1 e3 * Wb F e0 e1 e2 e3 +
        GP (rest Γ) e0 e3 * GP (rest Γ) e1 e2 * Wc F e0 e1 e2 e3) := by
  rw [formGaussExp_four hM F hX Γ hG]
  simp only [Finset.sum_add_distrib]
  have ha := pair01_23 (rest (X := X) Γ) (Wa F) (Wv_slots F hF hX _)
  have hb := pair02_13 (rest (X := X) Γ) (Wb F) (Wv_slots F hF hX _)
  have hc := pair03_12 (rest (X := X) Γ) (Wc F) (Wv_slots F hF hX _)
  rw [← ha, ← hb, ← hc]
  rfl

theorem compare_two (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) (F : Form N 2)
    (hF : F.VanishesOnGrad) (hX : ∀ es : Fin 2 → Link ℤ, (∃ i, es i ∉ X) → F es = 0)
    (Γ Γ' : Kern)
    (hG : ∀ (l : ℕ) (es : Fin l → Link ℤ), (Matrix.of fun i j : Fin l => Γ (es i) (es j)).PosSemidef)
    (hG' : ∀ (l : ℕ) (es : Fin l → Link ℤ), (Matrix.of fun i j : Fin l => Γ' (es i) (es j)).PosSemidef)
    {δ : ℝ} (hδ : ∀ e e' : X, |GP (rest (X := X) Γ) e e' - GP (rest Γ') e e'| ≤ δ) :
    |formGaussExp F 0 Γ - formGaussExp F 0 Γ'| ≤ δ * Cw2 (X := X) F := by
  rw [formGaussExp_two_proj hM F hF hX Γ hG, formGaussExp_two_proj hM F hF hX Γ' hG',
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Cw2, Finset.mul_sum]
  refine Finset.sum_le_sum fun e0 _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e1 _ => ?_
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (hδ e0 e1) (abs_nonneg _)

theorem abs_prod_sub_le {a b a' b' B δ : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B)
    (hδa : |a - a'| ≤ δ) (hδb : |b - b'| ≤ δ) (hB : 0 ≤ B) (hδ : 0 ≤ δ) :
    |a * b - a' * b'| ≤ (2 * B + δ) * δ := by
  have h1 : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  have ha' : |a'| ≤ B + δ := by
    have : |a'| ≤ |a| + |a - a'| := by
      calc |a'| = |a - (a - a')| := by ring_nf
        _ ≤ |a| + |a - a'| := abs_sub _ _
    linarith
  rw [h1]
  calc |(a - a') * b + a' * (b - b')| ≤ |(a - a') * b| + |a' * (b - b')| := abs_add_le _ _
    _ = |a - a'| * |b| + |a'| * |b - b'| := by rw [abs_mul, abs_mul]
    _ ≤ δ * B + (B + δ) * δ := by
        gcongr
    _ = (2 * B + δ) * δ := by ring

theorem compare_four (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) (F : Form N 4)
    (hF : F.VanishesOnGrad) (hX : ∀ es : Fin 4 → Link ℤ, (∃ i, es i ∉ X) → F es = 0)
    (Γ Γ' : Kern)
    (hG : ∀ (l : ℕ) (es : Fin l → Link ℤ), (Matrix.of fun i j : Fin l => Γ (es i) (es j)).PosSemidef)
    (hG' : ∀ (l : ℕ) (es : Fin l → Link ℤ), (Matrix.of fun i j : Fin l => Γ' (es i) (es j)).PosSemidef)
    {B δ : ℝ} (hB0 : 0 ≤ B) (hδ0 : 0 ≤ δ)
    (hB : ∀ e e' : X, |GP (rest (X := X) Γ) e e'| ≤ B)
    (hδ : ∀ e e' : X, |GP (rest (X := X) Γ) e e' - GP (rest Γ') e e'| ≤ δ) :
    |formGaussExp F 0 Γ - formGaussExp F 0 Γ'| ≤ (2 * B + δ) * δ * Cw4 (X := X) F := by
  rw [formGaussExp_four_proj hM F hF hX Γ hG, formGaussExp_four_proj hM F hF hX Γ' hG',
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Cw4, Finset.mul_sum]
  refine Finset.sum_le_sum fun e0 _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e1 _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e2 _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e3 _ => ?_
  have hd := fun a b c d => abs_prod_sub_le (hB a b) (hB c d) (hδ a b) (hδ c d) hB0 hδ0
  have h1 := hd e0 e1 e2 e3
  have h2 := hd e0 e2 e1 e3
  have h3 := hd e0 e3 e1 e2
  set Ed := (2 * B + δ) * δ
  have e1' : GP (rest (X := X) Γ) e0 e1 * GP (rest Γ) e2 e3 * Wa F e0 e1 e2 e3 +
      GP (rest Γ) e0 e2 * GP (rest Γ) e1 e3 * Wb F e0 e1 e2 e3 +
      GP (rest Γ) e0 e3 * GP (rest Γ) e1 e2 * Wc F e0 e1 e2 e3 -
      (GP (rest Γ') e0 e1 * GP (rest Γ') e2 e3 * Wa F e0 e1 e2 e3 +
        GP (rest Γ') e0 e2 * GP (rest Γ') e1 e3 * Wb F e0 e1 e2 e3 +
        GP (rest Γ') e0 e3 * GP (rest Γ') e1 e2 * Wc F e0 e1 e2 e3) =
      (GP (rest (X := X) Γ) e0 e1 * GP (rest Γ) e2 e3 - GP (rest Γ') e0 e1 * GP (rest Γ') e2 e3) *
          Wa F e0 e1 e2 e3 +
        (GP (rest Γ) e0 e2 * GP (rest Γ) e1 e3 - GP (rest Γ') e0 e2 * GP (rest Γ') e1 e3) *
          Wb F e0 e1 e2 e3 +
        (GP (rest Γ) e0 e3 * GP (rest Γ) e1 e2 - GP (rest Γ') e0 e3 * GP (rest Γ') e1 e2) *
          Wc F e0 e1 e2 e3 := by ring
  rw [e1']
  have hE : 0 ≤ Ed := by positivity
  calc _ ≤ |(GP (rest (X := X) Γ) e0 e1 * GP (rest Γ) e2 e3 - GP (rest Γ') e0 e1 * GP (rest Γ') e2 e3) *
          Wa F e0 e1 e2 e3| +
        |(GP (rest Γ) e0 e2 * GP (rest Γ) e1 e3 - GP (rest Γ') e0 e2 * GP (rest Γ') e1 e3) *
          Wb F e0 e1 e2 e3| +
        |(GP (rest Γ) e0 e3 * GP (rest Γ) e1 e2 - GP (rest Γ') e0 e3 * GP (rest Γ') e1 e2) *
          Wc F e0 e1 e2 e3| := abs_add_three _ _ _
    _ ≤ Ed * |Wa F e0 e1 e2 e3| + Ed * |Wb F e0 e1 e2 e3| + Ed * |Wc F e0 e1 e2 e3| := by
        rw [abs_mul, abs_mul, abs_mul]
        gcongr
    _ = _ := by ring

end YMFlow.Lib.Taylor
end
end

section

noncomputable section

namespace YMFlow.Lib.Taylor

open YMFlow

variable {X : Finset (Link ℤ)}

/-- The quadratic form `y ↦ Σ_{e,e'} y_e Γ(e,e') y_{e'}` of a kernel on the links of `X`. -/
def qf (X : Finset (Link ℤ)) (Γ : Kern) (y : X → ℝ) : ℝ :=
  ∑ e : X, ∑ e' : X, y e * Γ e.1 e'.1 * y e'

/-- The vector `Π z`. -/
def pz (X : Finset (Link ℤ)) (z : X → ℝ) (e : X) : ℝ := ∑ a, projM X e a * z a

theorem pz_orth (z : X → ℝ) : Orth X (pz X z) := by
  intro φ
  unfold pz
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  have := proj_orth X a φ
  calc ∑ e : X, projM X e a * z a * grad (⇑φ) e.1 = z a * ∑ e : X, projM X e a * grad (⇑φ) e.1 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
    _ = 0 := by rw [this, mul_zero]

theorem sum_GP_eq_qf (Γ : Kern) (z : X → ℝ) :
    ∑ a, ∑ b, z a * GP (rest (X := X) Γ) a b * z b = qf X Γ (pz X z) := by
  unfold GP qf pz rest
  have h1 : ∀ a b : X, z a * (∑ e : X, ∑ e2 : X, projM X e a * Γ e.1 e2.1 * projM X e2 b) * z b =
      ∑ e : X, ∑ e2 : X, (projM X e a * z a) * Γ e.1 e2.1 * (projM X e2 b * z b) := by
    intro a b
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e2 _ => ?_
    ring
  simp_rw [h1]
  have h2 : ∀ e e2 : X, (∑ a, projM X e a * z a) * Γ e.1 e2.1 * (∑ b, projM X e2 b * z b) =
      ∑ a, ∑ b, (projM X e a * z a) * Γ e.1 e2.1 * (projM X e2 b * z b) := by
    intro e e2
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
  simp_rw [h2]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_comm

theorem quad_two [DecidableEq X] (D : X → X → ℝ) (a b : X) (s : ℝ) :
    ∑ c, ∑ d, (fun c => (if c = a then (1 : ℝ) else 0) + s * (if c = b then 1 else 0)) c * D c d *
        (fun c => (if c = a then (1 : ℝ) else 0) + s * (if c = b then 1 else 0)) d =
      D a a + s * (D a b + D b a) + s ^ 2 * D b b := by
  simp only [add_mul, mul_add, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem abs_le_of_psd (D : X → X → ℝ) (hs : ∀ a b, D a b = D b a)
    (hpos : ∀ z : X → ℝ, 0 ≤ ∑ a, ∑ b, z a * D a b * z b) {δ : ℝ} (hd : ∀ a, D a a ≤ δ)
    (a b : X) : |D a b| ≤ δ := by
  classical
  have h1 := hpos (fun c => (if c = a then (1 : ℝ) else 0) + 1 * (if c = b then 1 else 0))
  have h2 := hpos (fun c => (if c = a then (1 : ℝ) else 0) + (-1) * (if c = b then 1 else 0))
  rw [quad_two] at h1 h2
  rw [hs b a] at h1 h2
  have := hd a
  have := hd b
  rw [abs_le]
  constructor <;> nlinarith

theorem GP_symm (Γ : Kern) (hs : ∀ e e' : X, Γ e.1 e'.1 = Γ e'.1 e.1) (a b : X) :
    GP (rest (X := X) Γ) a b = GP (rest Γ) b a := by
  unfold GP rest
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e2 _ => ?_
  rw [hs e2 e]
  ring

theorem GP_diag (Γ : Kern) (a : X) :
    GP (rest (X := X) Γ) a a = qf X Γ (fun e => projM X e a) := rfl

theorem sum_GP_sub (Γ Γ' : Kern) (z : X → ℝ) :
    ∑ a, ∑ b, z a * (GP (rest (X := X) Γ) a b - GP (rest Γ') a b) * z b =
      qf X Γ (pz X z) - qf X Γ' (pz X z) := by
  rw [← sum_GP_eq_qf, ← sum_GP_eq_qf, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem entries_of_forms (Γ Γ' : Kern) (hs : ∀ e e' : X, Γ e.1 e'.1 = Γ e'.1 e.1)
    (hs' : ∀ e e' : X, Γ' e.1 e'.1 = Γ' e'.1 e.1)
    (hP : ∀ y : X → ℝ, 0 ≤ qf X Γ y) (hD : ∀ y : X → ℝ, Orth X y → 0 ≤ qf X Γ y - qf X Γ' y)
    {B δ : ℝ} (hB : ∀ a : X, qf X Γ (fun e => projM X e a) ≤ B)
    (hδ : ∀ a : X, qf X Γ (fun e => projM X e a) - qf X Γ' (fun e => projM X e a) ≤ δ) :
    (∀ e e' : X, |GP (rest (X := X) Γ) e e'| ≤ B) ∧
      ∀ e e' : X, |GP (rest (X := X) Γ) e e' - GP (rest Γ') e e'| ≤ δ := by
  constructor
  · intro e e'
    refine abs_le_of_psd (fun a b => GP (rest (X := X) Γ) a b) (GP_symm Γ hs) (fun z => ?_)
      (fun a => ?_) e e'
    · have := hP (pz X z)
      rw [← sum_GP_eq_qf] at this
      exact this
    · rw [GP_diag]; exact hB a
  · intro e e'
    refine abs_le_of_psd (fun a b => GP (rest (X := X) Γ) a b - GP (rest Γ') a b)
      (fun a b => ?_) (fun z => ?_) (fun a => ?_) e e'
    · rw [GP_symm Γ hs a b, GP_symm Γ' hs' a b]
    · rw [sum_GP_sub]
      exact hD _ (pz_orth z)
    · rw [GP_diag, GP_diag]; exact hδ a

end YMFlow.Lib.Taylor
end
end

section

noncomputable section

namespace YMFlow.Lib.Taylor

open MeasureTheory ProbabilityTheory YMFlow
open scoped Matrix

variable {N : ℕ} {X : Finset (Link ℤ)}

/-- The real field which is `y` on the links of `X` and `0` elsewhere. -/
def fld (X : Finset (Link ℤ)) (y : X → ℝ) : Field ℤ ℝ :=
  fun e => if h : e ∈ X then y ⟨e, h⟩ else 0

theorem fld_mem (y : X → ℝ) (e : X) : fld X y e.1 = y e := by
  simp [fld]

theorem fld_not_mem (y : X → ℝ) {e : Link ℤ} (h : e ∉ X) : fld X y e = 0 := by
  simp [fld, h]

theorem tsum_fld_mul (y : X → ℝ) (h : Link ℤ → ℝ) :
    ∑' e, fld X y e * h e = ∑ e : X, y e * h e.1 := by
  rw [tsum_eq_sum (s := X) fun e he => by rw [fld_not_mem y he, zero_mul]]
  rw [← Finset.sum_coe_sort X]
  exact Finset.sum_congr rfl fun e _ => by rw [fld_mem]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem gauss_var [IsProbabilityMeasure P] {Z : Ω → Field ℤ (Lie N)} {Γ : Kern}
    (hZ : IsCentredGaussianField P Z (scalarCov Γ)) (a : LieIdx N) (y : X → ℝ) :
    ∫ ω, (∑ e : X, y e * YMFlow.Lib.Misc.yc Z e.1 a ω) ^ 2 ∂P = ∑ e : X, ∑ e' : X, y e * y e' * Γ e.1 e'.1 := by
  have h1 : ∀ ω, (∑ e : X, y e * YMFlow.Lib.Misc.yc Z e.1 a ω) ^ 2 =
      ∑ e : X, ∑ e' : X, (y e * y e') * (YMFlow.Lib.Misc.yc Z e.1 a ω * YMFlow.Lib.Misc.yc Z e'.1 a ω) := by
    intro ω
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => by ring
  have hint : ∀ e e' : X, Integrable (fun ω => YMFlow.Lib.Misc.yc Z e.1 a ω * YMFlow.Lib.Misc.yc Z e'.1 a ω) P :=
    fun e e' => (YMFlow.Lib.Misc.yc_memLp hZ e.1 a).integrable_mul (YMFlow.Lib.Misc.yc_memLp hZ e'.1 a)
  simp_rw [h1]
  rw [integral_finsetSum _ fun e _ => integrable_finsetSum _ fun e' _ => (hint e e').const_mul _]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [integral_finsetSum _ fun e' _ => (hint e e').const_mul _]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [integral_const_mul, YMFlow.Lib.Misc.yc_second hZ e.1 e'.1 a a]
  simp [scalarCov]

theorem cov_psd_of_field {Z : Ω → Field ℤ (Lie N)} {Γ : Kern}
    (hZ : IsCentredGaussianField P Z (scalarCov Γ)) (a0 : LieIdx N) (l : ℕ)
    (es : Fin l → Link ℤ) : (Matrix.of fun i j : Fin l => Γ (es i) (es j)).PosSemidef := by
  have h2 := (hZ.2 l es).1.submatrix (fun i : Fin l => (i, a0))
  convert h2 using 1
  ext i j
  simp [covMatGen, scalarCov]

theorem isTestField_fld (y : X → ℝ) (hy : Orth X y) : IsTestField (fld X y) := by
  refine ⟨⟨1, (∑ e : X, |y e| + 1) * Real.exp (∑ e ∈ X, (ldist e (0, e.2) : ℝ)), one_pos,
    by positivity, fun e => ?_⟩, fun φ => ?_⟩
  · by_cases he : e ∈ X
    · have h1 : |fld X y e| ≤ ∑ e : X, |y e| := by
        have := Finset.single_le_sum (f := fun e : X => |y e|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ ⟨e, he⟩)
        simpa [fld, he] using this
      have h2 : (ldist e (0, e.2) : ℝ) ≤ ∑ e ∈ X, (ldist e (0, e.2) : ℝ) :=
        Finset.single_le_sum (f := fun e : Link ℤ => (ldist e (0, e.2) : ℝ))
          (fun _ _ => Nat.cast_nonneg _) he
      have h3 : Real.exp (∑ e ∈ X, (ldist e (0, e.2) : ℝ)) * Real.exp (-1 * (ldist e (0, e.2) : ℝ)) ≥ 1 := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      have h4 : 0 ≤ ∑ e : X, |y e| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      calc |fld X y e| ≤ ∑ e : X, |y e| + 1 := by linarith
        _ ≤ (∑ e : X, |y e| + 1) * (Real.exp (∑ e ∈ X, (ldist e (0, e.2) : ℝ)) *
            Real.exp (-1 * (ldist e (0, e.2) : ℝ))) := le_mul_of_one_le_right (by linarith) h3
        _ = _ := by ring
    · rw [fld_not_mem y he, abs_zero]; positivity
  · unfold l2inner
    rw [tsum_fld_mul]
    simp_rw [gradFin_apply]
    exact hy φ

theorem sum_sx (s : Finset (Pt ℤ)) (hs : ∀ e ∈ X, e.1 ∈ s) (H : Link ℤ → ℝ)
    (hH : ∀ e, e ∉ X → H e = 0) : ∑ i : Dir, ∑ x ∈ s, H (x, i) = ∑ e ∈ X, H e := by
  rw [Finset.sum_comm, ← Finset.sum_product']
  refine (Finset.sum_subset (fun e he => ?_) fun e _ he => hH e he).symm
  simp only [Finset.mem_product, Finset.mem_univ, and_true]
  exact hs e he

theorem fourierPair_fld (Y : (Dir → ℝ) → Matrix Dir Dir ℂ)
    (hY : ∀ i i' : Dir, IntegrableOn (fun k => Y k i i') kbox) (y : X → ℝ) :
    fourierPair Y (fld X y) (fld X y) = qf X (covKernel Y) y := by
  classical
  set s : Finset (Pt ℤ) := X.image Prod.fst with hs
  have hsm : ∀ e ∈ X, e.1 ∈ s := fun e he => Finset.mem_image_of_mem _ he
  have hf : ∀ x i, x ∉ s → fld X y (x, i) = 0 := fun x i hx =>
    fld_not_mem y fun h => hx (hsm _ h)
  rw [fourierPair_eq_sum Y hY (fld X y) s hf]
  set f := fld X y
  have hmid : ∀ i i' : Dir, ∑ x ∈ s, ∑ x' ∈ s, f (x, i) * f (x', i') * covKernel Y (x, i) (x', i') =
      ∑ x ∈ s, ∑ x' ∈ s, f (x, i) * f (x', i') * covKernel Y (x, i) (x', i') := fun _ _ => rfl
  have h1 : ∑ i : Dir, ∑ i' : Dir, ∑ x ∈ s, ∑ x' ∈ s,
      f (x, i) * f (x', i') * covKernel Y (x, i) (x', i') =
      ∑ i : Dir, ∑ x ∈ s, ∑ i' : Dir, ∑ x' ∈ s,
        f (x, i) * f (x', i') * covKernel Y (x, i) (x', i') :=
    Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [h1, sum_sx s hsm (fun e => ∑ i' : Dir, ∑ x' ∈ s, f e * f (x', i') * covKernel Y e (x', i'))
    (fun e he => by simp [f, fld_not_mem y he])]
  have h2 : ∀ e ∈ X, ∑ i' : Dir, ∑ x' ∈ s, f e * f (x', i') * covKernel Y e (x', i') =
      ∑ e' ∈ X, f e * f e' * covKernel Y e e' := fun e _ =>
    sum_sx s hsm (fun e' => f e * f e' * covKernel Y e e') (fun e' he' => by simp [f, fld_not_mem y he'])
  rw [Finset.sum_congr rfl h2, ← Finset.sum_coe_sort X]
  unfold qf
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_coe_sort X]
  refine Finset.sum_congr rfl fun e' _ => ?_
  simp only [f, fld_mem]
  ring

theorem var_identity {ε : ℝ} {K : Construction N ε} (hCov : _root_.YMFlow.Covariance.Stmt N ε K)
    (a : LieIdx N) (m j : ℕ) (y : X → ℝ) (hy : Orth X y)
    (hI : ∀ i i' : Dir, IntegrableOn (fun k => (Kseq K.params m).transInv k i i') kbox) :
    qf X (covKernel (Kseq K.params m).transInv) y = qf X (covMulti K.params m j) y +
      fourierPair (Kseq K.params (m + j)).transInv
        ((Jmulti K.params m j).transpose.act (fld X y))
        ((Jmulti K.params m j).transpose.act (fld X y)) := by
  obtain ⟨Cc, -, hall⟩ := hCov
  obtain ⟨⟨Ω₀, inst, P, Z, hreal⟩, hbody⟩ := hall m j
  have hb := hbody Ω₀ P Z hreal
  obtain ⟨-, hgauss, hvar, -⟩ := hb
  have hP : IsProbabilityMeasure P := hreal.1
  obtain ⟨-, hv⟩ := hvar (fld X y) (isTestField_fld y hy)
  obtain ⟨-, -, -, hid⟩ := hv a
  have hv2 : ∫ ω, _root_.YMFlow.Covariance.testCoord (fld X y) a
      (_root_.YMFlow.Covariance.Zsum K.params m Z ω) ^ 2 ∂P = qf X (covMulti K.params m j) y := by
    have h1 : ∀ ω, _root_.YMFlow.Covariance.testCoord (fld X y) a
        (_root_.YMFlow.Covariance.Zsum K.params m Z ω) =
        ∑ e : X, y e * YMFlow.Lib.Misc.yc (_root_.YMFlow.Covariance.Zsum K.params m Z) e.1 a ω := by
      intro ω
      unfold _root_.YMFlow.Covariance.testCoord
      rw [tsum_fld_mul]
      rfl
    simp_rw [h1]
    rw [gauss_var hgauss a y]
    unfold qf
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => by ring
  rw [← fourierPair_fld _ hI y, hid, hv2]

theorem covMulti_psd {ε : ℝ} {K : Construction N ε} (hCov : _root_.YMFlow.Covariance.Stmt N ε K)
    (a0 : LieIdx N) (m j l : ℕ) (es : Fin l → Link ℤ) :
    (Matrix.of fun i j' : Fin l => covMulti K.params m j (es i) (es j')).PosSemidef := by
  obtain ⟨Cc, -, hall⟩ := hCov
  obtain ⟨⟨Ω₀, inst, P, Z, hreal⟩, hbody⟩ := hall m j
  obtain ⟨-, hgauss, -, -⟩ := hbody Ω₀ P Z hreal
  exact cov_psd_of_field hgauss a0 l es

end YMFlow.Lib.Taylor
end
end

section

noncomputable section

namespace YMFlow.Lib.Taylor

open MeasureTheory YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {X : Finset (Link ℤ)}

/-- `Σ_{e ∈ X} e^{|e|} |y_e|`, the weighted sum of a field on `X`. -/
def wl1 (X : Finset (Link ℤ)) (y : X → ℝ) : ℝ :=
  ∑ e : X, Real.exp (pdist e.1.1 0 : ℝ) * |y e|

theorem wl1_pos {y : X → ℝ} (h : y ≠ 0) : 0 < wl1 X y := by
  obtain ⟨e, he⟩ : ∃ e, y e ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h (funext hc)
  unfold wl1
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun e : X => Real.exp (pdist e.1.1 0 : ℝ) * |y e|)
    (fun _ _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (Finset.mem_univ e))
  exact mul_pos (Real.exp_pos _) (abs_pos.2 he)

/-- The functional `A ↦ ⟨X₀, A⟩` as a form of degree one in each coefficient. -/
def ell_LocalFn (X₀ : Lie N) : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Lie N) ℝ :=
  ContinuousMultilinearMap.ofSubsingleton ℝ (Lie N) ℝ (0 : Fin 1) (innerSL ℝ X₀)

theorem ell_apply (X₀ : Lie N) (a : Fin 1 → Lie N) : YMFlow.Lib.Taylor.ell_LocalFn X₀ a = inner ℝ X₀ (a 0) := by
  simp [YMFlow.Lib.Taylor.ell_LocalFn]

theorem norm_ell {X₀ : Lie N} (h : ‖X₀‖ = 1) : ‖YMFlow.Lib.Taylor.ell_LocalFn X₀‖ = 1 := by
  simp [YMFlow.Lib.Taylor.ell_LocalFn, h]

/-- The form of degree one `e ↦ (y_e / w) ⟨X₀, ·⟩`. -/
def F1 (X : Finset (Link ℤ)) (y : X → ℝ) (w : ℝ) (X₀ : Lie N) : Form N 1 :=
  fun es => (fld X y (es 0) / w) • YMFlow.Lib.Taylor.ell_LocalFn X₀

theorem F1_zero {y : X → ℝ} {w : ℝ} {X₀ : Lie N} {es : Fin 1 → Link ℤ} (h : es 0 ∉ X) :
    F1 X y w X₀ es = 0 := by
  simp [F1, fld_not_mem y h]

theorem norm_F1_le {y : X → ℝ} {w : ℝ} (hw : 0 < w) {X₀ : Lie N} (h : ‖X₀‖ = 1)
    (es : Fin 1 → Link ℤ) : ‖F1 X y w X₀ es‖ ≤ |fld X y (es 0)| / w := by
  unfold F1
  have h1 := nnnorm_cmm_smul_le (fld X y (es 0) / w) (YMFlow.Lib.Taylor.ell_LocalFn X₀)
  have h2 : ‖(fld X y (es 0) / w) • YMFlow.Lib.Taylor.ell_LocalFn X₀‖ ≤ ‖fld X y (es 0) / w‖ * ‖YMFlow.Lib.Taylor.ell_LocalFn X₀‖ := by
    exact_mod_cast h1
  rw [norm_ell h, mul_one, Real.norm_eq_abs, abs_div, abs_of_pos hw] at h2
  exact h2

theorem norm_smul_ell {X₀ : Lie N} (h : ‖X₀‖ = 1) (c : ℝ) : |c| ≤ ‖c • YMFlow.Lib.Taylor.ell_LocalFn X₀‖ := by
  have h1 := (c • YMFlow.Lib.Taylor.ell_LocalFn X₀).le_opNorm (fun _ => X₀)
  have h2 : (c • YMFlow.Lib.Taylor.ell_LocalFn X₀) (fun _ => X₀) = c := by simp [ell_apply, h]
  rw [h2] at h1
  simpa [h] using h1

theorem sum_piFinset_one {S : Finset (Link ℤ)} {M : Type} [AddCommMonoid M]
    (G : (Fin 1 → Link ℤ) → M) :
    ∑ es ∈ Fintype.piFinset (fun _ : Fin 1 => S), G es = ∑ e ∈ S, G (fun _ => e) := by
  refine Finset.sum_nbij' (fun es => es 0) (fun e => fun _ => e) ?_ ?_ ?_ ?_ ?_
  · intro es hes
    exact (Fintype.mem_piFinset.1 hes) 0
  · intro e he
    exact Fintype.mem_piFinset.2 fun _ => he
  · intro es _
    funext i
    rw [Subsingleton.elim i 0]
  · intro e _; rfl
  · intro es _
    congr 1
    funext i
    rw [Subsingleton.elim i 0]

/-- `(J^* y)(f) = Σ_{e ∈ X} y_e J(e, f)`. -/
def gJ (p : BlockParams) (m j : ℕ) (y : X → ℝ) (f : Link ℤ) : ℝ :=
  ∑ e : X, y e * Jmulti p m j e.1 f

theorem pullJ_F1 (p : BlockParams) (m j : ℕ) (y : X → ℝ) (w : ℝ) (X₀ : Lie N)
    (fs : Fin 1 → Link ℤ) :
    (F1 X y w X₀).pullJ p m j fs = (gJ p m j y (fs 0) / w) • YMFlow.Lib.Taylor.ell_LocalFn X₀ := by
  unfold Form.pullJ
  rw [YMFlow.Lib.Poly.tsum_pi_eq X _ (fun es hes => by
    obtain ⟨i, hi⟩ := hes
    rw [Subsingleton.elim i 0] at hi
    rw [F1_zero hi, smul_zero])]
  rw [sum_piFinset_one]
  simp only [Finset.univ_unique, Finset.prod_singleton, Fin.default_eq_zero]
  unfold F1 gJ
  simp only [smul_smul]
  rw [← Finset.sum_smul, ← Finset.sum_coe_sort X, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [fld_mem]
  ring

theorem onorm_F1_le {y : X → ℝ} {w : ℝ} (hw : 0 < w) {X₀ : Lie N} (h : ‖X₀‖ = 1) :
    (F1 X y w X₀).onorm 1 ≤ ENNReal.ofReal (wl1 X y / w) := by
  unfold Form.onorm
  rw [YMFlow.Lib.Poly.tsum_pi_eq X _ (fun es hes => by
    obtain ⟨i, hi⟩ := hes
    rw [Subsingleton.elim i 0] at hi
    rw [F1_zero hi, YMFlow.Lib.Poly.nnnorm_cmm_zero]; simp)]
  rw [sum_piFinset_one]
  have hr : ∀ e : Link ℤ, tupleRadius (fun _ : Fin 1 => e) = pdist e.1 0 := by
    intro e; simp [tupleRadius]
  calc ∑ e ∈ X, ENNReal.ofReal (Real.exp (1 * (tupleRadius (fun _ : Fin 1 => e) : ℝ))) *
        (‖F1 X y w X₀ (fun _ => e)‖₊ : ℝ≥0∞)
      ≤ ∑ e ∈ X, ENNReal.ofReal (Real.exp (pdist e.1 0 : ℝ) * (|fld X y e| / w)) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [hr, one_mul, ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine mul_le_mul_right ?_ _
        calc (‖F1 X y w X₀ (fun _ => e)‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖F1 X y w X₀ (fun _ => e)‖ := by
              rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
          _ ≤ _ := ENNReal.ofReal_le_ofReal (norm_F1_le hw h _)
    _ = ENNReal.ofReal (wl1 X y / w) := by
        rw [← ENNReal.ofReal_sum_of_nonneg]
        · congr 1
          unfold wl1
          rw [← Finset.sum_coe_sort X, Finset.sum_div]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [fld_mem]; ring
        · intro e _
          exact mul_nonneg (Real.exp_pos _).le (div_nonneg (abs_nonneg _) hw.le)

theorem vanishes_F1 {y : X → ℝ} (hy : Orth X y) (w : ℝ) (X₀ : Lie N) :
    (F1 X y w X₀).VanishesOnGrad := by
  classical
  intro A i φ
  have hu : Function.update A i (gradFin φ) = fun _ => gradFin φ := by
    funext j
    rw [Subsingleton.elim j i, Function.update_self]
  rw [hu]
  unfold Form.evalFin
  simp only
  rw [sum_piFinset_one]
  set S := (gradFin φ).support
  set φ₁ : Pt ℤ →₀ ℝ := φ.mapRange (fun v => inner ℝ X₀ v) (by simp) with hφ₁
  have hg : ∀ e : Link ℤ, grad (⇑φ₁) e = inner ℝ X₀ (gradFin φ e) := by
    intro e
    rw [gradFin_apply]
    simp [hφ₁, grad, inner_sub_right, Link.tgt]
  have hH : ∀ e : Link ℤ, F1 X y w X₀ (fun _ => e) (fun _ => gradFin φ e) =
      fld X y e / w * grad (⇑φ₁) e := by
    intro e
    simp only [F1, smul_apply, smul_eq_mul, ell_apply]
    rw [hg]
  simp_rw [hH]
  have hS : ∑ e ∈ S, fld X y e / w * grad (⇑φ₁) e = ∑ e ∈ S ∪ X, fld X y e / w * grad (⇑φ₁) e := by
    refine Finset.sum_subset Finset.subset_union_left fun e he hnS => ?_
    have hX : e ∈ X := (Finset.mem_union.1 he).resolve_left hnS
    have : grad (⇑φ₁) e = 0 := by
      rw [hg, Finsupp.notMem_support_iff.1 hnS, inner_zero_right]
    rw [this, mul_zero]
  rw [hS, ← Finset.sum_subset (Finset.subset_union_right (s₁ := S) (s₂ := X)) (fun e _ he => by
    rw [fld_not_mem y he]; simp)]
  rw [← Finset.sum_coe_sort X]
  simp_rw [fld_mem]
  have := hy φ₁
  calc ∑ e : X, y e / w * grad (⇑φ₁) e.1 = (∑ e : X, y e * grad (⇑φ₁) e.1) / w := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun e _ => by ring
    _ = 0 := by rw [this, zero_div]

theorem J_bound_aux {p : BlockParams} {ν' C c' : ℝ} (hν' : 0 < ν') (hC : 0 ≤ C) {X₀ : Lie N} (hX₀ : ‖X₀‖ = 1)
    (hall : ∀ (m j : ℕ) (F : Form N 1), F.VanishesOnGrad → F.onorm 1 ≤ 1 →
      (∀ fs, ‖F.pullJ p m j fs‖ ≤ C * ((p.b : ℝ)⁻¹) ^ (j * 1)) ∧
        (F.pullJ p m j).onorm ν' ≤ ENNReal.ofReal (C * Real.exp (-(c' * j))))
    (y : X → ℝ) (hy : Orth X y) (hy0 : y ≠ 0) (m j : ℕ) :
    Summable (fun f => |gJ p m j y f|) ∧
      ∑' f, |gJ p m j y f| ≤ C * Real.exp (-(c' * j)) * wl1 X y := by
  have hw := wl1_pos hy0
  set w := wl1 X y
  have h1 : (F1 X y w X₀).onorm 1 ≤ 1 := by
    refine (onorm_F1_le hw hX₀).trans ?_
    rw [div_self hw.ne', ENNReal.ofReal_one]
  obtain ⟨-, h2⟩ := hall m j (F1 X y w X₀) (vanishes_F1 hy w X₀) h1
  set a : Link ℤ → ℝ := fun f => |gJ p m j y f| / w with ha
  have h3 : ∑' f : Link ℤ, ENNReal.ofReal (a f) ≤ ENNReal.ofReal (C * Real.exp (-(c' * j))) := by
    refine le_trans ?_ h2
    unfold Form.onorm
    rw [← (Equiv.funUnique (Fin 1) (Link ℤ)).tsum_eq (fun f => ENNReal.ofReal (a f))]
    refine ENNReal.tsum_le_tsum fun es => ?_
    simp only [Equiv.funUnique_apply, Fin.default_eq_zero]
    rw [pullJ_F1]
    have hn : a (es 0) ≤ ‖(gJ p m j y (es 0) / w) • YMFlow.Lib.Taylor.ell_LocalFn X₀‖ := by
      refine le_trans (le_of_eq ?_) (norm_smul_ell hX₀ _)
      simp only [ha, abs_div, abs_of_pos hw]
    calc ENNReal.ofReal (a (es 0)) ≤ ENNReal.ofReal ‖(gJ p m j y (es 0) / w) • YMFlow.Lib.Taylor.ell_LocalFn X₀‖ :=
          ENNReal.ofReal_le_ofReal hn
      _ = ((‖(gJ p m j y (es 0) / w) • YMFlow.Lib.Taylor.ell_LocalFn X₀‖₊ : ℝ≥0) : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
      _ = 1 * ((‖(gJ p m j y (es 0) / w) • YMFlow.Lib.Taylor.ell_LocalFn X₀‖₊ : ℝ≥0) : ℝ≥0∞) := (one_mul _).symm
      _ ≤ ENNReal.ofReal (Real.exp (ν' * (tupleRadius es : ℝ))) *
          ((‖(gJ p m j y (es 0) / w) • YMFlow.Lib.Taylor.ell_LocalFn X₀‖₊ : ℝ≥0) : ℝ≥0∞) := by
          have h5 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (ν' * (tupleRadius es : ℝ))) := by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
          exact mul_le_mul' h5 le_rfl
  have hne : ∑' f : Link ℤ, ENNReal.ofReal (a f) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h3
  have hsa : Summable a := by
    have := ENNReal.summable_toReal hne
    have hrw : ∀ x, (ENNReal.ofReal (a x)).toReal = a x := fun x =>
      ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) hw.le)
    simpa only [hrw] using this
  have hta : ∑' f, a f ≤ C * Real.exp (-(c' * j)) := by
    have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)] at h4
    have hrw : ∀ x, (ENNReal.ofReal (a x)).toReal = a x := fun x =>
      ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) hw.le)
    simp only [hrw] at h4
    refine h4.trans ?_
    rw [ENNReal.toReal_ofReal (mul_nonneg hC (Real.exp_pos _).le)]
  have hg : (fun f => |gJ p m j y f|) = fun f => w * a f := by
    funext f; simp only [ha]; field_simp
  rw [hg]
  refine ⟨hsa.mul_left w, ?_⟩
  rw [tsum_mul_left]
  nlinarith

theorem J_bound {p : BlockParams} {c' : ℝ} (hS : ScalingConst N p 1 1 c') {X₀ : Lie N}
    (hX₀ : ‖X₀‖ = 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : Finset (Link ℤ)) (y : X → ℝ), Orth X y →
      ∀ m j : ℕ, Summable (fun f => |gJ p m j y f|) ∧
        ∑' f, |gJ p m j y f| ≤ C * Real.exp (-(c' * j)) * wl1 X y := by
  obtain ⟨ν', C, hν', hall⟩ := hS
  refine ⟨max C 0, le_max_right _ _, fun X y hy m j => ?_⟩
  by_cases hy0 : y = 0
  · subst hy0
    simp [gJ, wl1]
  refine J_bound_aux hν' (le_max_right _ _) hX₀ (fun m j F hF hn => ?_) y hy hy0 m j
  obtain ⟨h2, h3⟩ := (hall m j F).2 hF hn
  exact ⟨fun fs => (h2 fs).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity)), h3.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (Real.exp_pos _).le))⟩

end YMFlow.Lib.Taylor
end
end

section

noncomputable section

namespace YMFlow.Lib.Taylor

open MeasureTheory YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {X : Finset (Link ℤ)}

theorem abs_projM_le (e a : X) : |projM X e a| ≤ 1 := by
  unfold projM
  have h1 := PiLp.norm_apply_le ((Vsub X)ᗮ.starProjection (EuclideanSpace.single a (1 : ℝ))) e
  have h2 := Submodule.norm_starProjection_apply_le (Vsub X)ᗮ (EuclideanSpace.single a (1 : ℝ))
  simp only [PiLp.norm_single, norm_one] at h2
  simpa using h1.trans h2

theorem kern_symm_of_psd {Γ : Kern}
    (h : ∀ (l : ℕ) (es : Fin l → Link ℤ), (Matrix.of fun i j : Fin l => Γ (es i) (es j)).PosSemidef)
    (e e' : Link ℤ) : Γ e e' = Γ e' e := by
  have := (h 2 ![e, e']).1.apply 0 1
  simpa using this.symm

theorem wl1_col_le (a : X) : wl1 X (fun e => projM X e a) ≤ ∑ e : X, Real.exp (pdist e.1.1 0 : ℝ) := by
  unfold wl1
  refine Finset.sum_le_sum fun e _ => ?_
  calc Real.exp (pdist e.1.1 0 : ℝ) * |projM X e a| ≤ Real.exp (pdist e.1.1 0 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (abs_projM_le e a) (Real.exp_pos _).le
    _ = _ := mul_one _

theorem sum_abs_col_le (a : X) : ∑ e : X, |projM X e a| ≤ X.card := by
  calc ∑ e : X, |projM X e a| ≤ ∑ _e : X, (1 : ℝ) :=
        Finset.sum_le_sum fun e _ => abs_projM_le e a
    _ = X.card := by simp

theorem qf_eq_sum (Γ : Kern) (y : X → ℝ) :
    ∑ i : X, ∑ j : X, y i * y j * Γ i.1 j.1 = qf X Γ y := by
  unfold qf
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem act_fld (p : BlockParams) (m j : ℕ) (y : X → ℝ) (f : Link ℤ) :
    ((Jmulti p m j).transpose.act (fld X y)) f = gJ p m j y f := by
  unfold Kern.act Kern.transpose gJ
  simp only [smul_eq_mul]
  rw [show (fun e => Jmulti p m j e f * fld X y e) = fun e => fld X y e * Jmulti p m j e f from
    funext fun e => mul_comm _ _, tsum_fld_mul]

theorem entries_uniform (hCov : _root_.YMFlow.Covariance.Stmt N ε K) {Cq : ℝ} (hCq : 0 < Cq)
    (hY : ∀ m, YMFlow.Lib.SUChart.GoodSym Cq (Kseq K.params m).transInv)
    (hI : IntegrableOn (fun k => (hsq k)⁻¹) kbox) {c' : ℝ} (hc' : 0 < c')
    (hS : ScalingConst N K.params 1 1 c') {X₀ : Lie N} (hX₀ : ‖X₀‖ = 1) (a0 : LieIdx N)
    (X : Finset (Link ℤ)) :
    ∃ B CD : ℝ, 0 ≤ B ∧ 0 ≤ CD ∧ ∀ m j : ℕ,
      (∀ e e' : X, |GP (rest (X := X) (covKernel (Kseq K.params m).transInv)) e e'| ≤ B) ∧
      ∀ e e' : X, |GP (rest (X := X) (covKernel (Kseq K.params m).transInv)) e e' -
        GP (rest (covMulti K.params m j)) e e'| ≤ CD * Real.exp (-(c' * j)) := by
  obtain ⟨CJ, hCJ0, hJ⟩ := J_bound hS hX₀
  have hI0 : 0 ≤ ∫ k in kbox, (hsq k)⁻¹ := integral_nonneg fun k => inv_nonneg.2 (YMFlow.Lib.Misc.hsq_nonneg k)
  set Cb := ((2 * Real.pi) ^ 4)⁻¹ * (Cq * ∫ k in kbox, (hsq k)⁻¹) with hCb
  set Cp := ((2 * Real.pi) ^ 4)⁻¹ * (4 * Cq * ∫ k in kbox, (hsq k)⁻¹) with hCp
  have hCb0 : 0 ≤ Cb := by positivity
  have hCp0 : 0 ≤ Cp := by positivity
  set W := ∑ e : X, Real.exp (pdist e.1.1 0 : ℝ) with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  refine ⟨Cb * (X.card : ℝ) ^ 2, Cp * (CJ * W) ^ 2, by positivity, by positivity, fun m j => ?_⟩
  set Γ := covKernel (Kseq K.params m).transInv with hΓ
  set Γ' := covMulti K.params m j with hΓ'
  have hs : ∀ e e' : X, Γ e.1 e'.1 = Γ e'.1 e.1 := fun e e' => YMFlow.Lib.SUChart.covKernel_symm (hY m) _ _
  have hs' : ∀ e e' : X, Γ' e.1 e'.1 = Γ' e'.1 e.1 := fun e e' =>
    kern_symm_of_psd (covMulti_psd hCov a0 m j) _ _
  -- the difference is a pairing
  have hdiff : ∀ y : X → ℝ, Orth X y → qf X Γ y - qf X Γ' y =
      fourierPair (Kseq K.params (m + j)).transInv (gJ K.params m j y) (gJ K.params m j y) := by
    intro y hy
    have := var_identity hCov a0 m j y hy (hY m).2.1
    have hg : (Jmulti K.params m j).transpose.act (fld X y) = gJ K.params m j y :=
      funext fun f => act_fld _ m j y f
    rw [hg] at this
    linarith
  have hexp : Real.exp (-(c' * (2 * j))) ≤ Real.exp (-(c' * j)) :=
    Real.exp_le_exp.2 (by nlinarith [hc'.le, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  refine entries_of_forms Γ Γ' hs hs' (fun y => ?_) (fun y hy => ?_) (B := Cb * (X.card : ℝ) ^ 2)
    (δ := Cp * (CJ * W) ^ 2 * Real.exp (-(c' * j))) (fun a => ?_) (fun a => ?_)
  · rw [← qf_eq_sum]
    exact YMFlow.Lib.SUChart.qform_nonneg (hY m) (fun e : X => e.1) y
  · rw [hdiff y hy]
    obtain ⟨hsum, -⟩ := hJ X y hy m j
    exact (pair_bounds (hY (m + j)) hCq.le hI _ hsum).1
  · rw [← qf_eq_sum]
    refine (YMFlow.Lib.SUChart.qform_le (hY m) hCq.le hI (fun e : X => e.1) _).trans ?_
    have h1 : (∑ e : X, |projM X e a|) ≤ X.card := sum_abs_col_le a
    have h2 : 0 ≤ ∑ e : X, |projM X e a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    calc _ ≤ ((2 * Real.pi) ^ 4)⁻¹ * (Cq * ∫ k in kbox, (hsq k)⁻¹) * (X.card : ℝ) ^ 2 := by
          gcongr
      _ = _ := rfl
  · rw [hdiff _ (fun φ => proj_orth X a φ)]
    obtain ⟨hsum, hbd⟩ := hJ X (fun e => projM X e a) (fun φ => proj_orth X a φ) m j
    refine (pair_bounds (hY (m + j)) hCq.le hI _ hsum).2.trans ?_
    have h1 : (∑' f, |gJ K.params m j (fun e => projM X e a) f|) ≤
        CJ * Real.exp (-(c' * j)) * W :=
      hbd.trans (mul_le_mul_of_nonneg_left (wl1_col_le a) (by positivity))
    have h0 : 0 ≤ ∑' f, |gJ K.params m j (fun e => projM X e a) f| :=
      tsum_nonneg fun _ => abs_nonneg _
    have h2 := pow_le_pow_left₀ h0 h1 2
    calc ((2 * Real.pi) ^ 4)⁻¹ * (4 * Cq * ∫ k in kbox, (hsq k)⁻¹) *
          (∑' f, |gJ K.params m j (fun e => projM X e a) f|) ^ 2
        ≤ Cp * (CJ * Real.exp (-(c' * j)) * W) ^ 2 := by
          rw [← hCp]; exact mul_le_mul_of_nonneg_left h2 hCp0
      _ = Cp * (CJ * W) ^ 2 * Real.exp (-(c' * (2 * j))) := by
          rw [show -(c' * ((2 : ℝ) * j)) = -(c' * j) + -(c' * j) by ring, Real.exp_add]
          ring_nf
      _ ≤ _ := by gcongr

end YMFlow.Lib.Taylor
end
end

section

noncomputable section

namespace YMFlow.Lib.Taylor

open MeasureTheory YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem Cw2_nonneg {X : Finset (Link ℤ)} (F : Form N 2) : 0 ≤ Cw2 (X := X) F :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem Cw4_nonneg {X : Finset (Link ℤ)} (F : Form N 4) : 0 ≤ Cw4 (X := X) F :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)

theorem step4_form (hM : _root_.YMFlow.Facts.Gauss.MomentStmt)
    (hCov : _root_.YMFlow.Covariance.Stmt N ε K) {Cq : ℝ} (hCq : 0 < Cq)
    (hY : ∀ m, YMFlow.Lib.SUChart.GoodSym Cq (Kseq K.params m).transInv)
    (hI : IntegrableOn (fun k => (hsq k)⁻¹) kbox) {c' : ℝ} (hc' : 0 < c')
    (hS : ScalingConst N K.params 1 1 c') {X₀ : Lie N} (hX₀ : ‖X₀‖ = 1) (a0 : LieIdx N)
    (X : Finset (Link ℤ)) {k : ℕ} (hk : k = 2 ∨ k = 4) (F : Form N k) (hF : F.VanishesOnGrad)
    (hX : ∀ es : Fin k → Link ℤ, (∃ i, es i ∉ X) → F es = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m j : ℕ,
      |formGaussExp F 0 (covKernel (Kseq K.params m).transInv) -
          formGaussExp F 0 (covMulti K.params m j)| ≤ C * Real.exp (-(c' * j)) := by
  obtain ⟨B, CD, hB0, hCD0, hent⟩ := entries_uniform hCov hCq hY hI hc' hS hX₀ a0 X
  rcases hk with rfl | rfl
  · refine ⟨CD * Cw2 (X := X) F, mul_nonneg hCD0 (Cw2_nonneg F), fun m j => ?_⟩
    obtain ⟨-, hδ⟩ := hent m j
    refine (compare_two hM F hF hX _ _ (YMFlow.Lib.SUChart.covKernel_psd (hY m)) (covMulti_psd hCov a0 m j) hδ).trans ?_
    exact le_of_eq (by ring)
  · refine ⟨(2 * B + CD) * CD * Cw4 (X := X) F, by have := Cw4_nonneg (X := X) F; positivity,
      fun m j => ?_⟩
    obtain ⟨hB, hδ⟩ := hent m j
    have he : Real.exp (-(c' * j)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
    have he0 : 0 ≤ Real.exp (-(c' * j)) := (Real.exp_pos _).le
    have hδ0 : 0 ≤ CD * Real.exp (-(c' * j)) := mul_nonneg hCD0 he0
    refine (compare_four hM F hF hX _ _ (YMFlow.Lib.SUChart.covKernel_psd (hY m)) (covMulti_psd hCov a0 m j) hB0 hδ0
      hB hδ).trans ?_
    have hle : CD * Real.exp (-(c' * j)) ≤ CD := mul_le_of_le_one_right hCD0 he
    have h4 := Cw4_nonneg (X := X) F
    calc (2 * B + CD * Real.exp (-(c' * j))) * (CD * Real.exp (-(c' * j))) * Cw4 (X := X) F
        ≤ (2 * B + CD) * (CD * Real.exp (-(c' * j))) * Cw4 (X := X) F := by gcongr
      _ = _ := by ring

end YMFlow.Lib.Taylor
end
end
