module

public import YMFlow.M1.Statements.Local
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Topology.Algebra.Module.Multilinear.Topology
public import YMFlow.M1.Defs.Cstar
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import YMFlow.Lib.Laplace.Laplace01
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Poly.Poly01
import YMFlow.Lib.Taylor.PJ1

/-!
# LocalFn, helper: the polynomial `P_k = D^kG(1)/k!` and scalar multiples of polynomials

* `derivForm G X l` is a symmetric form (symmetry of the iterated derivative of a `C^∞` function);
* `polyK G X k` is the polynomial with the single nonzero form `D^kG(1)/k!`;
* `polySc c P` is the polynomial `c P`, with its norms, `eval`, `gaussPolyExp` and `Jexp`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.LocalFn

open YMFlow MeasureTheory
open scoped ENNReal NNReal

variable {N : ℕ}

theorem derivForm_isSymm {G : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)}
    (hG : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) G X) (l : ℕ) : (derivForm G X l).IsSymm := by
  intro σ es Y
  rw [Lib.Taylor.derivForm_apply_LocalFn, Lib.Taylor.derivForm_apply_LocalFn]
  by_cases h : ∀ i, es i ∈ X
  · have h' : ∀ i, (es ∘ σ) i ∈ X := fun i => h _
    rw [dif_pos h', dif_pos h]
    have hc : ContDiffAt ℝ (l : WithTop ℕ∞) (chart G X 1) 0 :=
      (hG 1).of_le (by exact_mod_cast le_top)
    have := Lib.LatticeSym.iteratedFDeriv_comp_perm l (chart G X 1) 0 hc σ
      (fun i => Pi.single (⟨es i, h i⟩ : X) (Y i))
    exact this
  · have h' : ¬ ∀ i, (es ∘ σ) i ∈ X := by
      intro h2
      exact h fun i => by simpa using h2 (σ.symm i)
    rw [dif_neg h', dif_neg h]

/-- The polynomial `P_k = D^kG(1)/k!` (note, Statement 8.8) of degree `k ≤ 4`. -/
def polyK (G : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ)) (k : ℕ) (hk : k ≤ 4)
    (hG : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) G X) : Poly N 4 where
  coef l := if l = k then ((k.factorial : ℝ)⁻¹) • derivForm G X l else 0
  coef_eq_zero l hl := by
    have : l ≠ k := by omega
    simp [this]
  symm l := by
    by_cases h : l = k
    · subst h
      simp only [if_true]
      intro σ es Y
      simp only [Pi.smul_apply, smul_apply]
      rw [derivForm_isSymm hG l σ es Y]
    · simp only [h, if_false]
      intro σ es Y
      rfl

variable {G : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)} {k : ℕ} {hk : k ≤ 4}
  {hG : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) G X}

theorem polyK_coef_self : (polyK G X k hk hG).coef k = ((k.factorial : ℝ)⁻¹) • derivForm G X k := by
  simp [polyK]

theorem polyK_coef_ne {l : ℕ} (h : l ≠ k) : (polyK G X k hk hG).coef l = 0 := by
  simp [polyK, h]

theorem polyK_coef_eq_zero {l : ℕ} (es : Fin l → Link ℤ) (h : ∃ i, es i ∉ X) :
    (polyK G X k hk hG).coef l es = 0 := by
  by_cases hl : l = k
  · subst hl
    simp [polyK, (@Lib.Laplace.derivForm_vanish _ G X _ es h)]
  · simp [polyK, hl]

theorem polyK_vanishes (hv : (derivForm G X k).VanishesOnGrad) :
    (polyK G X k hk hG).VanishesOnGrad := by
  intro l
  by_cases h : l = k
  · subst h
    rw [polyK_coef_self]
    exact Lib.Misc.vanishes_smul _ hv
  · rw [polyK_coef_ne h]
    intro A i φ
    simp [Form.evalFin]

/-! ## Norms of `polyK` -/

theorem tsum_ofReal_mul_nnnorm_ne_top {l : ℕ} (F : Form N l) (ν : ℝ) (hF : ∀ es, (∃ i, es i ∉ X) → F es = 0) :
    ∑' es : Fin l → Link ℤ, ENNReal.ofReal (Real.exp (ν * tupleRadius es)) * (‖F es‖₊ : ℝ≥0∞) ≠ ⊤ := by
  rw [Lib.Poly.tsum_pi_eq X _ fun es h => by rw [hF es h, Lib.Poly.nnnorm_cmm_zero]; simp]
  exact ENNReal.sum_ne_top.2 fun es _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top

theorem polyK_wnorm_ne_top (ν : ℝ) : (polyK G X k hk hG).wnorm ν ≠ ⊤ := by
  unfold Poly.wnorm
  refine ENNReal.sum_ne_top.2 fun l _ => ?_
  exact tsum_ofReal_mul_nnnorm_ne_top (X := X) _ ν fun es h => polyK_coef_eq_zero es h

/-! ## Scalar multiples -/

/-- The polynomial `c P`. -/
def polySc (c : ℝ) {d : ℕ} (P : Poly N d) : Poly N d where
  coef l := c • P.coef l
  coef_eq_zero l hl := by rw [P.coef_eq_zero l hl, smul_zero]
  symm l := by
    intro σ es Y
    simp only [Pi.smul_apply, smul_apply]
    rw [P.symm l σ es Y]

variable {d : ℕ}

theorem sc_coef (c : ℝ) (P : Poly N d) (l : ℕ) (es : Fin l → Link ℤ) :
    (polySc c P).coef l es = c • P.coef l es := rfl

theorem sc_eval (c : ℝ) (P : Poly N d) (A : Field ℤ (Lie N)) : (polySc c P).eval A = c * P.eval A := by
  unfold Poly.eval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun es => ?_
  simp [sc_coef]

theorem sc_vanishes (c : ℝ) {P : Poly N d} (hP : P.VanishesOnGrad) : (polySc c P).VanishesOnGrad :=
  fun l => Lib.Misc.vanishes_smul c (hP l)

theorem sc_wnorm_le (c : ℝ) (hc : 0 ≤ c) (P : Poly N d) (ν : ℝ) :
    (polySc c P).wnorm ν ≤ ENNReal.ofReal c * P.wnorm ν := by
  unfold Poly.wnorm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun es => ?_
  have h1 : ‖(polySc c P).coef l es‖₊ ≤ ‖c‖₊ * ‖P.coef l es‖₊ := Lib.Taylor.nnnorm_cmm_smul_le _ _
  have : ((‖c‖₊ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal c := by
    rw [ENNReal.ofReal, Real.toNNReal_of_nonneg hc]
    congr 1
    exact Subtype.ext (by simp [abs_of_nonneg hc])
  calc _ ≤ ENNReal.ofReal (Real.exp (ν * tupleRadius es)) * ((‖c‖₊ : ℝ≥0∞) * ‖P.coef l es‖₊) := by
        gcongr
        exact_mod_cast h1
    _ = _ := by rw [this]; ring

theorem sc_gaussPolyExp (c : ℝ) (P : Poly N d) (μ : Field ℤ (Lie N)) (Γ : Kern) :
    gaussPolyExp (polySc c P) μ Γ = c * gaussPolyExp P μ Γ := by
  unfold gaussPolyExp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun es => ?_
  unfold gaussTerm
  simp only [sc_coef, smul_apply, smul_eq_mul]
  rw [← integral_const_mul]

theorem sc_Jexp (c : ℝ) (p : BlockParams) (m i : ℕ) (P : Poly N d) (B : Field ℤ (Lie N)) :
    Jexp p m i (polySc c P) B = c * Jexp p m i P B := sc_gaussPolyExp c P _ _

end YMFlow.M1.LocalFn
