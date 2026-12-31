module

public import YMFlow.M1.Proofs.Covariance.Fr
public import YMFlow.M1.Proofs.Covariance.Gauge
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.OneStep.OneStep01
import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.Torus02

/-!
# Covariance: symbols of finite range kernels, the smoothing kernel `T` and the kernel `Y = |h|² - h h*`
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open YMFlow
open scoped Matrix

theorem ewave_neg' (k : Dir → ℝ) (x : Pt ℤ) : ewave k (-x) = star (ewave k x) := by
  unfold ewave
  rw [Lib.Torus.kdot_neg_right, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

theorem hsq_cast (k : Dir → ℝ) :
    (hsq k : ℂ) = ∑ l : Dir, (2 - ewave k (unit l) - ewave k (-unit l)) := by
  unfold hsq
  push_cast
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.normSq_eq_conj_mul_self, Lib.Misc.hvec_eq, ewave_neg']
  have h := Lib.Torus.ewave_mul_star k (unit l)
  simp only [map_sub, map_one, Complex.star_def] at *
  linear_combination h

/-- The symbol of the coefficient array `c`: `Σ_z c(z) e^{ik·z}`. -/
def psymb (c : Pt ℤ →₀ ℝ) (k : Dir → ℝ) : ℂ :=
  Finsupp.linearCombination ℝ (fun z => ewave k z) c

theorem psymb_single (z : Pt ℤ) (r : ℝ) (k : Dir → ℝ) : psymb (Finsupp.single z r) k = r * ewave k z := by
  simp [psymb, Finsupp.linearCombination_single, Complex.real_smul]

theorem psymb_add (c c' : Pt ℤ →₀ ℝ) (k : Dir → ℝ) : psymb (c + c') k = psymb c k + psymb c' k := by
  simp [psymb, map_add]

theorem psymb_sub (c c' : Pt ℤ →₀ ℝ) (k : Dir → ℝ) : psymb (c - c') k = psymb c k - psymb c' k := by
  simp [psymb, map_sub]

theorem psymb_zero (k : Dir → ℝ) : psymb 0 k = 0 := by simp [psymb]

theorem psymb_sum {ι : Type} (s : Finset ι) (f : ι → Pt ℤ →₀ ℝ) (k : Dir → ℝ) :
    psymb (∑ i ∈ s, f i) k = ∑ i ∈ s, psymb (f i) k := by
  simp [psymb, map_sum]

/-- The matrix symbol of a finite range kernel. -/
def csymb (c : Dir → Dir → Pt ℤ →₀ ℝ) (k : Dir → ℝ) : Matrix Dir Dir ℂ :=
  Matrix.of fun i i' => psymb (c i i') k

theorem symbolK_FR (c : Dir → Dir → Pt ℤ →₀ ℝ) (k : Dir → ℝ) : (FR c).symbolK k = csymb c k := by
  ext i i'
  simp only [Kern.symbolK, csymb, Matrix.of_apply, psymb, Finsupp.linearCombination_apply,
    Finsupp.sum, Complex.real_smul]
  rw [tsum_eq_sum (s := (c i i').support)]
  · refine Finset.sum_congr rfl fun z _ => ?_
    simp only [FR, sub_zero]
    congr 1
    unfold ewave kdot
    push_cast
    ring_nf
  · intro z hz
    simp [FR, Finsupp.notMem_support_iff.1 hz]

/-- The transform of `actF`. -/
theorem fourier_actF (hL : Facts.Fourier.L1Stmt) (c : Dir → Dir → Pt ℤ →₀ ℝ) (g : Link ℤ →₀ ℝ)
    (k : Dir → ℝ) :
    fourierField ⇑(actF c g) k = csymb c k *ᵥ fourierField ⇑g k := by
  have h := (hL ⇑g (summable_finsupp g)).2.2 (FR c) (FR_transInv c) ⟨coefSum c, FR_rowB c⟩ k
  rw [symbolK_FR] at h
  have : ⇑(actF c g) = (FR c).act ⇑g := funext (actF_apply c g)
  rw [this]
  exact h

/-! ## The smoothing kernel `T = 1 - |h|²/16` and `Y = |h|² - h h*` -/

/-- The coefficients of the averaging `½ + (1/16) Σ_l (shift_l + shift_{-l})`. -/
def tcoef : Pt ℤ →₀ ℝ :=
  Finsupp.single 0 (1 / 2) + ∑ l : Dir, (Finsupp.single (unit l) (1 / 16) + Finsupp.single (-unit l) (1 / 16))

def tc : Dir → Dir → Pt ℤ →₀ ℝ := fun i i' => if i = i' then tcoef else 0

/-- The coefficients of the lattice Laplacian `-Δ`. -/
def lapc : Pt ℤ →₀ ℝ :=
  Finsupp.single 0 8 - ∑ l : Dir, (Finsupp.single (unit l) 1 + Finsupp.single (-unit l) 1)

/-- The kernel `|h|² - h h*`, `Y(e,e') = (-Δ δ_{ii'} - ∇∇*)`. -/
def ycK : Dir → Dir → Pt ℤ →₀ ℝ := fun i i' =>
  (if i = i' then lapc else 0) -
    (Finsupp.single (unit i - unit i') 1 - Finsupp.single (unit i) 1 - Finsupp.single (-unit i') 1 +
      Finsupp.single 0 1)

theorem psymb_tcoef (k : Dir → ℝ) : psymb tcoef k = ((1 - hsq k / 16 : ℝ) : ℂ) := by
  unfold tcoef
  rw [psymb_add, psymb_sum, psymb_single]
  simp only [psymb_add, psymb_single]
  push_cast
  rw [hsq_cast, Lib.OneStep.ewave_zero]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  push_cast
  ring_nf

theorem csymb_tc (k : Dir → ℝ) : csymb tc k = ((1 - hsq k / 16 : ℝ) : ℂ) • (1 : Matrix Dir Dir ℂ) := by
  ext i i'
  by_cases h : i = i'
  · subst h
    simp [csymb, tc, psymb_tcoef]
  · simp [csymb, tc, h, psymb_zero, Matrix.one_apply_ne h]

theorem csymb_yc (k : Dir → ℝ) : csymb ycK k = symbolK0 k := by
  ext i i'
  simp only [csymb, ycK, Matrix.of_apply, symbolK0, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, psymb_sub, psymb_add, psymb_single,
    lapc, hsq_cast, Lib.Misc.hvec_eq]
  have h1 : ewave k (unit i - unit i') = ewave k (unit i) * star (ewave k (unit i')) := by
    rw [sub_eq_add_neg, Lib.Misc.ewave_add', ewave_neg']
  rw [h1, Lib.OneStep.ewave_zero]
  by_cases h : i = i'
  · subst h
    simp only [if_true, Matrix.one_apply_eq, psymb_sub, psymb_single, psymb_sum, psymb_add, Lib.OneStep.ewave_zero]
    push_cast
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    simp only [ewave_neg', star_sub, star_one, Complex.star_def]
    ring_nf
  · simp only [if_neg h, Matrix.one_apply_ne h, psymb_zero]
    push_cast
    simp only [ewave_neg', star_sub, star_one, Complex.star_def]
    ring_nf

end YMFlow.M1.Covariance
